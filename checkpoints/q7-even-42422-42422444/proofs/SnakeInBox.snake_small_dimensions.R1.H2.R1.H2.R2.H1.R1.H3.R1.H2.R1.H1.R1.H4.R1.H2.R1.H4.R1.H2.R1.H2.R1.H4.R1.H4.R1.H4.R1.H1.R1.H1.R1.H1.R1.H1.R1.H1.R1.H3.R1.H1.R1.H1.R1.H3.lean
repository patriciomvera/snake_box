import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s21921 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1130496975293464602) (lf 155653) (lf 155653)) (lf 103915460010125) (lf 16711950553) (lf 3424567)) (node (node (lf 3288473613) (lf 1130531062570352702) (lf 3288473613) (lf 3288473613)) (lf 9224227824150620029082) (lf 15504023779) (lf 3375485)) (node (node (lf 50031738707987) (lf 936849886958714892) (lf 50031738707987) (lf 50031738707987)) (lf 1026937276696404100) (lf 7315693613) (lf 8412580091001303466042)) (node (node (lf 12013838499) (lf 882806693175001126) (lf 12013838499) (lf 12013838499)) (lf 1513262256791076880) (lf 9445858999802391134396) (lf 123159932829786))) (node (node (node (lf 2483101701) (lf 138003205521440) (lf 2483101701) (lf 2483101701)) (lf 4228243495) (lf 9224362949183415074970) (lf 3244363)) (node (node (lf 1543675923) (lf 828744803935240200) (lf 1543675923) (lf 1543675923)) (lf 106115691405487) (lf 9003074085041039229092) (lf 8486276978811053899804)) (node (node (lf 18143888236565) (lf 1044936278686892054) (lf 18143888236565) (lf 18143888236565)) (lf 48933703852041) (lf 2007267) (lf 123158187999296)) (node (node (lf 125355869642914) (lf 1044936280431722544) (lf 125355869642914) (lf 125355869642914)) (lf 679955) (lf 3350935) (lf 1130496974085505032))) (node (node (node (lf 13221666949) (lf 1130507971215212582) (lf 13221666949) (lf 13221666949)) (lf 11215908654132681342992) (lf 1826911) (lf 3391835)) (node (node (lf 10182981046450943836164) (lf 7010555456314998652936) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1153027620231151792) (lf 16577781927) (lf 8412670146501176623132)) (node (node (lf 8117414155484147122316) (lf 127555697704992) (lf 8117414155484147122316) (lf 8117414155484147122316)) (lf 128106595131529) (lf 16712130791) (lf 116561655005256)) (node (node (lf 7046832167) (lf 972891881070067792) (lf 7046832167) (lf 7046832167)) (lf 119311307530437) (lf 3211535) (lf 1130500272888872972))) (node (node (node (lf 774704907479523460) (lf 1130507971886301232) (lf 774704907479523460) (lf 774704907479523460)) (lf 20804255782) (lf 53332689952801) (lf 3285391)) (node (node (lf 12416376969) (lf 7674755336560062316552) (lf 12416376969) (lf 12416376969)) (lf 11953868501719538221060) (lf 136355080093896) (lf 123156845821996)) (node (node (lf 12819095703) (lf 936849888569327652) (lf 12819095703) (lf 12819095703)) (lf 6375989323) (lf 9187586568371679461560) (lf 125359358771296)) (node (node (lf 102266259726498) (lf 8191291225207982391364) (lf 102266259726498) (lf 102266259726498)) (lf 5973385289) (lf 3326241) (lf 137998775877654)))) (node (node (node (node (lf 548883) (lf 1130514567479771162) (lf 548883) (lf 548883)) (lf 8707655931444491223180) (lf 51133398212635) (lf 3440955)) (node (node (lf 5435957257) (lf 1130522267282505802) (lf 5435957257) (lf 5435957257)) (lf 12685107373) (lf 15504007331) (lf 3473789)) (node (node (lf 10404369013426501148690) (lf 8559982885914686996500) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 126457663258818) (lf 909415) (lf 119859250413626)) (node (node (lf 15235080355) (lf 999900283486847014) (lf 15235080355) (lf 15235080355)) (lf 123709085524113) (lf 25636356158) (lf 125359358771296))) (node (node (node (lf 4630618117) (lf 1130496975964553252) (lf 4630618117) (lf 4630618117)) (lf 11879702695) (lf 6241869909) (lf 3244369)) (node (node (lf 10134659219) (lf 8559982879317617229832) (lf 10134659219) (lf 10134659219)) (lf 864796144299262110) (lf 1892455) (lf 7379562406379015110684)) (node (node (lf 18143888187405) (lf 882806692369694746) (lf 18143888187405) (lf 18143888187405)) (lf 14564270277) (lf 2023635) (lf 119859653066816)) (node (node (lf 1368103) (lf 972881985465417790) (lf 1368103) (lf 1368103)) (lf 14698569923) (lf 3178761) (lf 1130514566271811592))) (node (node (node (lf 4899086345) (lf 1130522264866586662) (lf 4899086345) (lf 4899086345)) (lf 105564995961004) (lf 794719) (lf 3490145)) (node (node (lf 10537312389) (lf 909828288926007304) (lf 10537312389) (lf 10537312389)) (lf 5033730115) (lf 7047274597) (lf 119857237147676)) (node (node (lf 2214846487) (lf 1044942872669356064) (lf 2214846487) (lf 2214846487)) (lf 1663051) (lf 25233924184) (lf 9150593976835685220424)) (node (node (lf 7046733833) (lf 999917876880851032) (lf 7046733833) (lf 7046733833)) (lf 119311307415701) (lf 3326223) (lf 1130517865075179532))) (node (node (node (lf 647215) (lf 1130525564072607792) (lf 647215) (lf 647215)) (lf 1531963) (lf 123710025212113) (lf 3424627)) (node (node (lf 14564139157) (lf 8560226073697495678984) (lf 14564139157) (lf 14564139157)) (lf 117111478853827) (lf 7315677259) (lf 8265096202707324796972)) (node (node (lf 53330676293661) (lf 1071957877390688292) (lf 53330676293661) (lf 53330676293661)) (lf 1712335) (lf 893021) (lf 136354743648356)) (node (node (lf 24741897609229) (lf 8560289157077627813956) (lf 24741897609229) (lf 24741897609229)) (lf 8120901705) (lf 3309867) (lf 1130500273559961622)))) (node (node (node (node (lf 1597573) (lf 137999715434528) (lf 1597573) (lf 1597573)) (lf 1433647) (lf 12765570287955625000986) (lf 3440961)) (node (node (lf 9731940489) (lf 1130525566220091472) (lf 9731940489) (lf 9731940489)) (lf 12684992669) (lf 57731139018789) (lf 3408255)) (node (node (lf 120409073885339) (lf 8560036929110215540756) (lf 120409073885339) (lf 120409073885339)) (lf 1646665) (lf 131407076245678) (lf 8265096210403906191418)) (node (node (lf 1351717) (lf 8191327237512327004198) (lf 1351717) (lf 1351717)) (lf 123159329751184) (lf 141303889002688) (lf 136354743648356))) (node (node (node (lf 9463472261) (lf 1130514568150859812) (lf 9463472261) (lf 9463472261)) (lf 12819226795) (lf 6241820701) (lf 3424597)) (node (node (lf 10403111059) (lf 828752500516749320) (lf 10403111059) (lf 10403111059)) (lf 35738356162593) (lf 16040927463) (lf 105563585773596)) (node (node (lf 121506572230805) (lf 7674728324857902694426) (lf 121506572230805) (lf 121506572230805)) (lf 15638077641) (lf 2056371) (lf 136352327729216)) (node (node (lf 126455515504802) (lf 936856486981271620) (lf 126455515504802) (lf 126455515504802)) (lf 51132995625029) (lf 3326217) (lf 1130534357481406472))) (node (node (node (lf 13490069641) (lf 1130500274902138922) (lf 13490069641) (lf 13490069641)) (lf 12550824099) (lf 1008928926708908190) (lf 3457381)) (node (node (lf 954848892909928580) (lf 1044936277747367944) (lf 954848892909928580) (lf 954848892909928580)) (lf 13624713411) (lf 7047258185) (lf 126454307012636)) (node (node (lf 4228112411) (lf 7010510435711887654948) (lf 4228112411) (lf 4228112411)) (lf 13826089154) (lf 136905775456441) (lf 136352864600136)) (node (node (lf 3959791659) (lf 1071984267011932264) (lf 3959791659) (lf 3959791659)) (lf 9002984002601856041108) (lf 3162395) (lf 1130488178797658132))) (node (node (node (lf 1695889) (lf 138002266783818) (lf 1695889) (lf 1695889)) (lf 172627285327898) (lf 1153045214564942040) (lf 3408249)) (node (node (lf 118759605059732) (lf 8559955859918876213260) (lf 118759605059732) (lf 118759605059732)) (lf 117111478853765) (lf 7449698347) (lf 8412724198492798189612)) (node (node (lf 87046201075363972919820304) (lf 8560172045895129923620) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 14966972619) (lf 2056413) (lf 119860995244116)) (node (node (lf 97318390292645) (lf 8560289163674697580624) (lf 97318390292645) (lf 97318390292645)) (lf 123709622493385) (lf 3375413) (lf 1130514567211335702)))) (node (node (node (node (lf 106663500726404) (lf 16845832224) (lf 106663500726404) (lf 106663500726404)) (lf 7449485359) (lf 122610245001371) (lf 3227973)) (node (node (lf 14026940553) (lf 1130531064717836382) (lf 14026940553) (lf 14026940553)) (lf 4362592303) (lf 13134568224772871192612) (lf 94568469331996)) (node (node (lf 981886983952629915) (lf 8781695095570539806740) (lf 981886983952629915) (lf 981886983952629915)) (lf 57730333745221) (lf 811091) (lf 123157785346106)) (node (node (lf 6778363941) (lf 8781650071668893925418) (lf 6778363941) (lf 6778363941)) (lf 696403) (lf 3227907) (lf 1130488177992351752))) (node (node (node (lf 10000375941) (lf 1130496976098770982) (lf 10000375941) (lf 10000375941)) (lf 16040583343) (lf 14832853149) (lf 3408215)) (node (node (lf 14161240211) (lf 828753600028393480) (lf 14161240211) (lf 14161240211)) (lf 106115691389105) (lf 16040911075) (lf 123155772080156)) (node (node (lf 846763051944411276) (lf 101166210138144) (lf 846763051944411276) (lf 846763051944411276)) (lf 15638012041) (lf 9224480056518695862450) (lf 1638472)) (node (node (lf 3288653861) (lf 1071964475802632260) (lf 3288653861) (lf 3288653861)) (lf 51132995510293) (lf 3260685) (lf 137998104789004))) (node (node (node (lf 1206980094371930116) (lf 1130517867088445482) (lf 1206980094371930116) (lf 1206980094371930116)) (lf 2523156) (lf 122610177917086) (lf 3359083)) (node (node (lf 10604437650) (lf 7674728314962298044424) (lf 10604437650) (lf 10604437650)) (lf 14161633475) (lf 128108608659657) (lf 8412580083304722071596)) (node (node (lf 6375858207) (lf 7010555471708161441828) (lf 6375858207) (lf 6375858207)) (lf 1695823) (lf 136904835801273) (lf 136353669906516)) (node (node (lf 837765199746654370) (lf 8781695118660283990078) (lf 837765199746654370) (lf 837765199746654370)) (lf 6376022039) (lf 3178785) (lf 1130500273425743892))) (node (node (node (lf 113261375897744) (lf 1130514569895690302) (lf 113261375897744) (lf 113261375897744)) (lf 105015911276699) (lf 1859683) (lf 3506553)) (node (node (lf 1269787) (lf 828753600296828940) (lf 1269787) (lf 1269787)) (lf 954873085387358340) (lf 1630362445313294378) (lf 126455380754476)) (node (node (lf 2885984291) (lf 828759099599880230) (lf 2885984291) (lf 2885984291)) (lf 16040845519) (lf 2105533) (lf 125358553464916)) (node (lf 97318390243469) (lf 14564368585) (lf 3506485) (lf 1130534358420930582))))) (node (node (node (node (node (lf 286725) (lf 1130500273828397082) (lf 286725) (lf 286725)) (lf 130303739076749) (lf 16711885001) (lf 3522871)) (node (node (lf 5435957261) (lf 1130534361105285182) (lf 5435957261) (lf 5435957261)) (lf 9224227824150619963546) (lf 15369789635) (lf 3391869)) (node (node (lf 10404224882845128286226) (lf 1044936278015803404) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 13893181635) (lf 15906676909) (lf 8486367067296275890234)) (node (node (lf 15235063971) (lf 909828290939273254) (lf 15235063971) (lf 15235063971)) (lf 12396644407632502259728) (lf 7449862207) (lf 125358956118106))) (node (node (node (lf 4630585349) (lf 138003608223776) (lf 4630585349) (lf 4630585349)) (lf 7449468967) (lf 9224371956382669815962) (lf 3342667)) (node (node (lf 1812111379) (lf 828747002958528520) (lf 1812111379) (lf 1812111379)) (lf 106115691405471) (lf 9003056068993060733092) (lf 94568469331996)) (node (node (lf 18143888236557) (lf 8781695096670051434518) (lf 18143888236557) (lf 18143888236557)) (lf 57729796874249) (lf 2007219) (lf 1572928)) (node (node (lf 1026915284114751620) (lf 8560145030894435418160) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 14698586323) (lf 3449251) (lf 1130500272620437512))) (node (node (node (lf 13221798021) (lf 1130511269750145062) (lf 13221798021) (lf 13221798021)) (lf 106114751783085) (lf 6510338139) (lf 3490139)) (node (node (lf 10537312403) (lf 8560081958509419560968) (lf 10537312403) (lf 10537312403)) (lf 1153027620231119024) (lf 9076870068535266394278) (lf 8486457122796149047324)) (node (node (lf 990895282651824268) (lf 936853181466918944) (lf 990895282651824268) (lf 990895282651824268)) (lf 128107668971721) (lf 2039929) (lf 9150539933640156676168)) (node (node (lf 7046750217) (lf 999913478834339920) (lf 7046750217) (lf 7046750217)) (lf 121510330785989) (lf 3244303) (lf 138001058463756))) (node (node (node (lf 85771571798148) (lf 1130514568956166192) (lf 85771571798148) (lf 85771571798148)) (lf 20804255766) (lf 53332287299617) (lf 3482023)) (node (node (lf 14563860617) (lf 8560199052099731406856) (lf 14563860617) (lf 14563860617)) (lf 11953940559313576148996) (lf 136355080077512) (lf 125355869110316)) (node (node (lf 14966579351) (lf 972878685588357156) (lf 14966579351) (lf 14966579351)) (lf 7449731147) (lf 9445854496202495295672) (lf 1835104)) (node (node (lf 1417261) (lf 8560226106682844512324) (lf 1417261) (lf 1417261)) (lf 8120901717) (lf 3457321) (lf 1130493676490096662)))) (node (node (node (node (lf 1161964990027153412) (lf 1130517866014703642) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 8707709976289488486540) (lf 52232909840411) (lf 3350935)) (node (node (lf 3288604689) (lf 1130525565817438282) (lf 3288604689) (lf 3288604689)) (lf 12685107357) (lf 1035953273856082082) (lf 3539325)) (node (node (lf 102815008792731) (lf 1044916484389994516) (lf 102815008792731) (lf 102815008792731)) (lf 15436677314) (lf 909391) (lf 123157785346106)) (node (node (lf 12013887651) (lf 1044936279760633894) (lf 12013887651) (lf 12013887651)) (lf 123159329751240) (lf 17249018081) (lf 126458870415456))) (node (node (node (lf 2483200005) (lf 1130500274499485732) (lf 2483200005) (lf 2483200005)) (lf 12819243183) (lf 6241869853) (lf 3260753)) (node (node (lf 10403094675) (lf 101164196823048) (lf 10403094675) (lf 10403094675)) (lf 105565935485086) (lf 61029942616103) (lf 105563585773596)) (node (node (lf 51129505521685) (lf 936849887898239002) (lf 51129505521685) (lf 51129505521685)) (lf 15638012101) (lf 2023603) (lf 123158187999296)) (node (node (lf 385063) (lf 999903583229689918) (lf 385063) (lf 385063)) (lf 14698569875) (lf 3211529) (lf 1130517864806744072))) (node (node (node (lf 1188989885118226436) (lf 1130525563401519142) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 97318457409680) (lf 778331) (lf 3514795)) (node (node (lf 14295474325) (lf 936849886690279432) (lf 14295474325) (lf 14295474325)) (lf 5570601027) (lf 8121032807) (lf 8486511165991677591580)) (node (node (lf 4228128799) (lf 1071984262045827104) (lf 4228128799) (lf 4228128799)) (lf 6107553867) (lf 206716307046488) (lf 125357748158536)) (node (node (lf 7046832137) (lf 1044953873154637912) (lf 7046832137) (lf 7046832137)) (lf 121510330671253) (lf 3195157) (lf 1130525561656688652))) (node (node (node (lf 1216014783430770704) (lf 1130531061630828592) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 34638576050203) (lf 123710025179345) (lf 3506547)) (node (node (lf 14564139145) (lf 8191327221019652587528) (lf 14564139145) (lf 14564139145)) (lf 125907571876035) (lf 7315480619) (lf 116559775957036)) (node (node (lf 10625612834976808796176) (lf 7969849213937586257956) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 14966989007) (lf 25502253148) (lf 1884262)) (node (node (lf 26941055082509) (lf 8560226109981379395658) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769429) (lf 3440941) (lf 138001058545686)))) (node (node (node (node (lf 1335443) (lf 137999849668640) (lf 1335443) (lf 1335443)) (lf 3288719403) (lf 12765570287955624935450) (lf 3522881)) (node (node (lf 11879456909) (lf 1130534362313244752) (lf 11879456909) (lf 11879456909)) (lf 1564735) (lf 13134568226422340206660) (lf 3441023)) (node (node (lf 120409073868947) (lf 8560081965106489327636) (lf 120409073868947) (lf 120409073868947)) (lf 48933703852101) (lf 16040706222) (lf 116560715481146)) (node (node (lf 6778298403) (lf 8560081977201117233194) (lf 6778298403) (lf 6778298403)) (lf 1008921229322158224) (lf 3187075) (lf 136354877866086))) (node (node (node (lf 10000343173) (lf 1130517866685792292) (lf 10000343173) (lf 10000343173)) (lf 16040452267) (lf 12839366271999406669852) (lf 3490133)) (node (node (lf 12013723795) (lf 7010501413119470108680) (lf 12013723795) (lf 12013723795)) (lf 175926223028272) (lf 131407277777063) (lf 109961632350236)) (node (node (lf 121506572230797) (lf 8560172040397571784730) (lf 121506572230797) (lf 121506572230797)) (lf 14027399305) (lf 1859795) (lf 116561655005256)) (node (node (lf 15436406946) (lf 972885284000301124) (lf 15436406946) (lf 15436406946)) (lf 46734814781461) (lf 3178765) (lf 1130484879725854732))) (node (node (node (lf 109960827576452) (lf 138001058709546) (lf 109960827576452) (lf 109960827576452)) (lf 12550824083) (lf 123160269373598) (lf 3506533)) (node (node (lf 1237015) (lf 1071957875511640072) (lf 1237015) (lf 1237015)) (lf 1663171) (lf 8121032777) (lf 136349911810076)) (node (node (lf 6375596059) (lf 8560036937906308562980) (lf 6375596059) (lf 6375596059)) (lf 14631420107) (lf 141303956185305) (lf 119860995244116)) (node (node (lf 10994520702001000833058) (lf 7969930293024530235454) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9003002017000365523092) (lf 3195163) (lf 137998641659924))) (node (node (node (lf 1433759) (lf 138003608961118) (lf 1433759) (lf 1433759)) (lf 105016045559979) (lf 1153045214564942032) (lf 3424633)) (node (node (lf 972878684649324680) (lf 8559982881516640485388) (lf 972878684649324680) (lf 972878684649324680)) (lf 125907571875973) (lf 6644391979) (lf 8486511174787770613804)) (node (node (lf 10625756967207516225552) (lf 8191327236412815376420) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 16040714443) (lf 2056381) (lf 8412724220483030745172)) (node (node (lf 97318390292621) (lf 8781695132953935151192) (lf 97318390292621) (lf 97318390292621)) (lf 136904298930389) (lf 3391797) (lf 1130517865746268182)))) (node (node (node (node (lf 1089541) (lf 138001460477984) (lf 1089541) (lf 1089541)) (lf 3154468903) (lf 9224371956933029675210) (lf 3342661)) (node (node (lf 14027202705) (lf 1130534363252768862) (lf 14027202705) (lf 14027202705)) (lf 4362592287) (lf 128108474179749) (lf 8043555121041219354652)) (node (node (lf 981886983818403986) (lf 828753600967917590) (lf 981886983818403986) (lf 981886983818403986)) (lf 48933166948361) (lf 24831082578) (lf 136351925076026)) (node (node (lf 125905692565667) (lf 855785096081817648) (lf 125905692565667) (lf 125905692565667)) (lf 6107603027) (lf 3260675) (lf 137997836353544))) (node (node (node (lf 11074117765) (lf 1130500274633703462) (lf 11074117765) (lf 11074117765)) (lf 1450033) (lf 15101305045) (lf 3424599)) (node (node (lf 1220629) (lf 7010510420318724866056) (lf 1220629) (lf 1220629)) (lf 869299194305118384) (lf 15504007335) (lf 125354795368476)) (node (node (lf 990878240020267148) (lf 936839987327189024) (lf 990878240020267148) (lf 990878240020267148)) (lf 128107132035269) (lf 2040053) (lf 136352864600136)) (node (node (lf 2617548809) (lf 936859785516154954) (lf 2617548809) (lf 2617548809)) (lf 12544200349672429731908) (lf 3293453) (lf 1130493675819008012))) (node (node (node (lf 1206988890464952324) (lf 1130525563669954602) (lf 1206988890464952324) (lf 1206988890464952324)) (lf 20669825044) (lf 1843297) (lf 3391851)) (node (node (lf 10134659209) (lf 7969876220142187741192) (lf 10134659209) (lf 10134659209)) (lf 15235375299) (lf 136904835915977) (lf 105564659515436)) (node (node (lf 10671579287) (lf 8191147092427720228900) (lf 10671579287) (lf 10671579287)) (lf 5436465227) (lf 9445854497302812360920) (lf 123159932829786)) (node (node (lf 95669055742114) (lf 7674755369545411149892) (lf 95669055742114) (lf 95669055742114)) (lf 188022797303890) (lf 3211553) (lf 1130507970007253012))) (node (node (node (lf 1187857) (lf 1130517868430622782) (lf 1187857) (lf 1187857)) (lf 105015911211163) (lf 6913040483) (lf 3539321)) (node (node (lf 50029725442067) (lf 8560054939110678544396) (lf 50029725442067) (lf 50029725442067)) (lf 1026930679425286276) (lf 1941613) (lf 136350985551916)) (node (node (lf 2886000675) (lf 7010555472807673069606) (lf 2886000675) (lf 2886000675)) (lf 1712209) (lf 1941725) (lf 9150611997831264501844)) (node (lf 130304007577765) (lf 16711885013) (lf 3522869) (lf 137999044313114))))) (node (node (node (node (node (lf 548869) (lf 138001058578458) (lf 548869) (lf 548869)) (lf 6936768500368374268044) (lf 1117015867454554312) (lf 3359035)) (node (node (lf 2214731785) (lf 1130531062973005892) (lf 2214731785) (lf 2214731785)) (lf 9224218816401005428890) (lf 15369789603) (lf 3416479)) (node (node (lf 10404368998033204142098) (lf 8560172032700990390284) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 15503843529) (lf 15906668716) (lf 105565599039546)) (node (node (lf 11476983971) (lf 936849888703545382) (lf 11476983971) (lf 11476983971)) (lf 1513262256791027728) (lf 25636487262) (lf 126458467762266))) (node (node (node (lf 1409392645) (lf 138004682096672) (lf 1409392645) (lf 1409392645)) (lf 7449600047) (lf 1810525) (lf 3178833)) (node (node (lf 5570207763) (lf 7231817306008113594376) (lf 5570207763) (lf 5570207763)) (lf 105565935583406) (lf 9003074083391570215076) (lf 102265050841116)) (node (node (lf 51129505521691) (lf 1044919782924877850) (lf 51129505521691) (lf 51129505521691)) (lf 57730333745161) (lf 2056439) (lf 116561118134336)) (node (node (lf 125355399856260) (lf 8560172052492199690288) (lf 125355399856260) (lf 125355399856260)) (lf 14295916739) (lf 3547567) (lf 138001058430984))) (node (node (node (lf 1122313) (lf 1130514568285077542) (lf 1122313) (lf 1122313)) (lf 106114751766673) (lf 6510338139) (lf 3178845)) (node (node (lf 14295408787) (lf 855785093397463048) (lf 14295408787) (lf 14295408787)) (lf 1153027620096901296) (lf 1908841) (lf 116558702215196)) (node (node (lf 1302559) (lf 972881979022753824) (lf 1302559) (lf 1302559)) (lf 128107132035209) (lf 206716307046488) (lf 8265123239698251857992)) (node (node (lf 3288637449) (lf 1044949475108126800) (lf 3288637449) (lf 3288637449)) (lf 121510330785941) (lf 3260687) (lf 1130507969470382092))) (node (node (node (lf 94567664820356) (lf 1130517867491098672) (lf 94567664820356) (lf 94567664820356)) (lf 16711688377) (lf 12986944728738600517664) (lf 3359091)) (node (node (lf 12416360585) (lf 7969930263337716285448) (lf 12416360585) (lf 12416360585)) (lf 97926681115941660810297348) (lf 7449976907) (lf 1409068)) (node (node (lf 14966841503) (lf 999900283352629284) (lf 14966841503) (lf 14966841503)) (lf 7449862223) (lf 2056411) (lf 136354475212896)) (node (node (lf 26941055131685) (lf 8191327254005001420868) (lf 26941055131685) (lf 26941055131685)) (lf 6510288969) (lf 3195179) (lf 1130494776001740822)))) (node (node (node (node (lf 1204357) (lf 1130525562596212762) (lf 1204357) (lf 1204357)) (lf 8707709974640019669132) (lf 50033349713947) (lf 3375425)) (node (node (lf 5436088337) (lf 1130531063375659082) (lf 5436088337) (lf 5436088337)) (lf 12953559213) (lf 1876069) (lf 3359103)) (node (node (lf 102814874558611) (lf 8560027921910960783380) (lf 102814874558611) (lf 102814874558611)) (lf 15436726472) (lf 16040902862) (lf 126456320278586)) (node (node (lf 15235113123) (lf 1071957877524906022) (lf 15235113123) (lf 15235113123)) (lf 1008921229322158224) (lf 17249018049) (lf 136354475212896))) (node (node (node (lf 4630683653) (lf 138001058660388) (lf 4630683653) (lf 4630683653)) (lf 16040468655) (lf 6510321749) (lf 3342673)) (node (node (lf 12013707411) (lf 6125057697579801018376) (lf 12013707411) (lf 12013707411)) (lf 105015844126878) (lf 1612349146718330978) (lf 8043645193033766928412)) (node (node (lf 10478164982626875817996) (lf 1044936278955327514) (lf 10478164982626875817996) (lf 10478164982626875817996)) (lf 13490495625) (lf 2056419) (lf 125357211287616)) (node (node (lf 843815) (lf 1044939579503476798) (lf 843815) (lf 843815)) (lf 981901281160872082) (lf 3227913) (lf 1130525561388253192))) (node (node (node (lf 9731907717) (lf 1130531060959739942) (lf 9731907717) (lf 9731907717)) (lf 105564995960976) (lf 123710025195727) (lf 3375461)) (node (node (lf 14295408773) (lf 972878683709308936) (lf 14295408773) (lf 14295408773)) (lf 6644342851) (lf 7047274569) (lf 123155772080156)) (node (node (lf 6375612447) (lf 6494001601647080685604) (lf 6375612447) (lf 6375612447)) (lf 6107521091) (lf 141303956299961) (lf 9150611991234194735176)) (node (node (lf 1333122667527847972) (lf 1071975470918910040) (lf 1333122667527847972) (lf 1333122667527847972)) (lf 9003002018649834406084) (lf 3227925) (lf 1130534357749841932))) (node (node (node (lf 1302673) (lf 1130534360165761072) (lf 1302673) (lf 1302673)) (lf 172627486793770) (lf 9445746397716005191888) (lf 3252619)) (node (node (lf 101165137297544) (lf 8560262102494514708488) (lf 101165137297544) (lf 101165137297544)) (lf 125908377182403) (lf 7449894987) (lf 8412697176895033917484)) (node (node (lf 10625756950164884652048) (lf 8191210142822503530532) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 16040730831) (lf 2105595) (lf 2031736)) (node (node (lf 11068532859376786292772) (lf 8191327260602071187536) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 66526426865737) (lf 3522861) (lf 1130507970141470742)))) (node (node (node (node (lf 1597587) (lf 138000118136864) (lf 1597587) (lf 1597587)) (lf 3288719399) (lf 122610245066955) (lf 3547567)) (node (node (lf 14026940557) (lf 1130525566756962392) (lf 14026940557) (lf 14026940557)) (lf 4362592315) (lf 13134568226422340206628) (lf 3506559)) (node (node (lf 837756402579759250) (lf 936849887495585812) (lf 837756402579759250) (lf 837756402579759250)) (lf 57729796874309) (lf 131407076245678) (lf 8265123232001670463546)) (node (node (lf 368677) (lf 936849888971980842) (lf 368677) (lf 368677)) (lf 123159329702032) (lf 3195139) (lf 1130480481410842632))) (node (node (node (lf 11074084997) (lf 1130525563267301412) (lf 11074084997) (lf 11074084997)) (lf 12819226791) (lf 15101305051) (lf 3539285)) (node (node (lf 14161207443) (lf 8560027915313891016712) (lf 14161207443) (lf 14161207443)) (lf 175926223028256) (lf 16577798375) (lf 7822320292945868685340)) (node (node (lf 103914386137229) (lf 8560226083593100328986) (lf 103914386137229) (lf 103914386137229)) (lf 15638143177) (lf 1859763) (lf 123158724870216)) (node (node (lf 15436464295) (lf 999906881764573252) (lf 15436464295) (lf 15436464295)) (lf 51133264076821) (lf 3195149) (lf 1130485979237498892))) (node (node (node (lf 1155085) (lf 1130507971483648042) (lf 1155085) (lf 1155085)) (lf 102266595197074) (lf 1008928926708908190) (lf 3457383)) (node (node (lf 253975) (lf 8560145008904202862600) (lf 253975) (lf 253975)) (lf 1728707) (lf 13282196222757368004680) (lf 7084387488397454164012)) (node (node (lf 4228112407) (lf 8560054952304818077732) (lf 4228112407) (lf 4228112407)) (lf 14631395522) (lf 141303956185273) (lf 123159530176596)) (node (node (lf 102816082665643) (lf 8191291221909447508030) (lf 102816082665643) (lf 102816082665643)) (lf 9003002018649834291348) (lf 3244315) (lf 1130494775867523092))) (node (node (node (lf 1695903) (lf 138004682702958) (lf 1695903) (lf 1695903)) (lf 105016045559963) (lf 1153045214564909264) (lf 3449251)) (node (node (lf 118759605059720) (lf 1044912086343483404) (lf 118759605059720) (lf 118759605059720)) (lf 125908377182341) (lf 1630363545496207434) (lf 123156845821996)) (node (node (lf 10625756967207516209168) (lf 8560289139485441769508) (lf 10625756967207516209168) (lf 10625756967207516209168)) (lf 1827023) (lf 2105581) (lf 123159530176596)) (node (node (lf 130304007577771) (lf 8781695136252470034526) (lf 130304007577771) (lf 130304007577771)) (lf 15101272277) (lf 3424565) (lf 1130522263792844822)))) (node (node (node (node (lf 872488965) (lf 138002265882656) (lf 872488965) (lf 872488965)) (lf 4228243499) (lf 9224371956933029675162) (lf 3162443)) (node (node (lf 936845489248239752) (lf 1130534363923857512) (lf 936845489248239752) (lf 936845489248239752)) (lf 532543) (lf 130307497435301) (lf 8264916049926136627228)) (node (node (lf 981886983952621714) (lf 882806692101259286) (lf 981886983952621714) (lf 981886983952621714)) (lf 57729259970569) (lf 2023669) (lf 109964048269376)) (node (node (lf 125905692565637) (lf 936849889374634032) (lf 125905692565637) (lf 125905692565637)) (lf 745555) (lf 3318163) (lf 1130493675550572552))) (node (node (node (lf 13221601413) (lf 134702523793446) (lf 13221601413) (lf 13221601413)) (lf 4362477615) (lf 15101304989) (lf 3490135)) (node (node (lf 1946329107) (lf 8560036922513145774088) (lf 1946329107) (lf 1946329107)) (lf 9445602264933595545776) (lf 16577847527) (lf 1277980)) (node (node (lf 990895282651873428) (lf 107764488110112) (lf 990895282651873428) (lf 990895282651873428)) (lf 114912455598217) (lf 2007269) (lf 8265096218100487585864)) (node (node (lf 7046750245) (lf 972888582535184458) (lf 7046750245) (lf 7046750245)) (lf 12544200349672429731860) (lf 3326221) (lf 1130494775330652172))) (node (node (node (lf 95118293082253) (lf 1130531061228175402) (lf 95118293082253) (lf 95118293082253)) (lf 20669825044) (lf 53332690018385) (lf 3457387)) (node (node (lf 12416376981) (lf 8191237149027105013768) (lf 12416376981) (lf 12416376981)) (lf 1613893) (lf 136904835899593) (lf 116559775957036)) (node (node (lf 12819095707) (lf 8560081973902582349860) (lf 12819095707) (lf 12819095707)) (lf 6376005711) (lf 9445854497302812360888) (lf 125358956118106)) (node (node (lf 102266259734699) (lf 8560199085085080240196) (lf 102266259734699) (lf 102266259734699)) (lf 1777753) (lf 3244321) (lf 1130514567077117972))) (node (node (node (lf 1140957193) (lf 1130522266477199422) (lf 1140957193) (lf 1140957193)) (lf 102816351084699) (lf 827491) (lf 3187075)) (node (node (lf 50031738724379) (lf 8560081960708442816524) (lf 50031738724379) (lf 50031738724379)) (lf 8412670170696942895236) (lf 893029) (lf 105565599039546)) (node (node (lf 11208532131) (lf 8560081975002093977638) (lf 11208532131) (lf 11208532131)) (lf 12396644407632502259728) (lf 1941693) (lf 126458065109076)) (node (lf 103915728511117) (lf 136904298930377) (lf 3359031) (lf 1130493676758532122))))) (node (node (node (node (node (lf 286739) (lf 1130507970409906202) (lf 286739) (lf 286739)) (lf 8707709976289488486564) (lf 1794139) (lf 3391803)) (node (node (lf 3288473609) (lf 1130517869235929162) (lf 3288473609) (lf 3288473609)) (lf 12953559227) (lf 15504007363) (lf 3441021)) (node (node (lf 10404369013426501156891) (lf 8781695091172493295628) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 13826064578) (lf 1957999) (lf 8043681238323460374586)) (node (node (lf 12013854883) (lf 972878685722574886) (lf 12013854883) (lf 12013854883)) (lf 123709085573321) (lf 25636487230) (lf 136354072559706))) (node (node (node (lf 2483134469) (lf 1130494776941264932) (lf 2483134469) (lf 2483134469)) (lf 11879702699) (lf 6510321755) (lf 3211601)) (node (node (lf 1812127763) (lf 7674539163777948139528) (lf 1812127763) (lf 1812127763)) (lf 105565935583390) (lf 9003074085041038983332) (lf 8043618171436002656284)) (node (node (lf 15944730714125) (lf 828753601236353050) (lf 15944730714125) (lf 15944730714125)) (lf 14027399365) (lf 2023651) (lf 8265123235300205346880)) (node (node (lf 125355869642884) (lf 936853188446388286) (lf 125355869642884) (lf 125355869642884)) (lf 14295916691) (lf 3383707) (lf 1130507969201946632))) (node (node (node (lf 4899020805) (lf 1130517866820010022) (lf 4899020805) (lf 4899020805)) (lf 864788446912544912) (lf 6510338127) (lf 3318163)) (node (node (lf 117108525670547) (lf 882806691161735176) (lf 117108525670547) (lf 117108525670547)) (lf 1597507) (lf 66527500755045) (lf 9150539909450900865052)) (node (node (lf 2214846491) (lf 999903577189629984) (lf 2214846491) (lf 2214846491)) (lf 8560262142083443753096) (lf 25233924200) (lf 123158724870216)) (node (node (lf 7046832165) (lf 1071971072872398928) (lf 7046832165) (lf 7046832165)) (lf 117112149942421) (lf 3293455) (lf 1130514566540247052))) (node (node (node (lf 253969) (lf 1130522265537675312) (lf 253969) (lf 253969)) (lf 16644571321) (lf 12986944727638820388896) (lf 3391859)) (node (node (lf 14563844233) (lf 8191291192222633558024) (lf 14563844233) (lf 14563844233)) (lf 11953940565910847266820) (lf 7449976875) (lf 136350985551916)) (node (node (lf 999903581552459926) (lf 1044936279626416164) (lf 999903581552459926) (lf 999903581552459926)) (lf 14027448523) (lf 2056379) (lf 1867876)) (node (node (lf 26941055131661) (lf 8560262135479863541828) (lf 26941055131661) (lf 26941055131661)) (lf 8120967257) (lf 3244331) (lf 1130496975025029142)))) (node (node (node (node (lf 1335429) (lf 1130534358689366042) (lf 1335429) (lf 1335429)) (lf 8707709976289488437388) (lf 12765570287955625001034) (lf 3408193)) (node (node (lf 5436219409) (lf 1130534361910591562) (lf 5436219409) (lf 5436219409)) (lf 12953559197) (lf 55531981545509) (lf 3383707)) (node (node (lf 120407060603027) (lf 828753600833699860) (lf 120407060603027) (lf 120407060603027)) (lf 15436726466) (lf 16040902830) (lf 1523770)) (node (node (lf 8338730055520019054755) (lf 8560145025396877279270) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 114912791167120) (lf 17248821441) (lf 126459138850916))) (node (node (node (lf 4630814725) (lf 1130507971080994852) (lf 4630814725) (lf 4630814725)) (lf 11745452199) (lf 6510321693) (lf 3391829)) (node (node (lf 14161191059) (lf 6493992579054663139336) (lf 14161191059) (lf 14161191059)) (lf 1581121) (lf 15638257891) (lf 8486367050803601473564)) (node (node (lf 86322065875085) (lf 8191210137324945391642) (lf 86322065875085) (lf 86322065875085)) (lf 14564335817) (lf 2056403) (lf 126456722931776)) (node (node (lf 11678310562) (lf 909834889216999492) (lf 11678310562) (lf 11678310562)) (lf 1744981) (lf 3260681) (lf 1130531058946473992))) (node (node (node (lf 13490004101) (lf 1130534359494672422) (lf 13490004101) (lf 13490004101)) (lf 105564995944592) (lf 123160269373646) (lf 3391845)) (node (node (lf 117108525670533) (lf 999900281473581064) (lf 117108525670533) (lf 117108525670533)) (lf 1614019) (lf 8121032805) (lf 125354795368476)) (node (node (lf 2080595991) (lf 828753601907441700) (lf 2080595991) (lf 2080595991)) (lf 1486237360290619458) (lf 136905775456473) (lf 126457259802696)) (node (node (lf 1400875) (lf 1044957171689521246) (lf 1400875) (lf 1400875)) (lf 9003002018649834406036) (lf 3277077) (lf 1130485979774369812))) (node (node (node (lf 1433745) (lf 138001461477438) (lf 1433745) (lf 1433745)) (lf 172627486793754) (lf 1013431976714764496) (lf 3375481)) (node (node (lf 118757323341960) (lf 8560289124092278980616) (lf 118757323341960) (lf 118757323341960)) (lf 125908377215173) (lf 7449894955) (lf 119858310889516)) (node (node (lf 10625756967207516225564) (lf 8560145024297365651492) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 1695947) (lf 2056429) (lf 8412697198885266473044)) (node (node (lf 11068532857727317475340) (lf 8560262142076933308496) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 66526963769417) (lf 3309873) (lf 1130511268676403222)))) (node (node (node (node (lf 1597603) (lf 138000520839200) (lf 1597603) (lf 1597603)) (lf 4228259887) (lf 122610245066907) (lf 3195205)) (node (node (lf 11879456905) (lf 1130534362850115672) (lf 11879456905) (lf 11879456905)) (lf 4362592315) (lf 13134550210374361710628) (lf 3539327)) (node (node (lf 981871590655615122) (lf 1044936278552674324) (lf 981871590655615122) (lf 981871590655615122)) (lf 44535120437257) (lf 131407076245678) (lf 119859250413626)) (node (node (lf 827429) (lf 1044936280029069354) (lf 827429) (lf 827429)) (lf 1728595) (lf 3219847) (lf 1130485978969063432))) (node (node (node (lf 13221568645) (lf 1130534359360454692) (lf 13221568645) (lf 13221568645)) (lf 16040452263) (lf 14832853205) (lf 3359063)) (node (node (lf 12013756563) (lf 6494001586253917896712) (lf 12013756563) (lf 12013756563)) (lf 175926222913568) (lf 15638257831) (lf 116558702215196)) (node (node (lf 121506572181645) (lf 855774093314916384) (lf 121506572181645) (lf 121506572181645)) (lf 14564270217) (lf 1728691) (lf 125357748158536)) (node (node (lf 126455515504802) (lf 1044942878038360132) (lf 126455515504802) (lf 126455515504802)) (lf 48933972254741) (lf 3244301) (lf 1130488178260787212))) (node (node (node (lf 9887652997286160605188) (lf 1130514568553513002) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 2523172) (lf 123160269275294) (lf 3228009)) (node (node (lf 10671546515) (lf 7453367386077380771848) (lf 10671546515) (lf 10671546515)) (lf 1859779) (lf 136904835916005) (lf 105564659515436)) (node (node (lf 6375596055) (lf 828759099465662500) (lf 6375596055) (lf 6375596055)) (lf 119860593516738) (lf 141303956054201) (lf 1736788)) (node (node (lf 102815948431523) (lf 8191327250706466537534) (lf 102815948431523) (lf 102815948431523)) (lf 6376071191) (lf 3391773) (lf 1130496974890811412))) (node (node (node (lf 1695919) (lf 1130511271360757822) (lf 1695919) (lf 1695919)) (lf 105015911276715) (lf 1153045214430691536) (lf 3473785)) (node (node (lf 118759605043336) (lf 8560027917512914272268) (lf 118759605043336) (lf 118759605043336)) (lf 1026937276696404162) (lf 1630363545496207402) (lf 125355869110316)) (node (node (lf 1335331) (lf 828755801064947750) (lf 1335331) (lf 1335331)) (lf 1958095) (lf 2105565) (lf 9150593983432754987092)) (node (lf 95119232770189) (lf 136903762026697) (lf 3473717) (lf 1130525562327777302)))) (node (node (node (node (lf 1409359877) (lf 138002668584992) (lf 1409359877) (lf 1409359877)) (lf 7449468971) (lf 9224371956933029609626) (lf 3195211)) (node (node (lf 1204243) (lf 828739306377019400) (lf 1204243) (lf 1204243)) (lf 516155) (lf 9003074085041039229124) (lf 8412490002516081475612)) (node (node (lf 1286173) (lf 936849887629803542) (lf 1286173) (lf 1286173)) (lf 57730333810761) (lf 2056437) (lf 116561118134336)) (node (node (lf 94569074278532) (lf 972878686393663536) (lf 94569074278532) (lf 94569074278532)) (lf 680003) (lf 3326211) (lf 1130494775062216712))) (node (node (node (lf 11074183301) (lf 138001058676774) (lf 11074183301) (lf 11074183301)) (lf 4362477613) (lf 14832803997) (lf 3359067)) (node (node (lf 5704491029) (lf 828759097586614280) (lf 5704491029) (lf 5704491029)) (lf 1153027620231151800) (lf 16040911015) (lf 8265096193911231774748)) (node (node (lf 990895282651873420) (lf 114361557975072) (lf 990895282651873420) (lf 990895282651873420)) (lf 119310502109321) (lf 2007253) (lf 8412670170690432434248)) (node (node (lf 3288653833) (lf 1044946176573243466) (lf 3288653833) (lf 3288653833)) (lf 12544200348022960848916) (lf 3162383) (lf 1130496974353940492))) (node (node (node (lf 95118293049477) (lf 1130534359763107882) (lf 95118293049477) (lf 95118293049477)) (lf 4228177943) (lf 53332690018337) (lf 3539307)) (node (node (lf 14563860629) (lf 8560172030501967134728) (lf 14563860629) (lf 14563860629)) (lf 55531042054213) (lf 128108541542600) (lf 119858310889516)) (node (node (lf 14966579355) (lf 855785095276511268) (lf 14966579355) (lf 14966579355)) (lf 7449747535) (lf 9445854497302812229816) (lf 1785946)) (node (node (lf 102266125508770) (lf 7969930296323065118788) (lf 102266125508770) (lf 102266125508770)) (lf 6510288981) (lf 3277089) (lf 1130534358286712852))) (node (node (node (lf 2214731789) (lf 1130525565012131902) (lf 2214731789) (lf 2214731789)) (lf 9224227824150620029098) (lf 843875) (lf 3219847)) (node (node (lf 50031738740763) (lf 855785093665898508) (lf 50031738740763) (lf 50031738740763)) (lf 1026937276495052932) (lf 892973) (lf 8043645209526441345082)) (node (node (lf 11476967587) (lf 855785095410728998) (lf 11476967587) (lf 11476967587)) (lf 1513254010252492816) (lf 1810621) (lf 136353669906516)) (node (lf 130304007577741) (lf 15101272265) (lf 3408183) (lf 1130494776270176282))))))
set_option maxRecDepth 524288 in
private def p21921 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x36c09e4acd8ae615c4018803302812b2e1b38ac88b4301ac2d085c88b87170c0354ac98aca0d4a563c56508b12b1600981e0958708c40f048758aca0d8c51f88628d37180c43a869a957700d45114aa9811e0d7c2f747c186ce01e234dcaa9034e08d42b985710ace159415681af00ea05140b2815d002e05f409f835715762b0c40b88030f8220ac428886910c6048c20581e90d352b0e56184f1043220743e388091116022c091836515252b0e2b98571027e15943df88291002205442b885b03d6048c205869a957705840d38abb0fcd21d611a8a7110e92b062b9856d0ace0b141524abf8a121cba2f7c06b0b8e09042cec59d0bdd29ee0358a7b0b5121d643a8abd846a06ba55dc0170aca01d40b08357151713c43f84875801e15cc2b7823510ea081c53b806490eb159c55d46038ae615bc2b3860310ea2a8c11a8a8b040e2aee0c281e095730abc0b54ab78ace0ae41524aa390ea20dc5518a77109e06ec0de87b1113a00c455ac33900a52ace11882ac9517159c54582a4950308ac54848759546180c0fb81f910be21b41098a81028a05940b0815d11361fe44078825112e022c0358a7310ea213a557c2af054921d604581bf0f6221d45578596956308d41564a8195462a0408f803b14ee018a557c0e5104a04843ef4a8195022092555c4d903492a0654880771546180c0fc886d01162a040fb885f0426159c2b282a5055e05ac2ec85930b7e01ac44b8a7e95471f343018aa9104a01fc1158aab10be2a8c557816502c2057444d87f9101e048c44b8a810b2e01ac10d81af109d2abe3018aa90456159c5574aa38c062aa4115856715462abe54582a895471f34301882500262a3c40781231556217c2b9856f041a05f4427821b002e01fc540856500ea05940b0835711361fe44478897014e102c5514aad8cfe174a555c7cd0c062aa4412807f150208ac0f185670aca07c40f088370026005c0138a8f101e048c02b85b30b26174455582a900ea05940b0835711361fe444780a708160412555c60315162aa62b9856f0ace082c107823115492a9e1078aa582fe0782551c10500d6174c33f85c08c07180c43a4aa18b262a7e2ec816c8b2f029c2cb4a9d82d62a6e0358a9994f6176254bc5670aca0462546c2ad04560b12301c567151a180c43682b905522a5603682468c07069c42f860303ca20dc0f387cd00762a344128a95023e29dc0304a9581162a041098a9102ca05840ae889b0ff2203c44b8a93814e01ac2cbc5bf0b82164c2cb85d90ba605b422181049523159c1564a8f82ba2982546c603034e217c2b9857100de01cc11a822b109e21b40f281e7106e1f3401d8061037e1ec40cf80e50026298409e4a798bb619fc2e5460394f2159c1568603046a08ac427886d0372068441b4a798aca01b40b2815d113629e434e4a8b857221d20d3c567034d2a260468892950b102c5424a878d22196e342865a950b0d4c4474a838ace159453e41a7846207720d0c1a1001e069a540c1450ace15940a38149101e29f43fc4a7f88b2226a53ec0b1023929ee33e85be94f3203c4128a6f0ae615c42b2840b0d3604fc09e803900c929be08f812102461f7c3e68a638072018244bc56506c21a7651f888e8c0729dc149869d046a08ac427886d038206fc44e87b110ea29bc02980eb0c06298a34ec567054a0ab40b2815d0d3a1ec443a82b910da06fc0e2884f14e220da34ec875104a203c44d85730ae215b407580e5112e11c43ef813d08be048434e4a778ace29d6036806f055929ce11a8a7182fa06ba537c56f0a5a147c01a8037094929b6167830a94d7004400b819e94d300dc50a4a678122014a531ca6309ba1bea2d3c68d0b4e2996340856a94c715b4292851f0ab61b9a530c5670aca0472503c37508b1180e2628a06854f0dd423642a5854e01cc15245a58b4a180a52bca570c0906260c381890a71294652886048be71a142f945a38ce6168c30882b294bf01dc22b4a5d83060062306c2b504c618342fec68f0bf9296e0b482b48beb17d415a85a30c2129663468a578d1e17c252ac259146315ac51885f494a706b413046698cd2146a318c6750c6118fe347863e94a31a3c33746378d1e18da527c56705020a0c12881da949b19d42fa448b802600542454a4b851e16021cac22f03b50e2e1c580710729292629e849f0af60f32523c29d04c129161cc83ba830306040bf8a3c94870a0451e817f148308c40ed4a3f86de0b4c1ab44c78ece1db4263876a8ac7162c2b142858ace0a241424a3d8ace0a1251dc06d00e2114251cc37502c6114251bc28d0b0128d618484af895e12d429c4a3382c60362518c6750d0d060e0c081830a7128be1b78306945b156c2a0830e94570de403c4a298b1a158a513c5410ac128961ad838094470d140294a218a76158a50fc36b0725287627184df0a82157c2b685389437025c0294a198682014a50bc67d0c491456116851488a71ea420587ac889f114c03a844e941f0da45074a1581320cf40294a1386d20ccc1844a1186d20ccc1834a0f86660e4a506c68f0d01282e2a384950c9f19c4342864e9413109c2084389870e0e2403c4a078a8e161c502c66f14071a3c3464a018172045a4ffc237035d27f61f383e30ee927ee1d283a7003127e614a826c836f061411781b693ef109c221839d081d) (ReplayFast.packedGroup 6 0x144a5c4cb6503ee2e225c6cb350f7a12cc3ff8085028a01cc2b38b1504d620e40f08b6502fe2e2657d883a966b12cc3ff8b5b010a05140398567024605ac58a85df04d6198441c85b903ba078c599c01d00ad209e0a2807500e62d940308839104e08741358179162a04843ea87d103c6074c28985e5109e19fc5728b5c962b029c5c48102803712cc042814500ea15cc2b8856d04be201c58a80a70036047c09f8b3502d60b042ee866d0b3216b45998b8b8096002c5c2c311058e0c1a599c06d00e60084599882e8037097c00d4b5b8ace0abc1528b8504be2cd400dcb5b0966034c0b385650036113c22d8b8a803701b400d801d00c61f125c5c4b3100e02140a2804b0b5a19b42ee8b8b02d92c56039856702ee05ec58a4b5b81a612cc0b3856506222e3443d8b5b10ee0c6c43e846b089d2e2e03687db8242048c3ed8b830f892d6e03a8b3c966b12cc2b382a504be034c0b38085028a01d42b2811f166a05b42ee866d0b5a2d6c188844f171a21ec235887d06362e2a5c6c31100ea0c5c5c5cb3d10ed2cd62598567054a034c0b3856516692d6e2b98571096604fc2b382a501a6059c2208085009600840df8b5b15712e262b285d30cfe176c5c3cb3502d92e161578567054a0a744204b838072018a5c0c01d0246015a5bfc85f16b220da5adc073167620d40b2825f105d2b8e10e821310c1226625f87b5947e222a25fc07500e60d8c28b889a896712fc0af87b510962dec41a8b3710b601d40398565039206bc44c801709660d5c44d85b589e2222a25fc7b502ba051403985650ace12fc5ad884110262b8c5838b7f10722c240f081e3002605fc08d8827023e2e0433f85b500ae1ef45b281c510752e062e085db00d60a640b54b7f8f6a01d40398b79108a13c4289884e960f007400f87bd160e1f525bec023063a012a571c56515c52176112885e897f01cc25f885d14e222362b28a3f1061217625f807500e615940d781b5002e0d5c0e484b7111912fe59b8073097e13c45bd8829905207240da84b710b92dee0398a70897f01cc0d781b502fa12fc41b84b7039222725bcc565147d2dde03a80730a2f12fc28b4b7588c20e0a259c07500e612cc28b4b7386ca225a5b8ca3f1039204640a8b5910211ed60ae807500e615943da825f037e06ec430882f16b221542898b6f91062a962788a3f10f12a660358a9902e51ed60ae8a830f6a06fc55c47b595062a943da801d02be1fdc5b7815d0fda08843f08085028a01cc03585bf0cfa17642d9806d0aca159c5b8811b023e05ac02b82af03c6091a5b8ca830fc202ac3e7812900b12a96541815f0fee2dbc0ae87ed04421f84042814500d616fc33e85d9160e06ec3f18aa500c12dbe2b2836116db28fc3f84b1f86c201aa55cc86104be1fa2552c11f150605143f187e115722c7a323c56704562c2a2f4c6470bd120ae2b3882b154a21425b5cb6b101d2d660bf8b58942f11841ae8a1696d709ac42f46198cda18625b4c17f04152d9e15c824c96cb159c0f981dc96c708b42894b6195a601aa5afc17f033d2d762e0806a942f01ac1c18a170b7d2d6e04288128f87047c09180610f852d662b381f103bd2c4e296852516252d5e57485b696ab09ac0e94b53884e0e74221841096a308ac1544b4580e62d125a7c5730ae215942b38229048e01b40498119169b29840558142969708fc15b4b49844e078259bc567166d2d1e3428606968b01b41264b438ae215942b6844f08b20e1c23b4b418c5a182c2de4b3f86d22cf616783069677024c0fc8246967308a41264061812607e403046738ce618422d0c5a10c592cde0c2822f03c12cd622d844e966707e41254b31845206ba597c547165b15ac33886850d05178e2fb86630bc52cae00680310286046a54dca9b02e12ca62b9856d01ca0afa581c22d16052c9e13282be964b08a45384b23837220ba58fc5730ae201cc0368b1f048d2c862b28567023a04642b9857100260034055819f163f07e40a14b1d81ba20ea320c6850c812c6e198838e9633151c13081c1056519ce33a86728b8f171c0354b17900e2a0c3f6462f8d0a18ba58ac1e110a92c4e2618b1186ee144a587c4490b112c3643c836311052c262b38b08961705741564b0983be0774009807314c12a0e0ad8a82960f15942b380ab025e046a582c29f04dd2c0e1b685128b97172c33f85aa90132004278880888a7114c3cc4b0186f2144a57fc36d00f12bf6109821510712b8e1b08ae295f7071441347d38472144a3e8c06d14c51ece3e987d10f6604843db47d18252048c3e847d38fa61fec09387b895f3159c13282a495ef01d42894aed89e220723ddcaed0f761efa57ac16508b12bce0188a6695e3159451f885695df06e40df879c95db07ac0f3882895d71774574c66d0b59164e2b28a3f0f51037630182190d36159c5728ae70b26058454187ff054a204c157814701ba1f540908a9c8b271a6c57387e50b2605244094ae78116204a2c9c69b0c062b9410c806b0b7e164c2ec88130ace159415282af02e6116c227844910952b962b2836315c728fc4224ae1811e01aa302c68f0c092b7e03a82ac95bb022c043879a8f7707943dd4adb8cfe16d2506c51b0ad628343324ad98b4e1622030c03b00c12b5e5678ad095ab0dd45634ad38b7e19f42d94ad180620182567c5730ae2)) (q (ReplayFast.packedGroup 6 0x1c2b38a8b055a2e22545c40b1053160c44747ed95d2179a3e1c7c3162208b411b8869037e212a3e1cb1100ee102c2b28353046e08b42f7c8630a2f06fc42244b38ae615bc2b381dd03c201e40bf84b28003000402544e784720ab2259c095041d05e61b6801b8466144a003c007010a022440f8acb103a006c59b8815172203ee2788824800f006c03a80730aca001c51f851716cd001e07d801b028a01d403985650bde05940b187c31722001c51f84b309ce174c33f85c102f201aa273c105020e029c13587ec896701cc03a801b02ca1f0c59b81451052139c0354007972217bc0b280fb0aca159c08f84b3000e28fc586889984d61c22003c11f09662e440398075003617bc0b287c302c603ec0a2806d0aca01ac2e0867f0ba617940038a3f1516029c084826b0fc51f6e002804a89672e440398075003617bc0b287c3166e20a425945ef80362cdc3ed8b9100e601d43e18603043e17bc55b88528fb72e4400d85ef113203ec59b814500d61f6c55b86031526159451f84f110e12abe188804a9527006c59b88528fb7170433f85e50ba605142b287db020e22341358b6e8fb70514036811f111a001c53787db103529be2b28a3f0b6b160c2da4007904a220c537826b03c6042400381d2911b215442d87d18b06217a2e4c5c900d516b63fb840b0fe1059e44d840b0d3903ee00d814500ea01cc2b2816702ca058c07d87c30b5a1f4451f851702f32c34135882d162a05e2416c7f906c61fc23e8cb370a2e20a23e1c7c3043a087c28b88828f872cdc42a851710b916b607d816702c6006c0a2807500e6159403585c10cfe174c51f851709ce16b408180a715161fe22d6c16701f6139c2df867d0bb205940a2856504d62e1c40d44e78b7e19f42ec816500362cdc42a8ac1102903ee2738b9101f605e63e1882481f7006c59b882900d203ec07e811f0bde01d40908123105a0d8c56487dd0f8e01843e8883103c600840bc81d30bce19b42cc85ad171520b61a5869c90532bc41b1885e89cf059c0b2801b166e2ddc27384ef90ba2dea273c16702ca2ddc08f84b308560e7441484e709de2832414c69d09e613ac50644b380362cdc0a2806b0b7e19f42ec85ef00e6215442f8b3500c220a20b3c4b300362cdc0a28567170222645c6816716ee180c10f806b0b7e19f42ec882d111a2abc411488d905a006c59b8b8109662e340b38b770c06087c44c81450aca102c51f881d15261fc2416c4b300362cdc5c08b8d02ce2ddc3018565105a03f408f84b300362cdc2f78899028a2e045c6816716ee180c10f806b0b8219fc2f28565081628fc40e812102461f743e380610fa2078c4464b7796ee006a44cc07500e615942898b7311312e3600d8b37170205842b28b91171a2e4e416889a971b2e2420585830d3b159434e4b898aca21fc51f840b10f12e06578840b10b52dee42a821f11052abe557816a911b074c0bc883709e222325b8c81502421f5a5b6c06d00e6092a5b3c01b166e12cc5adc809101d2b06259801b166e20040a28ac0966b006c59b8815096620040a287bf0246160c42d8ac182c61f9c58a829502d5217610e885c950b2ba431445ef80362cdc2f7885100ea01cc2b28a3f10c6145c435c4f110d90d361358009069a04222f7c07500e6144c2f78825003617bc59b881509e215945b845ef8ada15cc00d807500e6144c34d82c1166e159c2f7823f0e0a074414f88548bdf006c59b807500e6144c34d882b0ada15cc16084b3028a21ac2b385ef0e0a142c5b5888290d70ac400d81c510d5225e2df806a8dab0ac413586d490d72dec417482b95c6085c42a401b80ea01cc289801a902312c443540e984d61c5200dc01b02c203a43ecc7d90446089442047d9909e088444140e98fb2006c0b080e900e6159c408884f104a220c44d882b10be07840bf81bb106d20ae259880f028a225c03585c10cfe17942e9807500da1594135817b03a6078c5378a85020d204607488111056212a41ac3630f6920ae415885b0aca20b627887b4905701cc2b381e102fe06ec41a481180360584408882d158201cc0df81bb1055209e3ff81bf10052046259856510221ffc41384b315cb2d640dd87fc902320b4572881303762042572c3650fb20514035882d0b7e19f42d9801b02c2160c039856710aa07745b281e317021f12560c583108120b600d816100ea15941a987e58b061f8e27888788fb301cc042808700fa022441288170f72207c5b28acb15da2052074c1630037006c3f281bf0fd22e440dd87e316b21f9c2b287f909e22db200dc0e904be006a3e1c56506c62dc200dc01b1036006c074806d00e606fc40c8b67102d165e34286670a3506ae197839281d3006c40940dd8aca159c14f86fe80372d6c00d80e901ba2adc41f40dd80362d6c074807500e620ec560851301b903a60b2859701d2177c33085c5010a051403a81bf035621a403583611592218a074c145010a05ac0b9856d0ace0a942b98597058a059425981bf100621a4090845f0fb203a4433459782ca2adc4398597037620b22cbc4b3100a02140a2807516b21f0c4298597043601ac1b08ac910e1209e51f88088037034c259816716b60214039801b0ffe210459a87bd171a047c09087d50fa22e244138841107208740f1814510762e444278ae50bdd2e4603a8b8f80e6) (q (ReplayFast.packedGroup 6 0x1eda562c00106ea021c30f87d900ee001c2b285670f6e2b06541811d0026078451f8ab38fb61f9c2788a81908a1ff612f87f08fcf1fe43f1c25f109d1f6e41c825f0fcd1ede044835900ee00042b28567101e28fc4048b5916ca07743fe87b703c601ac0108ad300b51f262b28567000e16d23e1c1550ff21fc43dcc4f10fcd1c1e110883889672a5c08e80ab096601e230fc22d162116d608e8013166112ce049814286f7000400385650ace201c42a8ac50239021e0aa81590fee2a0c4064001800e000403d808701120dec2da886515962b0430f84b30c05187e11c8afe8b6b0dec00080850c3d0dee0008087010a205c000837b010a206a1bdc0070002021c03e80890fb60dec3e48229162a1ee403d826b17360dac2da80070002021c03e80890fb60dec03d87c917360dac44d80010f8615942b380490e0e0e1c54047c98f720004043807d01121f6c1bd87c911062b2c3f147c98f7200040428565147e2bb43dc826b0fb6213c3e18001010e01f404487db06f615942b3804903861c1c198889c8f7300040438085102e000403e80850f710dee432887b11261f242c1889109e2221c1b8837a8fb71f6c1b68b6300022a460438085102d1f6e000808900fa021c03d800710ca21ec3e4822d04d601e41bc87db00021f0c2b885650ada159c024870715020ffc236489985621bfa06ec29d01b91ed62b287b490eb217c59b8b6e8d3721d443644e78ae615b414e82c101b912ce1b484b309e22142259c2310965000600084e711321a6c54881bf16392a4600084e711321a6c55180070ace2a4455988509523159451f84f110c5226627380070aca2dac5868b3711322a442c18b7a9523139c5868b37113203e45484b0d961a2dc45868b810b0606fc5bf884a9703139c5868b6f837e213a5b5c4e716de2cdc5b588998aca22625b5cb3709ce03e41ba8b6a96df2c345b78b71837e21025b7c4e706ea06fc5b84b6b96de160c548cb6b15212c3600084e710c221b45d28b8116192e960008375161b160c43444e7800e159c2738b0d17470ddc5c54b0d86ee00045868b8510812c365868ba306ee144c1198ac8974700041bb8b8b10762e16408850c961b09ac5484ac9837e20e2548c7c30aca159c38b40e98aca14243c2400180022cdc11480e906b2144c5b9800715aa2dba1bdcac9110d03a60008229000e159c15680e9000208a459b800706f6144c5868a9117092c36586887a86f70dd41bb8ba306f6160c5b74ba386ee0da44494b9386d22162548c58300f2026c44947db86f20db444840e981d200040038229152103a63ed800101d22e2c5c2cb37000e15945bdc45916df15945c9885a81d3000459b856516de2264220858301d12dbe3ed8b9700011f6e0008229000e159c15687da950315942b384490e291f6e3ed83750f891f6e0008b3706ee15943ed889996de21523edc001166e0ddc277806b0f8615942b387db0b06226441ac37510b51f160a8815310fd1a7623087808c3f001c115856705520ae440c400180020d360038a80800300041a6887b0136001c2b2861f16c6220c51f887900f2089c5d3461f80020d341bdc36910f50d360038565069a0d6422c856506f62dcc41a889a86f70d645b1434d96fe00045d18b630fb2159451f834d0b6a001c2c1889110b6026c163434d82a201ac2e0867f0c3e174c3e18b7b0d3a0d341a741098cfe187a000c001000e15940848458858f089c03c410986ea00063e185650f8a0424000887f1082054c51f887916c61f6403585c10cfe187c163834e821315941ae835b0f6900063e28b630fb2159451f815100d600045c28ba50b6a03a2000c5c10cfe174c2df867d0b5205443e1837b175209ac00081089753159451f8ba58b8219fc30f87c3174a2dea3e2c7c30aca01dc1ac8ba310fe054c51f837710f21f64441806b0b7e170433e867f0b66187c1a780050f8a2e9e27888548f8b159c5b281dd0f8a21de0f1805a858f159451f8879058e0b2443b81c303762204417832b0936010c17d4ba386b21f0c2b2815106ee1f6403585c10cfe187c51f87db17462e962c1834f11152e8e3e1837706b205443ec806b0b8219fc2e98009053e04223edc5c10cfe174c0a8869d16f60d343ed4b719096160c42747db8b8219fc30f83590f860d3c34e437b8b7e19f42d487da81d30dec2b6857108e61f0c2b28567113620945bd846101d1027e06c815100ee159c009809f01520784084810504d62dc25d0c36b00f12e7e0498b9a973b15941ab470d8ace14243864b9b845201e23dcc81516ca1ee23e4c7c916ca21625ccc31706f92e5e1148512902306fc0e18810972b01c403b824a971b0de45c5c2370a252e1e1bc8b628d530ac43544b81800e2b1a3e1c7c316ff001c56a4b7b90be2cdc42781bb16fd2d9e10b822110752a2e1bc84588f87159451f8a8b0f8602144114b65844e2d923e1c7c31516226c4458b6710fe2ddc003856715652d9e3e18a8b11362d9c59b8b7696cf1f0c545889b16ce2dde278885a96cf2a2c42587c311360d8c0a8822500d62d9c0df886896cf16fc33e85b31516159c1138b6503ba1f2c0f18af0966b0d9c1a94b1d963a20fa545cb7915152c561b38b0d813601e2441c60311052bc600e805a9583021440e4a9380e20932545c7c308162a4c5458879046a08ac2f74a938f86) (ReplayFast.packedGroup 6 0x11cc30f88251046102c074461f85622afc2b288930e1a226a2f2c56d0ae60b042b284c7140e21a22e9c5730ade159c55381dc8b8300043d8851789e21e82081c1030ace08cc0f0817f010e145c4228863037220c228bc087020608cc57b856f0ae608cc2b381dd03c205fc10780010a2e0de403c80910ba61e8a28bc56d0ae60b042e085d30122145a2e9c00115de1e7a2e0c0010ae215942b685670f46205c4348091081601e41b6847310ca118439382970e29040e5c8810289cf0ccc0294103810e040c42b826b10c615cc2b2856d058220741588a8b0aca159c37f844b1115040e081836d0aca11642b68573010e0b040bd84e708161f7407088728b5b21a4263c40b01b905ee00085650ace1e843d1879b08a609ac44c4103820620e41358087107615cc2b2856d0ace0b0440982b10dfe102c545884a820f0d6c5704103810e131c5b385730aca15b4160861f151602440a8872104d605ec3f185c10cfe174c2f281d303c62b443db811f020e040c05385ac8fc71f0c432881f1122022c58f47c386b601ac047808d102d1ede0488ad68e4315b42b884730aca214440a885b10b20ac4386c40b08c21c9a30fc56d0ae6021c16085710aca04fc54585650ace187c13587b708161c2230fc56d0ae211cc428881510b6216415884610e41131e00087a104d6159454587aa810f021c03980010ace131c3d388410c3e21545ac81e1105e209c0de88808c3f131c3f187c2898f131c422880d0ff9131e3f1808700e614b42928567101a1f9c0f08017098e203c3ec44c78ace021c03987e703c2005c0ee81e316ca2d6429287e3028a01d428f852d0ada15bc30f88270986128418483370ab6131c14f870c898f131c44e47e7901a1f8c3edc7db09e21f9a407c8270986284a0b3c4f102cd203604381630fc601b403985730ada2024070880b857e0932383c40b0b061c1a404c0010f62160c3d647e39722021a3efc0eb0f8b11dc22747b987fe11da3dbc5670f96208c09186a48f5715b42b88473000215942b384530f5a1eac3cd84610e29021e3e28087100e203c56a85831019021e3e28567010e089c0f0800f00021edc3d38883012e01e456a8811171203a23dbc7c50ace021c11381e1001e07740f18b6516b2054456a88091016025c3ef807910221edc3dc87e30fba03a2413c097001e2ad2408c097060a014a405c0010c3e1ea2404c09b06d201e230fc0010f620d8c30f480181362e823efc567010e089c34d81e08f8b021c1bb82270a251ee62b285670b5a0a7c384469b8026036230fc0010f3e1eac3ce87950442009c041809f96c2016a043c09f010e2d6c56a87c4810f187c4038b87010d187e5c387c4813f027c34d861f0f862a043dc84f10fc51f7620585ad04be212a3ecc0010f3e097c3cb461f813e187a3ebc03100a51a9e206840909cb13b42728a0c8d37027c1bb822d0d36025c03c469b80021e7c3cb825f0f4d187e3ed8854813f027c30f869b0d4e1f0e3da88788d4f2b545ad8a6f0d4d17be19985ee8d4f09ac56a85650ace20940b3870706662b3c2f786a702461f32383c89b0ae215b4239870711251ede414888a8f6b13c444147078aca159c13585830e2a1184412469b80021ea42e7c4f10f6116d643d808d1035027e2da8801013e173a2f7c0311435173e2b284591119027e40a885710be0d8c10d809f00d602345c9409f906a170433f85d3013e21522dac22d00021e8404b851786ee01e210dc517043a086c42045178e0e21521a6c40b10e5027e205809e800f19842e7400196f20004003856715620d3400085ef046208e43ff86030b6a13c428b45ef8ace001c1568000869b0d34000437b84560ab2000c001000e15942b385ef100e047400a837b06aa21e21bdc0010bde201c2b28567000e0474009837b10822cdc42a84f113fe220a1bdc37b0bde06fc43045ef8aca28fc3da85ef166e1edc54187c30f6a17bc59b87b70aca159c003811d01560054009837b1522217434d87dd003e1f5c035835916e6116444547d78b7e19f42d487d88d371ed42f78b370f6e15942b38007023a02ac00a801306f62a443ff885d0d3601ac1ac836106c629fa34dcb370b7e19f42d4869b09e21f5c00f87d980960c440d787bd80ee0c1a34dc5bf0cfa16a43ef801f0096072c188889d096e0c2a2f7c001000e15942f78a07010d17be1bd85ef0f6a1f641bd88091016073c3de869b06c621d23decb0903c6001c54b811f15222a0c03585bf0cfa16cc40881bf160e015c3de81f715f520463f4825f1075202e560880a9013000441347f9856205aa3dcc7b90ff11ffe431886b10a11ed61bb8b8b06f60ddc3da80070aca159c08e80150ffe20ec18784b1039621323ffc37b06ee1ed400385650ace047400a837b10220c3a3dac001170a1ffa2dacac910a112ce571882b10a10dee2b2861f0966220c55284b306f6089c42a44b38c3e001c2b285b50f6a2cdc11484b306a61eda3dac565147e187c2da80070aca20242598459044e202c56085830f692b0654184f10fb5202e54187e6901300043ff8ae50f6d1f262788858896715cc2b885650ace12ca3dbc00116b516d62da87b700ee187c59b87c90002001c405880f162a20223dbc0010b6a01dc30f80070aca159c5608369101516d630f8001000e15942b38375010e2b1459b885d0b6a)))) (q (q (ReplayFast.packedGroup 6 0x2a0c0b38ba3105901ae54180010f462b743cb879b02aa0ac410a815f0f5a0d8403585bf0cfa17640b9844301b908560008565152e047c0b585df0cc21714035835906c211643d6410381f6021c07c800102062c5c3d3887910c209ac07280eb10fa085454b84eb82be0f5c43f42158ae221f440d8841042a00043d381490ae6041e08f81430122014c083833310f5041e045810708c62a842df4103810e2a0c54080870ada15cc07d82c101ba2d9c1a5810301d6059c0aa84ef00da01ec275806a89df021c07d85250ada15cc16080dd0696040c075826b0a3e014c27783450ab6099a277cb6702ce055427784eb02be097c42483d7109513ae54b811f09d513be3e1806b10ca022c40f44eb82aa16fc33e85d904be20ec4098ae70ff1059e54187e10fd2052c04582b100d616fc33e85d902e605ac3fa845f023e1fdc0af8a9681f7059c1148b37010e15cc2b6856f01f60afc5a78b25081b0834049824c81f7059c5988017081a284404381671662004c530815f1506103403680eb028a01d42b38565023603ec3f8888908130f5c44540fb823e08a459b8b9709de093415780fb09ce102454e440d82ce2cdc00087a90f422e8c2e740fb81f62052204c4eb011a1f2210dc567169105ee00087a482cf021c0b3887900021e9c2b985710aca159c0bd8b65044e0784009811b02860394437417b80021e9c135809700a60c4440d80f9162e052410d885509e2220c581887b0b6a0d6c03585bf0cfa1894437835b00021e9c075887d08c60df20b3c0870206025c2b985710aca159c0b38b65044e0784009811b02862ca41264167810e059c0bd426b806615cc2b885650ace2caa0bdca831565059e11680871506040c2b985710aca159c0b38b6503c2004c08d814301ca05e60bd87ea82cf08b40438103012e15cc2b6816702f2202a0bdc25f107d05e60818179012e00c402980eb01ca2c0c1168a830a1e2c4c1a0817b0ada15c423b851f0a5e0f3c12f88470faa212442183b70eaa118c40941df832e282a0bdc56d0ae211dc28f852f079e1fcc3f087cf0fea1fbc23183b70ea905e60818097045a15cc2b781de82cf021c590807516c5040e54187d8810f040c0438b3717462d6a081c10310f2021c59b8178820715b42b981030582021c59b856702ce218c40e88570562187a0b3c087020615b42b982c102f610240b3850704d6103428b817b04d6103404c8b370ae6147c296856f142a014c1a2849f0b5a081c03245ad82fa069228bc573166e15bc10580990a3e14b450a8053068a127c28b84f10ae615bc105856710da20943dd86d48a2f05f40d14507813215b42b982c1166e214442f881505620ccc3eb88150ae615c42b2813f0d5a1efa273c35b06c6224a0b3c087020615b42b982c102f62cdc20484e704d610340b385070aca142e036807108b1141e59b856d0ae60b040b385710aca014c3e2856507fe113a273c56510a2217c40a82b10d4e1ca20b3c7210e0e09ac43488230562059a206c567006600c456687b30d4910265d1808682f72cdc0bd8b8d0b81040e043800108121ea42838103081200043d484e7010d10262048103010e10342738507812e08a459b85730ade092c59285ef041913ae544882489cf025c11485730ae215942b6824d0fbe0afa206c0010f62000459b85168813040c04382291601040e0438b37020621e40bcc85517461ed2081c087166e040c445885704d620a4445881d0ae215942b68567160611cc443846108961c52081c0870206202404b8229166e15cc2b78b2502f217bc0efc20d049505e60bc8b77113505e638387d08207021c1148b371606040c04b824d0ae62c9404b8229166e15c42b7824b041a00c4594813d00c5040e00087a104d61eaa043c103010e201c40185730ada0b043fd82b10812201a081c103010e21e40bc81df10c221044418567174e10340f0817f164510360398077158d077e43c80010f4e21fc205840d09ce077c441852d0a4a130c07441df813215cc2b78567068a2aec029800f0062083c0ef44e790fe220c3f28854881b21fc40d85710aca15b443d84730d3905e6420840d02f1131e01a8052881b0de45c78ac682f321fc205840d02f2215400087a7013221842b985650ade159c38b81d10dde081c0e08abb1101103640d814710c2022c10a887f06c201ac2df867d0c8a102c283856d0ae215942b3887b08e6118438a85870d1a1a4434786850d02181c333826d09d613cc2b5851b024a0e6421944098ace0a7c38241dd881a102450641038206139c0ee88451052222c0b187fc83bb139c039856d0ae6021c16081030ace131c0b187db03ba174c0fb80dd0812103428584e5109e06e441b450b957220ea263c56d0ae6021c16084c70b59059e2b2856702ce1bfa273c08702062d9c0a885650bca2114431888f103a0ac439388291116142c27384588a17218c40e808b0aca1f1c2e9812300ee1154285845b15351e7e2ec816a8e4f218c40e82b10ada15cc160856710ae187e13587048bcb021c2f28ad5098d139e2b3807706d607740f181f7155206e441944c7810e040c2638809012200c4273852d0a4a187c386cab50985131e2b68573058215c409f84c7104a160c41144c78aca0ac438684c70f961ab609186a70d591c362b2889b0f9a102c09186ac8c3f15b42b982c10ae2) (q (ReplayFast.packedGroup 6 0x209e31e829100c5209622b882380da0e42383c2cf0e0d20861b0860a903f072c4c5481d85aa0c3a40dc09303e6019240cc15d04f6045240bc377061920561b4838e9027240c01289169023193c2a3480f88fa1262406c01d00b1202e205834e8cbb00b432e4809846201e22e5c31b076e012c2e580c0900f01c40378512900b01dc03881b1001e014a180c15b01620362127c36f06010926127806f04911846526861090071524400ca050b111ffe238847307fe0e3a347c68f05891ff620085168d1f1a3c23b47fb87320f7c1de4631873218c23fbc5e50d2918c61ef8b0f077a18c434947f588021fce21e84708fe316342c047ef88760f323f5c0ab02291fa61e687e78a66127a3f2c23105551f8e1d183cc8fc302541c8430185a60c2217bc2f700220c023efc4e70a4e12823eec43707460f3a3edc3a307a51f6617783d48faf0a7413146098c12293412c47cd87c61f341de47d585260a023e8c439022210723e7c2ef1491104e22284128f9b173c33c85488f9719c42a447c9890a120c00c47c78746106a3e2c2890b011f0e33982b48f7f032c1e747bb965a15123dbc17f03b51ed659685488f6711f427c47b1846209ec58547af86c6182a3d6c2cf06520c1a343c16b0d0e015a3d5c03d00c51ea601f81a48f4f04a402b4081810200a404f47a5887a050a23ac417140111be23a857708dd1e8e115824a8f43015c343816c8f3b025c3cdc03714311e661258077071d1e5e036824a88a3101c22844bd802a02b4057830f097312e425e85388f2b10fc2c042d785ae0b5429c472780ee0e42390c36906111c5e0ff80648c8f024c323470d81360932383c32b06111c161ae860a8dff126c27146d5803a0c5c356c04b0d4f2d5c02c464783f2191a352c22d048d1a76115824c85470a8c03c468f84560594400468d81520362345c015060d1a260b680590d0f2b6c2ed468586ea0c3a341c23914551a061ba830c8cff2a141be467d859e19d61ba83068cdb0264511466b86d20c1a334c2570be6183c159466788c605b2101c3690719080610182010b01199616782f88cc7005c17d46618c162a7a32ec3b7018119660b284508abf0304003c0070abd195e167830e8cab15842f8465186d20c3a104c03100c50816104857d0409192e167832b05f91926312837c8c8f00ec032451b87b6174428d46458076190e04a80628c7b0254032463b8076080c032463386be0dfa316c11f00c5188e2fe85f08c3f02245cc461d86ba2dd230dc53b1459114e2b38a428003000422946178cea19a230ac6750c75180633a86008b2b1a142ca45d78d0a175a2aec66d0ab9184e33686568b9b19b42e6460b8cfa225a303c67d0c3917ee30a86128bdf18542fd45ed8c2a17b22f2c64b0c91177e32586428ba3192c31e45cf8c9618ca2e2c6630cb9170633186548b7f198c32845618d1e15822dac68f0cb116b6305862c8b3f182c30d459b8cc2177a2adc67f0ab5166633f86168ad71a2c2b545958d0615aa2c9c6890ad5158e343856a8a3719ac28d45618cca146a219c6450865002e2cf800a8abf166c005455d8b32002a2adc5950015145e29d85628a0f14ec51344ef8a7628a2275c099141d128629e84a08503159c14044e78a76156a1e7c53f079d10762b2841c883f159420f44218aca108220dc5650835127e29e849e894f14f425344a38a7a128a252c53d09490f5629f83d487a314fc1e843cd8a7e0f321e9c53f07a512fe29d855c896714ec2b044238a76157a141c567050509fe2b3827e8813159421140e9869203a21a6c0010b250d2e1698a2e858700d450d42bb81322aea135c0010f61090600087ac843700043d4421580021e8a0d3c0010f4105e6000879a82cf00043cb415580021e6209dc0010f5d04e609d857f0271041e10b824081f70b0c2bc82ba81d301ac323806b14ee08ac2b382ad00ea05540d385130436003c0a2816102ca2d645b281e301f6059c301810701d103ee00080fb0f2d041e035822b0ace0ab40b28ab7020d059e29685250e1905560358ab70456159c156807510a613c42898aa2820f0d3440241038c16188a07dc0010f321e6c229879d0f2a029c013812300fe015c08280dd8b66021e33e85d080d701ac438808701f601ac541886f02f2037459b84b281bb021c07d806b02f609ac541856d0ae60af42b885650ade159c06e834b02f22cdc0818a61023601cc036815f035e05f410380650286039c0b381551031040e1358a83002602ac0d780f100de0cdc029406b810e03e4000810300d62c5c3d380e501d621f4275808701f22c5c40d80fb10c221e400087a704d6052459b84b30ae615c40838a9680d7021c541800100d61ea43f880e501d6222410a815f081108564448a830fe200043d4826b0ae615c454b81430122014c1eb8b43111501ae07d8103166e12cc2b685730582021c03580e501d6059c10a807302be12fc0aa882107ae208a0aac15509de022c15884e6897f0d8425f44e78aca159c273811b023e2a72277c86707ae21a2273c013035d085604380fb0ada15cc1608b37096601ac0b3826b0ae22a5c0a1809100a6139c10a882107ae2d0c41144e786b201e411b833309cd08560438a97023e03ec59b84b302ce055410a808b05622a7210ac0870aca159c08e801301f62cdc4ff87fe82cf03ec59b84b3010e) (ReplayFast.packedGroup 6 0x1d7c21385630c2a177c177869587ca1ce22efc445073a0f6a0c0c76310f62bc4586875f087e13ec29e828b0ace160458380cf0ad21114562849f094a154c0cf83cd04a206040bf839701f209fc20882930bbe1a545874b0d89fe1b9a578c75f10f61d8c22284270ad629942f78a03106a1db43b5848109ae2b44251488989ae12ca43dc76311121d7c2b484fb10f522263b188890ebd282621f80cb07f20f52444c445084e10fc145856b14ca2b642f7863f0526109c5788b030a6e2c34504487b887e0a2c222887b0ce219bc2f98641140616241498b03141203e414085370a6a2222581c39716052c3607c8280878314a41e084e6958b10fc299848509062b141e94b0787aa0f4c2a987e690f715242a383dd098a1fa22e2c4c309f30ddc183441380e60594527440f953e0a7443d4283884e299431f85930b8a1114209840f01f2146427c8ad9039e0a0a581cabb07a52bb61fd8aec9603100c2834afb832a095a57bc439149a299a578c3cd07ba1ed2444c3d3079a02ec1ee888909f61ed2444c4a5093e06442628888907320e42a348899112152a576c0cb07a91d76213875c95cf111441a4a41947a29041404a87930a06fc465428385260a0a15bc169056d212e32785448fab162407c87d489eb142427a8a870b0d168e2d185468cd30a74334481189fa204424946538926212c3294a0d8266083241ac5090b091f2e2cb87ca89331264506475b885210b43ad44ad88fe1424256477387ce1dca407c8350ff50ef61cc83bd04b117de23e82570bee17c42df85610762203a572c8390a91299e21c828b14cd2b8e27e8ae289eb11fc28484f4949b29341458111027d2b8e27f86e295af02fc42446b795ae1adc570c42f0ea92b5e21684310d712b5601d806295a708ec1034ad18322095a567c0bf04b12b36169836f06a12b2e03b82aa959313f42ca4ac7873a28323a3c39b0e8d1f162b387c4958b031c00c4ac180ea0aaa3f8c28d0fe1222e44584a6957f02640294abb8176096230bc3990c2d2ae61498260956b14ec2c585808f6713f43d94a9f853a161a3a3c47f0b2e2a7a1f6c3ed0e8d2ace0ad80b1022d0ef641983bc9127135c449474f8a121d3a558c5090f152aa6284877c91132224338480185262002339c4451001077e26781de856f0adc33985468f9b0e643e64aa78022069228ec51d0b012a9651580f494af091410747f18a761fc2138c27114ae095a551c4c309b60c1a3e6c0bf0f992a860ce84a48da71b4c05f877e953f19c42a34a9d80a603b254dc4fd0ef11e8603f87a0913301fc44c4871859221c254bc08502d920961b58824897b0ddc25e4a91810601623d3c0250f4d104e21384128dab020c36a4a8b843a2d5230ec08d0c39211e21d8846948710dc5214a89830e06ca461c35b118511560af84549503057c2f4489b804a226a407c4fd101d2156132885494ff0a742c447fb885a1fea413c095104d1c5e04a871694df15942b3811b002a046403a835702ba01aa05cc15f017111d60af8474949b2934032800f0022076c03b835094cf044420e853714792936037807103b6005c1a8423386f208cc03c4a4986ea1eb20f7c19903dd290e08889fe946f135c27384c3046a0dd43d68a71094528c611481b4945f004c00681a4945b05f40d94a2b8d1a03da514c3790cb1289e01f80d0932f26fc4e884f1132d288e27e8766943310ec1e74a15813611ba507c0970499105e51e81f108a502e605c84168d0702443414a0b80620d145334a05812208220d1c17f034527fe1d1841c91870b241a748bd855a0aac1438a3c861312c41844395830a0e5234fc02f062a1244171445586e2106422a450f832a065c34f450d8a1a01dc28743bb88520e6c1dd4899804a226244ec5ad070117a620c81168b8f074c2f485c68d0f04a403f8686913704a403f80588bab17342ea40dd805a037244cc1290d11225e29983d29127120424f45a18b420e02448c1d113f120064008546905720ac12c40e981d2086a447c1bb12c1125623e84fd0929223624084a090f321e445e488b89c6138424084a4911317cc12e42a985160aa2437c28b10dd221e011804b05c616642d548838a06160232ac65504ad2206421825690ff1664170487d853a162443dc2b30d2f17ec34b48798372230a437c439022204f2306c4390b0105460df81bb12ad053e0a781510c19063e2998537031d054e144828081bb020c0a981270816016406e886e90eb10e40a14873887e0f32438c35b069e0b8430c862086130ddc1844829896e20a2437c0a3024e041220bc417023921b620c8a3e90d702d406c486985ea00fc25247c38f86152a433c567050e1602432c58f146d19463288346892711f42494863887a11ca24cc51907661262318c42d0c61213e240884e881f109c222840e90c30bac179801890bf0a7415a485d87ea1f7242dc977130613c44c648598a82215e2c684be90ab16341fd842290a7265c48181e7134121462008422909f136424f484d88fe2832425c5cf0775212612c85ef0cf61522423c3f10799211624a88438b7e17da420ca4d04ad20ee5188256907319c42f98256906f11f424a483584b220ce2f78634905717bc415483184c615242d2867a905f0b0c162482d803a012c5ab8af0905719ec2a3418d8316063429c45c78426171a414c17d0361))) (q (ReplayFast.packedGroup 6 0x135c2504185830a08bc0d74b39812e2ce25c9c36f05a60c3a5c7c22d152614525c6c23703692e2e143841d08420dc416882a313a50dfe1ad837e971315d44494a198176286216dc533083a108416d8b1496cf0f8c5b38548970f102c4934189831206ca5c2c30f002e06ca5c0c3270cf92dfe051814702091ab618d86ac96f7117c0a68a968b97007c2e54b77876e0b824ffc43713fd2dd61778503109d2dce14582808f7f10fc3df4abb95760f425b8c0bb01d92dbe042816b15d6012a54fca9f0ee2291a5b5c3f916c92d9e338862f1489225e281889709492d9617787e296c70bbc4274aa3887e2a8a27bc4fd09ed21ee2c6887a90c7163c4314ae188622b82249c4fd09251a0e0b286828feb162c3fa47a780fe1e9a594c50316511f8e21b87e2946f159c51b414f828e053a3a4c5410e912d6e18b80230095297601a8a5c96b3010417c4b5787ea28625aac3f508e111960b4842f08c92d4e107820d048607825a7c4450b11295e02e8a56969b02440324b3789060bb424f4b2d851e1e92595c3a3074e0472594c48503361282593c07516470d4c035410d803204344e94b2181960fd4238813901720f3a0f6c1d103d92c7622084709623014c0774a7994f2030257bc0cb10b92bc6176870b874a0f4a384c70b084e1c22576c58312bd2b1e2bc8142952b05941404297852e09ba548c581169a04fa1c6c06d07192a3e021849e94cb01cc54a4a5980522a42527c15d023909c60e8827094830d5424182d1094928de00b80130aca0474547807513932e7403549a987ea0f5245fc533094917d62fa8256910323344cf81bf130d043e21c810e8faf26a44e485831399043e1d5810f0fae219e58a84208faf10e420e810f0031188e12b86230fad1e1e086813c82a31e1c4588151129d07360ca81cc906700f431e478790661e1a42ac9a311aa06fc4c74837930e258c0dd88cc906707140dc88b88fab23444d081bf13151e3607381388f0f25e40a888be8ee31804349476f887a2ad23aec0ad015e14e23a9c40309cd1bce3798979038622fa39dca59153d1ca60d68a468de707040e588b88ddf04bc07b42a385420a8a376c39b0852114a32fc52907990aae037806d0555193e11582aa87032d041c0445388a6299231fc1090c4d17de2a0858b07fa164e26d84e689330b7c39d41818bf2173c522401b8036193c2c9801b030217dc24c875c8bef006c0c088810b2706042c983e715c61ed22dfc4e90f95164e0c0801b0c7d077627e87b4833302ec52a401b88fa066424c801b03b906660ef81988823112c338866f0c82280c3ea84108037006c0efc4fd08fa077a00dc01b084e13f4394401b8332006c3c38499874628da209c4fd0825066600d818103321e4212dc5f71075066600d878d00361bec32f847d09fa10b40cc856b0b2617bc2df849904b5197e00d877e8c9f06043c4463f80361e4230bcb4106f917b6047837e8b8f181c2d945638426171a27ac363069d104e2a2864f106d0e5631b866e850720cc1df41ef85be1ce20eec1ef0de9006e0ee81810f12077400d86f508fa07be3c08199073a195200dc4390a76060400d858d10a9006e088828b146e14dc1408a3d0462293c088828b146e14dc51e8395039e0a041498439075214cc29481dd09fa01d4209801b027e107c02a83490f66197c2f681ef09ea1bca0eec1810c7e158c43386ef15c61124145876f0c2e0a2c14185950d22161427681dc8c2f163437684ff1481158e31f86ef0c7e219c3a986ef09fa158c23e828b0c2e0774141461788fa185c3b846ef887e1bba520cad905262c9a433c63f030214ec2c6843910ab141443346ef90aa14a4551463f94820604377875d15c61cb4224863e8ddf06043778ae3158d18fe2ca869114fd07762138a650c7e07745a94ac7884e1ca623e8ac68ddf290439484490dde0664573ca7f14b3296412b4aa381960fec1e744f788fa13da00dc01b1545293628486f8948304441458a370a6e28f452084130fc9290621c8111149a107a51bc43902220a2c57687d0910310b43bc4753885a1d4a3b7c42d084e1dba41ac1990eb7220441b438d80ea0e323a4c481146d169e1b8835288a718fc208418183020a2c5888af10b4e2c74088874909de114a3a4c52b0e9113be201826509dd1d2613288568b4f2c443b1818109ae1d2457b84410bbe1d5c3b58835085a169a3a4c1810eb6135c2ef85950d221d7c573876a828300f40a044538e922904229800f002e0be42514b1f90c2127a578c28b163a10e40888af708261f9429b8af108412c760c0875b0bbe15ac2f78b1795f61b923f2ca3d0fca0a02588cb110ed9293e1558a4e962b0dc41a84b118302177c3b18757085a2c4257bc11108722bdc20f4b138aea129a583c48109451d6e3ad8b0696230fac3da4b0d801e005c17c4b078eaa1d4e21387528eef13fc37547498a6a1214520473d847e0aca1f2caf301d90f861f083df07ce0f921f6c25304fd0f8639e83ed07c11cf63bb83e90e790f861f0874887cb0f943a14af186e2115a4e9c2530501250e4a189d508c6251a4a1c45f08ba250a4a2c94513a611844eb425384a2094c00c4a43828602440774181887e0a2c0c083a314860444576c42106e2104c22b4ac585a20d4243dc3fb04ca288230ac43f15d906060c085df89fe1b920c0c1810ec6) (q (ReplayFast.packedGroup 6 0x10bc3b1437386e60d4253fc15d04f222b23ffc06f00ee1ffa53ecc0b00a521d643a813894a304e40a18439149d21d643a8a7c9333084c2e1439381360e4a492c57b11eb15d423b48f382be0dc453080151739200e295853509851fde1fc8b988f230b3c1e6475b924a23d409088f289b31364446473784ce03c2153c369054d1c5650282048c972ca458f46398662294231bc0430936192a2e8c07f00b514c60cb875a84431fdc53f421d844208744bb45238d9e1de456b879089e714ac29185310a6e2fe2276c0b314250e5608a842083b70f741fa83f906960c1c1ba87c703b6094429a852b0616061c2e284c509da0e542a2866f0c6e303438a829f1826200a1cac5350a560c2c2e284c506960c1c1ba87c707ba0e543af43db853e16221cac39d088615141ca83da89db0fec3b641db98560fe4183837500ee13e41fa83dd09e61cd41ce8535088613b41ed81e103b618e41298597154211f439b44f398560fec3b683dd073a112c1ed85d10cf2134c2a244ed873a110c1ed86390c82165c4fb84ed09e62662615c3f906960c1c1ba8c298f8e1d7a60ec0c5019a00624e9c14713a52e6621b8b9883db13fc0f645ed86be17b2087c013021d295e1478a56837f06fc40f45218a4230721b6c09b06d922be2c78b548fe7163c3f9446988d222ba352c09b0d492ebe03e8bae96ff04845bf47c7886e1f1a53ec15b14f91f4e1bb8565147e1f4c0354c27812a1eaa612c43b13510436145810c96a70a345a9475b89fa1d6a329c4fd0ca5043e006810e964310f4590483589fe20d2385c2cf0e15308e2248744984306840d2817f17a1307e193820293a701fc4e9463f86c21184461863f0c3d2cce0f38b32983b149c29a852d108508d611a81b48fb30fe43ec46018c020982608c44918211fde3fb84649837195c1a34c1989b62162608c1690d2d1a36435868d079d1a3e2c7843d051e1a3c6084c1785d20f3260ac3f50f7d2ea621e847697331f8c5d487c6910714f44414b5588762d52580c4db16011e4e284879286db0db41c94a29830a06d411a827e91fb065c41d437980520b845cc8058855310fc0a1813905162caa08dc23902ca046c154816504720de4156c45902220ab220dc14902d90aa609f8bbd0551046e21c843d1451045608a811b02be106a47dc2d7060d172e05185ca90170d84405482380ea208a47bc0ab022d190e01c864290870b5c18541e9832e07a412e4497852204f20f4c843092d07960f488fd11ee079447d4c1388921e02608c58f051e0afa5e5cbcb0c05303e28184a4981b0e7422583da88230e742084993853e1c623cac28b0ace14fc3ca4955851e0b020f4c955132607a44ae495583d6079c4aa4ac78aee2b1a382c08d0e09302e03781ae98130614592820c92170264485424b844e092a402c339096e20141864309859e0c22603c14d10412bfe04d8afe980b01c418341b180ee06c2601c40708b113060f0815303b512ee25d84c10a71285e0a68a1698030cc43354aff845a2bfa5ffc08500952ff618a873897f716b430e4bf9831a07825fbc43b07a5092e0f8824a9427058406c490b8666242c5094bf58296085c3054bf385ae28425f8c28b0f492fbe22888c297db005c18342d986e20b625f5c32d17c52fa61a2838e8c131824137430986560c2239ec73d0c222bea380c29d053e1c02381c29d0e051f5614487d4905b01f44164bdb8072034250fc04101a12536044832117b522c64588967131606ec46848b1929a070c0de88b0929b253c0e488b8916f100427347d5850a057413f46f38de61f52457c095143d22b605b811490f321e445b894d115a21e445b894d115d2f9e248873e916f21e40e381c9037a22da456c1c111592f9604b8be3806e014a528c327093d0d5e05f835693f3152452889f88fcf0bbc3f38846959710ec1f887d88d2f1a5c53f494d8386072c0e4894c93a7048c0b64255802e005412a484b9596115a249c84b09250fb6144811303ae0fb2089c0190226274a550c50305ea2a825f0c20d17bf024c0314bdd84fa14e205ec0bd04b12f6e33f804a97b3200416046f1832e06543784b5b95b6226a569c08916b5178e0b28470839b178c0e64415852a27e415981cf15a50d5e2188a5485b30b6420a8356952b075c1424663801e198a4bec503094122d60af8a9490f325f443c88b492fb25f40df81bb12b925f64a981c512f92f5e230817097ab15ec2be813e97a7005c007828b07d92f462bd857f04152d360188b4c979f00ec31e4bcd80820f32136c29f04d92f2e1bc87d28e070a7c3814bc986d20c3242fc85f12ce26840dc898a90bf217c0e381bd12f1217e4ab81c1129d1a5e34b885e978f10c42ca490b8022014a484c01501b123c648588f102462422492c129024e24925e2c4d10f210086010804a978711dc04d847117830dac1c74bbf83061ea25dec28f027d2eee0c681d8977305245b74bb7880e045a5dac0f502c628aa54cc21715312ece110860a967f0c9c59f4bb182c61a325d7c01d00952e865d08baa975b01b403a838e9757163c21d83f508e203bc1e7816310d52ea61b38ac4974f163c5d2c43b17492e8e0068ba2974b0fd423b4ba3802a0bea5d0c58f08760fd45cdca6908ed2e662cf85bc972f00d40d2819f0a06127a4a2c58b08ed199e04686669287250c4a2422f8902) (ReplayFast.packedGroup 6 0x1fde18587e785aa0f32356c07d0d59128e1fa84a28f9f023c60647cd80fa2cca35dc08d0d751e0e2c78ba88233057408c474d887a1d323b9c4dd0f9d043e00a810e89e709dc279425b89fa096a398c58b116d1ab601486ac8e0b022c5fa4701829a1c1235fc16510951aee0a68bd6872b0f9c35f4371872a0d4403a87eb06e10ec623e881107621582267c779178e1b3a206c0cb087e125a0c3c4cf0d76134c60a81871412103426284fb13fa311444646bb881a134c0c38a09085a16543388549081a134c0c38a0913f91ade2ba8579040d132e214875e8947032c2c78ba914d22eaa206c4cf030e134c5048543081a061c21e84d307fe099c25180bb109209642f885ef0be617f433d860f07c61adc39244a38e6e03dc180804f00a2125c61e440d830e134c2c7840d0176032c2518848881b0a3c1ff843d08e22cb409e830102be03bc5a18883169907761ff84ca830f061c20681dd09a60fc46238b65099d192e3c186ba830f150c0c381dd09a610341f8843b099613143258731144616542ff860f0ce21ade14e8b188c9710ec1f888f50fcd10363e68c49081a128e1f18756881b134c251840c8997163c23b41dd982a134c58f81dd09962dd42ef84d305de13145838639832220ea096c0f90259132e4fe87cd163e077426984a395ca15240c8867109b213ec2ca41dd8d6e07742654187899e134c0c384a30c96311a251cc49030f133c31c81870bbe128a325c2ef07461fdc42388248947134c17784c50ad61ed42f783dd0946095a31cc1870bbe15ac2f787b50c720f8c3624639959e2bec37544cb89d6192a0c3c4d3099e18e426285030fce061c2c7828d0ee61c042654773884a311c2b288828997134c3da856b099617bc56884d88e03134c2b48c150eae213c16e8b66899f133c3b3440d94461c04267840c8e0331243da463989a61c042818ad509a61c0431c87cc8e03313435bc4cf09d5192e3c486cf085e305a275c3e70f11132e26583e30ef910361f18778830f3054269864b16ea192c2a1826703c6134c18884eb030e0a943808b3f066630ac321840c830f0fe42628333030d13ae32584d307f2150c13384c5104a13ac15287011356133c5cc44eb89d6061a325c4d30d6e150c13384c507fe1dcc24085030c96127c53480f7015203d23b9c4d30d6e0ccc26983ff0a86099c0f18311189e190c3b982a50e0210323b9c4c5030f03d4515830102c201cc5c881870ee5313e2a1826701ed1ade26986b713fa305c31cc4810a0618e2626ca2318972c7c3da4c4998861d5a60bca230f69200e1fc83cf07f2305c60e4187830a06bc0c387d48ee7200c0a9471f87c61dca355c71f08621aaa380c4cf0e011e1e14887868417082c10343e18a860f823a5c5430e95134e26987388f0710ac3c14c478d7a10ac3af49258afa249441987a4988b06445724c4388621af24fcc5f10bfa291a0e8c1d113f1310614888828f9b132c3be87cd0da130ee01d803f0285308e24082cf0b893056265876a894706442514a4b887a163c52548ff8a062192216c757085a1d8a251c4a3094e14cc47f4bcd8a06192a393c06f0e4d2d5e60e8b56964301c460d4a0985de282256ac2ef07f22c82388c3e70e211afe1f186be84172b541054b21898a2cdc24f8533090a2aaa581c4350b012afe006806486e327fc1b8839494cf03c407a8033157d0e561d18437072a02ac210453f8a7e14e42b883ce89f30bc41a3803307a9122616784f8890f12242434791874a1e42243c533090e30741e74a51840e2e74105405f801a017c5284a19979a0f3a4f4c36911f527760b280788553032c154493381ca0d1a3e6c4310f991d2e3a8874a91ff15ec1e6474b8a8e19c42f9874b10d3065c12b4831963a2b6239fc3e30e7d18162258c2284df0a7c50186050b12110413780f913fd1a5e22286968d1f163c4aa464d8d1e1fca1cbc397143116d632685b509ed1e8e4fd83ce88671acc2178734881b231441688fe856b1e8c15f429796061f2a12ac40d040d053e12a88fa817310fc5908c1501960fd4619847708e200f405c8c3a824b0a5c14a8831029e0ad40538125020a021c2194655832e11ec32a474d880225123a1c9e913ba102c49943d385ea21a41e944998e8612643a647d194ce1f440eb83a8823309ec08c4991817620aa0ddc97311d606ec4c84175817e203a0b7c8ab119e1184465406782ea019c0b747db886e1f6a61fc0a7080e041261ec065027130ee09e882702710aa61fc82a90f7d213627f884c987315042114c37819603ba0a0c041028128061d18a00977714e413e8bba89e708c427947e989ba0bbc1fb84e70aea15dc3f44b1389ba2c4c26e8c3589ce149c2514c33887e0f523e7c5270a520fdc3e746e987ce0f8c3744c318066014a5e2c903025225023a8c751099e134c3a54751978a1d42602c32d14d929f6167832d18090eae0be8035075629f2617c28904fd2d061ad837d1682016a615c3f108760f521d5ca2d075630aa555cc1d07a10eae1d58a2c85cb0edc01682e4942f023450b43ab806a2aaa1d4c3ab075130b621e849687530ea400c4c2b865a05f45cbc035034a12045cb4aab82fa2aaa609c2b10e631cb42678730981b0d7c1c14c0b806a06925e5cbcb00d5289e5138a1f09492e7601d81a4973311243c44b2980e201b422b4b1f8d7a))))) (q (q (q (ReplayFast.packedGroup 6 0x14b40358c0f12fa0a4c3cd826102f62bbc55b82148227023c0d48439000e150c08981870a8e19c45a3882b0176125c07c8b050e1d044e21c850314ae0a44088811311162c340a083a9171506a60c384990dc9044e21c810f02220b6c60782f305d621843e883ed04a6075c0b282a1117902f614f8b4e811f02f43ab81870a8e19c42f9808e81ab02fc1418ace817b02f417780d507ba1f8c0c385470ce217cc08985470ce217cc57d85df03522cba089cc0f0a662aea06ac0bd05de044c60785330906121406a4113830e02f417785450ce217cc2ef8afb07f21f8c0d487ba81ab0fe455540bd822602f406a41138462001c05e83711896061c2a586710ad219bc5018b470a060a342a1888b05ea0e840e782ed04da1c3c12981d7161e104414981130ebd0dc605e8762846302f40c385df01d2126437083ef08662cba074c54b0ce217cc58b40bd830e03a417783f1108e1f8c6238533181e02f2074c43b000e163c29e8371051a140c441839f0a5e14b452083d3181e128403583a1013e29dc0c282310f5603a42e94371800e0dc414a8ba686e30fd40038ba7115e0dac1c783710fc6142a1b8c187000e163c5d388af06d60e3c04c8bab175a1104176845906e20a1c5ec44b58afe083a24cc195107112560eb83a0873f163c1cf435180ea0d42249c7270e1911f62da849487130e2423b446781b203ba232c37518350b7e16f8498888f190c23b43bb87761d5a215c5010dad09fe13f815d1479105628086f488270a7c14e86fc87d3036407643e580ee2b021dfc5650c190ed62c386010d250ec603a8aa487432f8410342df87421dec16f876887430b7c3ac439f8aca2c0a1cbc5651645097e48f89a704be26120b3c14702920554541816686ab102c471431f872e0d541928319063e23621cbc355072e0c6c18988e8872f237c19089e285fb005417e4395879a15ec252435586aa0e5418a831711d90e56472831d13dd0e4e2c68c3886f70044185435593ce277c19188da85a32cc455e82c0856f12d447d429b86d20e4a14bc2d7003105ce0428172852b026c3cc41d383a60a541918315118d0a564688317136d099e26b885884c701dc56f41d3938a232c18e89b083a30b1415f837b04561e5a067c2f5019e1f6a0d4c69908561b7a005c3a300160b44210412d88561ae2095c519077d049657988b8817b177c5974007817a061c2a386710be6001c3ab808f959e1af2003c187000e023c05e81250a8e19c42f9825901762b2c1f48738824b151c33885f304b202ec41c8191024a0e5456783e70ea904961ee80d505de1f641e8857b117d03561f483e70e6902f639181870a8e19c42f982590176023c0038543017a02940d4812b0bbe2cbc1da83e90e8102f61ee81870a8e19c45a380d50bbe006c59783e3017a1ba44488710817b151c33885f304b202ec33785fd0fba02f438440d5830e0f744fe85470ce22d1c41c81910a0619ec2fd8291082a17cc12c80bb0cde17f43df8c3305ea063c387408f81aa023c09240d581aa023c39181870a8e19c42f98259017604b42ef87b50eae132c372886f03a21c3a096c5430a8e19c42f98259017604ae0d483a081ab023c06a81258eae2b5c35e40d5811e061c06a85df085a2cba06ac08f000e1c8c1488503030e151c33d85fb0ce22d1c41c8191082a10b4095409f95e61e74107408f800e061c2a386710be6150c12c80bb011e0fd421d80a510ba0e5c5788355013e311c3da409f89d2099c4de408f8e46049458f81871072151c33885f304b200ac33785fd0cf617ec33c85e50bae1ed427f86bd0ec6035423282b714b605a4220844708860a64233875f011e27fc04f812c83270e742b04125800e1c8c0c381250326006c3874193830e151c33885f304b202ec092812b0a86140c0c987090b221e520c9c43f15e2002c088870e8257061c2a386710be6096405d86410f6a1d8c387886f0ebe0e742df89f6824b151c33885f30cde17f405ec2950b45001e0c38263017a151c33885f30a86001c12c871f017604940d483e30a8e19c454d84ce824b0fa439f40bd84c61c8c14d83e508b6061c2a185230a8e19c42f98259107200ac33d85fb0cb62d1c27e847d052e20d40c983b10f6a1f2c05e842b02560e7c09287c30aba0a642f3862103a613dc27a87b287cb047c0c382970ecd0e861488c2d0f4a0c041f2429b84c6061c3b385470ce20a5c5708ac8852f104c249802f0a8e19c423e85f304b2064c3e583b1073e0e842af426384c60a5c14d84eb030e151c33885f304b202ec42e864b14462cba275c187000e098a14dc543019606a439b4297830e13aa131c187052e1d9a06ac29b01aa098a14bc5470ce217cc27e829709250e5e12c83970f9513ae00384ea87cb099c1f240a5814a1d2e2bc828b01711cde1f4874a835310f41ff8737060204f409c857908e211dc0b18827001a0362052c43d01960fd43ec813d18660c0417a8a431621002e1d1886713fd001e2a386710be6096441c802b09fa11f44088193000e2f1c2cb80bd0596002c2cf83e905c1001e01585470ce211f440881930b2e029416580070cb9063e4fd8537031e075c0d48ab9185d168e12b85a3037209822a4c20d1692083a247c0cf018e1f221d8c4fd0a9219bc1d887b4852f2cbc2128296831f27ec0eb818e852f2b9416e848f052d) (ReplayFast.packedGroup 6 0xfb42d885ad0f9e0fbc4c6898305a60d2c34284b1068d0c2649c82e31172007404e89870162020402d898508c62ffc2d585b115b616b4040805b130a01ec036889b00b20df4487835b0701026e04d890e85c702744c380b10102016c4c2807b00da024447c893908c629f44c082e3023e04a4091890f124e026c47b82839306101c1ad828311850b8e04888f900b6261453e8981013a261c49c8463010201ec52c85bd05b316b41c242b791ee249a109c33f01021ce204ec0b100e220f441f8213013a23e404881bf81261bca04ec0710102016c4c2807b013a25e404b88b9037e18cc4c6851500b62614058808100f620f441f84b905b2260c1ad837d08b62ca20dfc1bf0c51027602d8055010208ec39c83370139084e19a82b70d0102c602d8985131202c42308938837f02045748bae8233084c50b40b19312152c058898305a6046447c8093037d04664c4854b0162260c16981191172025c0dfc97904320dcc4c6411980b626141ae808100f619fc0408bae8163016c4c2835d01021584314862715d218640848adb023225e40498097016223e208cc05b130a085c10c821312fe26344bb82e311f204644c08309037e29f445c411991862964203840b023e046449342e3812222e440f898d01021314184898100460b2417181c508f91586040805b130a01ec1be455f8e0218922aec7ad130d152e49c805b130a26241ae87010102016c4c2807b0c91020602d898500e20c44040898706262cf44c043818136260a040c05b130a01c4040898b062a0e02040c31107e201c44c6808107031eb44c040818a96262402d898506be01ec18b88b9012223e449c808108c20e022a5c05b130a0d7c03d8a4913020c5c45c80970122038c49c897911f2246c040821902922d82288c0e31235020644d80e7121d016e02d898d013222e4038806f01022cfc4c0831d131612c4288432586360c944c083091315072e5c089808137047c0918927015617a2040c09901361ce419886f280b7016c4c38081131211ac59440819272053404a88f9013222e41b2809b12f2086459f89810396262c0a88c010102078c53540b1975e22e202dcb3f1302026c4bc8219013222e404a88f9003a24e403d831b17fe16a402d898906ca0534305405b80f6026c04c809511f224e459f89811172007418d8bff02a216ac56d897900de016c49381230f9a015c4bb81e30f6d016e2d58adb0b52026c4bc8219013222e404a88f9003a24e403d854b0e0a182c4bf8149123602c402d805903ce047c40c89768a970d8c43689828a8f0c0448d41ed83da21042f545458a1a27422a1c1a104922572291c54109cd059e0b381788a4317bc434412b8b9e04aa28ec49b05ed14660ca86e689ff271440989bf017a240a27ec2c91016171c02c411b8d06046a27bc5db155a029c082844f880e113a27ac1231205067e61d819e89d72db4160426b8fa600441cb826b0ace005c5bc806b04362b0c27881a6872f159c029807114ea0e5a274c165101113862c5885089b3150444444cf84ca100432643a98a820ea2130c2610ee21622266c1950cd1132e24084d70a8217143de8a70839b2bec11f81cc895b0aac34e43a187421cb224cc19d0336006224bc855092e072c0e1897a892f23040e088ba891f02341c14485832e065436c44838afe15ec23cc20d041e089c5074439865a213a163c5790aea09245a282c7041910ce26b897c885f2324467840b1145109e390831e882322d422c414f829e0c1a1fac0cb13510fc62588816868701d40368343071d0fbe1ad861e87db008c0258ad3010a24ea1f5c3e712de268c0e288d487cf0f9c46081c912b10f9e0e381cb11650f8603b8a9287a706b435043bf830a28c410242fd801a0bf21ddc4cd09a21e3a0e9ca6d03a50ea626b84be874308fc37b42ed879a0bb460e439f8a662a844fd418d830606321cdca6b06150dc62908a6d093d0cee2ba857d058906360c683a085eb20741e842f383ae2f4a177c43d0f710bae03f868884df061c13742db951a0afa15cc3070cd60dd443142a18a4a147214fc017154d0a0e3038648825b04b43c0842f0d9109be0038191107109b617883d484731b742188698846302641c7412d884e04b20e7c7730fd106a62b685710aca113c23b8b3500d60e1c57a418f96122eea02fc29100bd05060a180ab149d04ee0d6878a800f077c0038766822722d422b410f81ca0f52074c23510f1033e11c82c0818f0a3c1df40bd81062d02052c4a506821282047c06b057205ea005c75d144d001e052800707ce1d8a003c00b014a023c0038113030e150c2a2866f0bfa03a42818a571482050406780c7030e15143378a030ec61d7c05e870e819f10fc607848f112d031e29e82ef05da0bd4129818f018e12bc27040c7887e25f43e480c70f0d002e089818700160f744c887dc8017044c04780cf021e1f2421f818701d2303c00581110a8a19bc137870e814b023c0528113839e06a4281808f000e14f40898c0f0a5a292c4fe41138226073c1ee81a90a06023c0038a57030e14f409d83e109b21d5c1f587810e8e1e2a09dc43d0b1e292c3f9878317360dac1c7833b0275073e0d48113030e15143388231030e1514338862f039d08c616e8c0f08f212042cb81870a8a19dc2e0823107361d5a118c4ad0f09073e1dd875e8283)) (q (ReplayFast.packedGroup 6 0x1a44c3845d01020c4406d88b90c3a053404686290c56157c574859b175e00840b988f9047a253c0308978820f01a44c38985020e262422e835d07ae246c06d88b9022f2b4c2d885ad0c3d041e49c81071762246a083c98500d2261c231808d01020c440838119124e02ac0af8a810506045a08cc10702322614034898708c6274c47c8003170504664c2808100d2261c231808d06220b642f04107829226140348987023e199c2ed8adb14b223e409784f7124d01a64c2808106220f7407380df127222e448d8329066a26044c58ad30b52181c0838989014e249c03486f2820f2b4c2d885ad08c20d7430f40a786ea11540af8bef130501a656985ab0b3216a40118149011a20f441f80a700d21c04305835f06b626344c184bd05a6041c2ad8177003200fc34f894e820f0b2c166851a80d32b4c2d885ad0046000c1088069020e25fc247846113120dd44ee410780060a6410e8bb9023e048c47c81f314c502de5c188f8810302dc04089810716261404ec09d0e7104164fc8258816f000c05b8c31176902de4c48987127202044c080030696260c05b88b906361814203863f0406261205bc0db07ae246a02dc0af015a0b3c41e883f00b5020604080418082199204dcbe301e9020604d8081016e03d2062c3d70cea262205bc0b7000630c2040c09b130e02044c280c50642033606d88b8818b026c4c38081130a02dc066898908ba032c1a580c4819b19f43f18a38818b260c4c487c70e8a2acc5c340b78136261c0408985018a04144c087e3067222e456985b10b5a02dc1f78a3f1305031604d80c5144212cc08285770cbd031606580c5019a02ec0838b6b0f9204b45e685df14a9041e04d89870102261449c84630eca077c3b041058196026c040898500061eac19688f9117200744c38bb513120d7422e894c816f118c49c409b87f2026a04ec31701ce22e204dc3c9130202044c283af01ce0d2c45c8983062e008c56982c910fe16aa040c003040602044c0808713060b241d780030622032c5c188f900520b842cf85b1175e0ccc45c408780060d9c1c840818006307a02ec3230e71016e257830a8007017447c8091012625e400189891272016c4c28081023225dc04381f702a1021e02e88f9012625e400189891272053402d898508c20d7404e807b00de062c0ec827712fe0ac454c405d8006262449c814d00b62614230835d010201ec1be862b0b3605b4043890f12720174036811f02460ada043c05b130a000c4c4893908c20d74040807b004a04a430b805880bb01740438927013623e4058c1231271026e001809d010e27fc493805d023e24e4090890f015a2f6a043c09d00ba047c53f808712fd017649c805d11f2016c4c2800313120d7404e808100f61184043897f09da246c04d89810006262403883d70ab9026e30b8a58810f000c4c48583100e263202ec05b130a000c4c4835d013a024c4bc893900ba13b44bf82b10d761c142ec405d80b626140018989127211840498979012222e4040807b00e2246c20d85dd0bc22ba42d683ed01621f3c4c0870709622632001c09d0102016c4c2807b12720e040018981020e22e41f680230b5216ac2d7808715b6166c05b892700ba29645b7816d11f2116c0498a3b12f2101c158810512fe029c1b9405d8a16026c47c8939016e249c090890f013a02b40018981020e020402d88b907da16a4303805d130a101c461898305a62f6c0ed87e2816f000c4c0808100b6041c45c83ed0b52181c02e809d130a01b405b811715020b8a04dc0031302020402d810711720fb42d4860700ba24e404e898500da048c04d8927130602dc08b84071185041e02e800312720274036809111f2041c0918129124e243c05b81170066034407387e2820f000c4c0805b130a024447c805d013a24e41c08a590b66021c08384ed14fe142c48d8c3f124d041e04b805d01020144134405d8006260404e89390702020402d898500f6047c02e8097012225e447c8a590b7216f42cd85ad0bda263408d897f01f60ac40b8871d08c60cdc4c3405d80ba249c08f80031302027449c83810102016c4c2807b11720fb401186d50b5216bc5b788f9010e166c049816d12f2116c1588a3b12fe101c2768105014e246a02ec11f0006260404e8939070214d429585370102016c4c2807b00de20f408388b907da1b5457488f9012601744bc818f10da25dc4c1835b1331041e08f8003130224e4040805b130a01ec04b809112f223e452c81bf0b7616f42ce85ad0bda263408d897f0562041a001c3091172000c109898684d325e449c897f01f61aa2001c3091172024447c809712f2027449c83810102016c4c2807b00da118c19f811f0246026c4938983037e22b41ad80bd04d209f4001856312ed0cfe18488b9070a0b3c19f438580b6261449c809d0702199c2ed8adb061222e404888f900f601621c0c14b029225fc1b9c4ed12350cfe04888f9013a14ac29b883d107e009c012894f121e02b452e4309808a0c2452480f4813704a404d4309813a01b405980d885c7101c17141bf813a14d4295853700de20f40f181e7037d0b8e4618982837f063c4bb40b1917202045d781bf11f1027604e898105c60c2447c809300e20b3c183832b0de5027604e898705c622e418488f91272016c4c28463012625e4058808105ba) (q (ReplayFast.packedGroup 6 0x262c06083af005e0c2c20284d705ed0156004893901c6246c0a489850042243c524898908c22262004c9850042243c01289810daa296445c85b70b9a00241888313062a261c4c5806907e20d2c060898d13060ee41d984e4801326144c08a590b66181c36a88b90042243c02a8061130e00241d78337005e0d2c4c188c30e6a1acc2218139014e2622034c021121e0284288400994b216dc2e68083004a0de400480c080c329642db85cd01060edc32e800906f1012e04587f8805f000c0178beb130a00bc025834b130622e4044845b144a189c56d806900c223e2034c021121e226c49c4061859e00f417c404b930a22e40448021121e007c22d800306220cac194804b0b5e16c42cd85ad00c20e0c1ac835f00f2263411686f280c3116c237805b8042243c0b1815f123624e44938121083500be017898108b6261449c805b1172010408b898280b70cdc1a58511130a260c1ad808d08b600844878149113223e4502811f083622742f0404195a62a141f7402f804200bc0798041130226144c383130042243c1db8732808326044c38021121e0edc19c898b0a2e061c3bf402f930226144c383130042243c1db802d08de0dd40b1802f087a11dc2bc813d08b2101c20c8871130500be49c8981130a261c1898021121e0edc07b802f0d6a0ce44c58517030e1b1a017c021121e000c094820911f1008603480210082026c017891b0152016c4c2806101b622e404e80b080c31f8c2378163140d016e04d8041004201a441e883f06d2016c043843b079a14a429b83a517e623ec600831100c1021e017891b0152026c4c08041130e036c45c831b016d016e001802100d22e0c47c85af0b3600bc48d845b1272274c022c301124d00be010806908b6000c41e883f008a005405680af0156249c02d802f010e261405e80610b5e166c5c1893913a623e205ec369066228d2043c02f1172011404d8981107a20fc043835f097a2632017c04500b601a4020809b002a004c4c08987107a20fc49c80bd130a11bc04680c50672262c25e8685131a12a45cb8633129e18a401784910c32184c17383e309a90316034804108de0dd434540bd808a0054508405b815e02b400a809b130201044c3883d107e0c44189831900b50116069809b00820084034883d107e24e402288b90066034421d83cd0fc614a429b83a509c22fcc5d2846f174e15d41ba8685140e23ec5b1807302ca0ce4507897f1316304c4bc40458082011407a40b780422ebc058cbdb11f1008e0118bfe813701044c382cf013622e419680db018a246a04dc09b167e261204dc11b11f2026c04ec041130e0c845d785b10b5a16bc2cd807d004201a422d837d06ba0d6c4c48983150204b4493409b8042000c05b80ab124e0b3c04d832d06560c9c45c898b130a02c4083409b8152246c02080c5130d016e4c2898b06d228d2020c09b00b601044c0405b80b6000c03480e71172046c47c801d00fa116c04e898508d60da449c8989029a02f44c183610592048c493814702e6056c310810315d204d42e4415b855e260c010834f080e23dc0ae897f056229944bc414780fa053400185dd0bb22ba4410813596fa08444c5834300f1048e09184fc817b026c1a5409d8136027202dc11b11f2039c45c81e300b60c44416405b80b60d2c4c1405b825e26140f180690042039c45c811b11f2007422d835b017a021c18883231302262c1e4805b143d04be0018369065e0e3a08dc00300422e0a08bc3ff0695026e1ff8068810f01a422d8116804301a422d811f010e23e40978939124e051c010898101362614046816d0bba2ba456988b90236039c4c3411b80d2021c47c80211302026c4c28939025e249c0a3845b023e02340b685e10b5a0c4c1be835b02332b344c1409b8042260404388f9127204bc493814700d2047c22d8003013622e4011808502da1774574804b0622205204dc00306d20ccc1c74021967e000c0108beb1171008604388f9127204bc493814700d2116c08f8985011a05b42ee8ae9026a10f4001883f008a026c010894f0c762ad432386f306561bfa04dc2cf130a0c44190815a810f047c0438981013622e449c8119130a046c1888321059e056e4c383c916b104660438b3f130101061e48040820f007419180808137026c03480871302039c23780cd865a19f204dc0871302000c073833d01b6026a043c08700fe24e2043c069010e261c066891b01ce047c22d800311721b544c28939083617745748b7d13160da458d40cd820e021e043891b02320334493806908b60c6c5d785af0b3604b64e989388233151c043c0690052047c22d80590b72166c20d893881032ebc03e86a680d301a404381190102041e06f8986810301a41b480810fc223e2040c12d1316046406d8107010222e44c08983059201a418886ad00fa20b444381e3091a12444a7803f034624e44bb812303ce13c44938979131a056c57f412d80d20cc40404119825a04644c3412d80d20cbc040411980d202041ee833301e9018645c8baf0de622c403088f8820f02041938069820e2604040832d00d2046407a411b811a2ebc2d58adb1019046605481191466262208cc069130e26140408119023e046c48d80db117224e41888b7b17f6178208dc06907ae261a08cc93900d2041c4c0808102320cb407a4119930a) (ReplayFast.packedGroup 6 0x165798903006601b4038807b0132025c4e289a1009a012c07380db0106250449089cb08c6240c06e811f008a23dc1a58407137e0d6c0028627144900160848adb069e00142e840dd82921e840148b3d136d012e019804d1282025c4d0809915e6240c48b80dd178a1e9c2dc859b009626b40ac892101e205240a382af0555056648189170f4e16e42cd89c501c6272c2318667029a273c33e834b136e0c4c27f40dd9342240c041c1e303d6214c5af8966806705644e780530066245c5f189b70022003c5798903178a0c1c1a58a11010626fc4e280dd1259056602980110ce9020e1ac8077136e240c1b7837706ea0da44e789c5010629642d9899703c209ec4d681591766061400141578256302a09ac28d0b1a215c42c8527026a0b14122815709de131c4be83bb0e71055e2c6828d057e0a4c1628243048a2164518813510ae14ac3fe887b1162055c12580bb01da0c040b088bc82af000c0e1850d11a62aa43188ab0826b215c29580c110b2163414681350602038c16282bf1462058416d8417116104d627780c103c60abc4908941029204d40a3caf301ce240c4098687122d04d6146858d058a216427787fd0a8a1d3c14d81d280d30a34034412f8a82135c398412d88020302095cb69041d04a600c825315290496179801a806f0f5401b87a281830994060412382fa2e7207dc0fb0e71045e08b867482430cac33a411b836a01dc5c24119884e1ce208bc3750d0a136c30d4107832e06543714103836e2a2411a8c2e81f729b418f40f3841e00d461040d5818a0082069c30b061a005c0d840cd884a0f34216406180c21b2a060c0c107261daa062c23514620af2060c393035a000c11a8a3101f502f644788ca816f2b9c14e887d03720982058c2910af62832057c5410b2502b623d8869032e132442240a9817e029e0cb825d03d204ac2fc404b8296012a051ca2d077d02862408432813f147c537856f0ae615c42b68a37033e07e4548815d0aca2c9a04ec341013d026e072882e811b10c406a40898b16100458e4087887a128c1fa40858ffa10044a28471176a0d143368a67001a28ca040c4d7160d01e623a8bdc80d3140c1064061817e1dd202dc4d70a45015654784a0808b24b427a894080832bb44b2402f8a1e1bc40b48484805b059415640238a7a23fa010c1ad0005007e2be8575056a0cea004c919124627d44a5890713e6055c22f8898800724e4011802f130a1184046804513060d840a685a1003e26040018489131a08644bc802f001223e400f8981007a087c02a401f800600bc00488f9004626142308045130601040924003804600bc4c28461011a01144c183610042243c1888003130200b4164804106fa22e431483370c322ddc4c34003862200bc00488f900462614230814d0042243c001832d117201e400f402f825e261c010890f008a260c0118b3f130200bc493830100c100be0518121081619742ea8b7e803f007c5ff8aeb152d008e02289831312008c1ad89850396262401780451306008c1b1898d00b6261c010890f00d222e400f8bff0b5616641db82c905c101a64c4802f008a260c011835b130a0ccc0308163121219aa030c02101e1016e4c383110cfa01844c04023805e262402d802300d22612011c023131a00bc4c3805b064a22e40408a6913010206011898d005e261c02d831100c30c641f8898a80b7008c4c6806112fe052c0178987131200844878003010222e400f808517fe021c2d585af042e087456d859b12f208cc044805b02be23e4231892703e6261409085cb10662602040c023131a01844bf802f13120084001809d0102087404d8232813b26240178021011a022c4c2897915fe026e0b180f08103008c4c6806112fe052c017898700062d743058adb0bb2022447c80310c5a052c5ae8adb0c16176404488f90b861864330804b0cce116c4bc898506da282c19e898b01022602044c14b0042243c09480090f4e012c0b581e312f20abc3524023805e26240018023062201a45e08984804701844bf82250296008448780231172007c042808794f62ffa011c023130203344c44079823e1eaa011c02f130e01844bf814b044a008c45c8021121e01e404388f900fe2d6c5ae408786222bca03cc02f130e01844bf814b044a008c45c8021121e0edc16e898900f2023403f808b130a23e44bc803114161c5c4c58333058611a44a784a707aa2f9a040c04513060b24010890f05ca1244323894e80f301144c1814b044a0b24010890f076e00b42e1861905c1008e18d808514f6008a030c02f004203dc03c898900c20dac017800317d2261c4c0898b06320ccc39c4079967e018601789870042243c4c2846300c222e400f894c80c3002447c898906ea0182034c98706220c4c33e8980805f00bc4c44061808a000c34181651012216a02ac81b12ed0026010890f02520022017c0451306000c524898100aa2614046802f06220cdc45c8ad30b6216b41bf402f8006008402a8a4906ea0c1c16a806117ee00ba030c375060e0044010800300a603b40b1845680ab0dd423581aa808b0d2408c402586361ce2004c021121e0024050891b01460112004c055001200844878025130a261c03088b900062faa030c32101010156004898501060084487802500aa22e440680810b6e0c4419185cd059e)))) (q (q (ReplayFast.packedGroup 6 0x2cc06c806d168a018c0c64193814a15dc01c805b039e29b201cc0a5079a15fc2bd87ef07a221cc06080390c86064c249812b0f52083a0c9c0a5039e0e2a01cc0a5079a15fc2bb857b10e6004406080390326108c2a081e7039e069414f817f061e01c41f0820a83cf02942bb84230a8207b426380710619064e052803903220f4405d83cd02ce15c42bb80e503ce06c42a881db00b609742f8876b08fe064a0f3c0a5079a15c41e881cf068e15440ed4039814a0f342bb83d10072288427385411266013607280fa807302940f383cd0afe15ec00880390a4e15042a8839503da286c02641ed87620c3201cc1e7079a15c401c81eb040100e61e880bb0fde033429a83950071079e3f780cd07a202940e780bb0073288c52a4011814a03040088a190aee079c05782f107a200fc01c818d07c20c3a0f3c0a5143215fc2bd80110182079c1e8803f007206341068307044e2a4a0f3c0a51432010c01e818d002203041f0830683630294273854101f5031e052858b128a2eb406341ab869630a20b2c1651805069e2c484410896009a0cfc12b006d061e29b827f140228f20b4c3f9074a27ec60e826c805b21ac016415780e6297a093c5e3018d0346047816707f207ec1e682e901a2049a0a0c095027f085c0fb842e827b29440be86b6824f061c58a819e822b24d44f8840b13d50376480892b024e2452068c0ab022a0d443f5402f890a1bc40178696819f238420588e6818f11c41538c02813f023c01381870fde05a45624095840e26ea049c0ab176d0196007801301a100b605981aa80470864011812d027d008e05d858f087a2cb41478007027a00b4239809502ae008c55f8a60804702ec01680070b1e10f41478b2d08e602543f9801f01d601945e7800f014a008c2ac829505a221e2016c0bb165a027c2c7809312aa01c4037843d051e00b409e409f817610f4147813d03620864596814103da0ffc07c800715e6069c0f3800709f6110404f81690dda031a04fc2a3013e037406741a7961223cc5e581a709e2086a0f6c1b108d61d320a0c0bb036211ac3a6828f017610f409e80070b1e0a3c1608b95047608940a0809f03da033a112c15f180604420d8cb2d0f0610f4147813d02be001c5a6863d001a119a00fc2c50362024c0ff801e843302ec5d08c24842b23bc1aa88a8840f270c205892a83f7023c0b383ce83ef0c5c39c4047808e1ce2024c0490e710776268873883970c7439c41bf86421ce20d4c40707590476203811c833f10743af418f883e1d7a0c3c4210ebd05e6204875e82d311343af411182221d7a0b3c4370ebd057621a875e81732bdc05c4121859e04820abc15d09d501e62b38078821b05a408641198ca204620aac6090e3103ce50280f2828309bc28c413f84de1b4a067c26f0e35031e137877e814b09bc3b6409f84de1bea04dc5090f1d023e1d1875e8117022c10c819e810f06140d9823517a501fe57982c302ad01ae37c823f0e5d019e52286c480af031c3af402793fe1d7a000c007051e159c2b7856d0aca15c43af8057004e081c16082c504c61ec432c8353027a039400040278aca1d7c0358067004e0554120840b0699019e147805700ce15bc2968af3014a288c2b8806b027a103405d8007085a2952035c2430aca159c5858a3f00d5019e2b8856f0ace152451b813e80af15c414780570ada15c42b28567000e0a3c08f82af0582098c53981410cb207dc1a9806702f2059c10a824104362b7457e88210f3d019e2b885650ace0a3c2b682c1028207dc00382c515f20a4c61d875f0ade0e5c072813d146e2c2c52880cf0872180c3c98ab1030e19ca02bc1f9013e04fa013c5650b4e023a011c3fd0181001e2678087000e008c013818f05bd009e0118007010e0bdc2c784cf087a116c0f1828f023e0abc3a884e31292221403381cb0bb62b6c0d48b2d120a01fc02b8027003a25c404d88de8353221457981bf03fe237c4b881c51349008e003843d004609ac15c4007899e001c0c3876c800f0ffc3f9843d000e06a4011400787fe1fcc220843d03ba0e1c267876d000e0a7c0fd8801139107ee21e8441039607ec400868e843f0a74418421d8b162e9210bc9b5135e102c4944213817e1baa108c3d3047e1ac2104c8a50816235a0c6c57b096905660ac818c80f3056403c420382b227a20a7c159029d031e0ac80c68403056442141eb82b212ba0f4c159052d079e0ac8a4a83c305645fc41df82b212ea0edc159177d06260ac818883b305643ae41d382b21f120e5c15910c9070e0ac82d6837f0564100418382b2060a0dbc159143906c60ac85808357056429c41a390de1d7a0cfc3650cc1063e003819109a620e205ccaa30a6e0fec21f858b0e9602e43fa82a70821062e22080b682e70a742fa417186261ce20b6c77902d702fc3674163853e0c1a0adc37b00a50566137853b0ed9042621e8108824b04942b540d589520352019c5670066006a078c19701e104262b38108808301044b4400581d600120a0c28f02822ef2067c22d019d051e22480b6824b0a742fd85ef0b4a0acc12b81b9148d043657d8611169504261458ab4801714f400540f1816e188c1ec865481bb065413840db873e0bb41e7409984f621d2041c3fb018101ee1d48575045d013657980f280970494086404588060302019c28b0edd) (q (ReplayFast.packedGroup 6 0x88c1f289a701622a1c0248047133a1ebc59d82470b6621dc48040bd804a02f40c9830c817b058c04a40b1829624fa012c0a5012a00940be8401035e2af40398077046e269c22b89c70b06270a04ac0c1133a025405e8003014a02c403d80c114622672060c961038e06e40e289c50006201446540b192c2041c4b080b1133a030410281850372000a060caf3038a232a058c961012a232c0e480bd138a000c25b84de812b000401280e3141e2ce4115825e804b029400080b10a82136421185750af20094579807f08f2029405884d9004a150421185750af201fc4b084e113821a54378407f80fe0682012c0a50162150421184d90a0e2704465802513622e8c060805f167a04841a5809500ea2edc06586ef158d030605280b10a0e270446584b7000600944d88637017902c600080d3061a0c2c03a83e5002a036412f4069814a0fec008850301b6003c0cd8068807b004414483cf07aa14dc1d283a70cc60bec01b803d028603bc0c383011426075426040a9802e029e12981d7185d026603a807100ee0dac0674089814a059c04783cd05d202bc08b8083972630a2034c2890929017e33e81aa80b30fec0524057802229b43fb405382d2200a022c21d014900a600f80010e4a30443ba401f8002029439280b7089605740444001814a0994000401b9462000a000c0a50002020c096842d01820f7400d83bd0ee9006e0008083003617c42fc8a030b9e1fec014828708920f6c389401b84b200060528045003e0a3400d80010b1a0314010c0210da1011605f801f051a00a6052801b01061df42c680d4803f00a400f80bf0089007e052812d003e020c21680010d461b141cc884c808b0294041812d085a1ddc41d40298106065410980010d45007e00d80010da1006e0528001010630641338859098a006c096842d0eea1b343c481ef0151006e00d880f003d008e0f780a6803f020c3ab401b814a216426282671832020c0008757014a020c011842d01820f7405f83990d9e07bc329400d8eb623c2003c4490f150006022800707160004003c12d014900060528045051e163416280010586001c46580470092191c480893f057e08ac08f801b13620d2c00689bb10520fc402c82c90006271c2d9822306c6181c3058c07069e05144e1837508a1006e0528001008a020c00d4007814a00040228083000e006e17b849b026a006a003c0a5051e163416280010c8e011416182bf0456047c060800d000e037c1808138801b029442c81350735001e052834b0b1a20a41f88003000e1a0433a8749053d001e003804903ee24f44d7891d137226d41b181490446118433040079156231c44f88a102de00a40a482ea80030294029801b051e16341628001057e001c0f9801f026604dc076816109da0a1416d4007814a014c022801b051e16341628001057e020c02f80bb0186003403481f50fe204c40038b0d16a5001e052828f0b1a0b1400d81f500ae014c02280070716000415f822b0106030409a80c90a9e03dc29b81e080d3029400d828f0b1a0afc149820d17aa03e4304870e801b0294147858d057e006c029805f018601140008083001a08340348bd5022209e409a80f709bd0036052801b01820a3c2c682bf00a6017c061800d0002061427981d71162153c0f4405f828604e407680990161014e052828f0b1a0b1400d8245008a0afc06080e715e6014c08a814300be09ec058401b814a04b400d80a5051e16340e840c98d02093c0a0400d814a00342c6828f057e032450980ec836f065c04d4057814a163402b411595e61e32022c0450149020e04180a4819f1f04614405d822a06dc02e81c30396033c45341c393b6102c498405d80ba2ff410441b7836e01745fe88dc836f239c0e589e0822b08543a181f7022906a60888b72832702942a084d70752308c5c44183836a06cc039869a81ef02942a081c3035207aa01cc8c512be07144cd402f871a0fa2008c0a50aee00e451081670876139c2a0852b0a5210fc2bd80c1002200bc0e78370805f113c0178ae30342027412484250afe0e74225895b08a62b641d080f905260a040c1409d889625d201cc0a5013a073c01c80c1087e2b8c0b3843b032500e60528577013a073c057843f084a030401c8011074e0f0c1e280f7140a120c0c8810d944620ea07bc0ef01b201d417a4039814a15dc04e84230a5200e41e5834101ed0276052810d087e15fc2bd80c1036e00441d283c5013a07320dbc0a50aee108c294852b0a4e02740db41cd839a281403f8482839b0c1c03a886b01dd02762bd857f021a10fc0e6803900220f2c24d809d01ed07362bd8533074e0e941e184990949043626281e7021a02940608722821b10fc086843b0aee02943c486f500b604ec0e6410d8d7a043437241e7814a059c21f843b0182079c280841508561a6422286950441079e05281670876123421f80c103271094017883a830713243814011802200e40c981e7014a15c406081a50306198c0bf85410aa208045e883e10cad08063d58645140a2c820f3c0a5002200e41e585770326079c10387ab140a309c0368071040203ba103c0a5002200e42bb857b0afe10ec1e5819303ce0304241820f01de124c5a283e1040303645d180af18361544245853e83cf02942bf85710aee15ec060852b02b2139c0d2809d01de) (ReplayFast.packedGroup 6 0x160f7818110d1000e01080050016000c11a8a31145a021c05c80388043001c0b1815b00de06d4001800b835a1daa002c00700b200140118021026a07c4240807b032615d42b683ab001603b2010c03f003a00a4001813b02ea0082014c023036601940184005803a10b40028041008e04b4014803b01e21b0a023c00707ba0ef2020c023000a007405d8031000606b40308449016e04c2018c1b5036601bc0078a9c8047058c0034005800e058c003801d0062025402081dd004600145b84041885a001c1ee803b02d60ef2018c135003a10b400383dd018a131406a803100460ef401d4023885a008c01f4031826a031406a816d000e007421683dd007e07bc05f80670a4218d200ec161000f0074003833100ee046c0188077000e242c37940318062034a00ec00700ee2f22003c077000e011c003868108dd001e01880d3000e05a406781a1003a01040cb895700d62b8c056401d82821104225801c800f001c00d4041842621f407b40078062034c08d8007061e29ac42f833902a1001e1bb837503ce046c01880d3000e033c0a580c30aea149c24f8c050de5001e0038031034201040e886f1053a11744d5403580220f3a018c0a300da00c4028803500ea081c06c81510de6033c5174035806a00c403680a300ee0c3c3798151019e0a7a028c03101e900d60188201154900c60188035012e01b410380770cae0ce40a58051042d00c603b8c0500da00d40fc81e3012e00c4100820703c207f40ff8091018202145ef40c182ee018a048c1571806050410a815d054100d60368339006a028c42f403580ee00d4602805182d2030c2938529029615d40c8849f019a043201ac03500da033c1a081a500a215d42bc81410256024403680cf00c602160cd842d0109014601a806d019e06940bf8341068a014406082ef024615ec2bf820a824701b41a2834108ee03060608529019a01b406780859446059a028c05100db01dc0918af302e2011c0a08169010a05740c684c7057601b40388c0308dd05c603f82c317ca03040a58527181e137a091c07703d9028e051818502e2046c09a81f50182048c35b41718402081c5cf40a3830a028c09a81f5018215d42bc8c090279059e47e812501ed01fe103817080ef04d40b380d501820504023c0070d2a1d8a003c00700ee04d406085790aea059c06a81f5008e12dc4404047933e2bcc03f8963041e011a03bc00702ce035409a80c1040e0a6c00d807702e3025c1618af3042d01de59e8170800f001c05b8120800f001c286844100ee272c08d822d03ce1f5a116c30d061e033c19c829f106d01de03b850d139a12ac5c2800280ef01dc10381b5133e070400141bf853a02c20b2c1e702c905c61168171037e231a116c9b303ee2332098c12d017e04c2115c5df0ad616542f786910b0a2bec5264033802e003c05385050065089e0a08470844b05041c5422380e22fb20edc49b03b508865cc80b701ed08761ba821b80220c3c32b87e68003000412a421180020842035c00100d502e60008412814b02e4052410982120292019c033014904be09780a480f701ec0524117822e029202dc05b014902be05780a484331cc40524085810a0292040c0810149028605080a4842f0004163421589c20292109c0010741083626580a4841300042a1420780020f82100c001168907d626c80a483e730d405241f1875202920f4c0010925079e00083e4839f073c05241e3962602920f0c001141d07460008484839b00045c741cb928a02920e4c001055507163a980a4838717dc05241bd954602920d7c3c1014906ae00087e483371854052419580021aaa0c3c893014905f655a80a482ef1fd4052416f8fbe02920b4c5170149059e28380a482c7100c0524161880202920a5ca210149052627380a4828b155405241418b16029209cc551014904de2a680a4826b1504052413387ee0292098c0010d5d04b6000872482430004391411580021ac2088c001054903de000872c81cf000412640dd80021cba06dc4d70149035626d80a481a7000412440cf89ba0292064c5590149031625f80a4818712cc05240c18846029205ec0010db502c6000872a812b154c052407d8aae0292027c3f30149012600084ac808f00040cb83a080871d34052403f80521b1201dc0290d81009600086be803b0574236401b803625840cb80a5004a007426e84db0076026c4e3403b814a0004012801d09b6006c4b08b8f133a06e45c68002803b2714000801b12c2071c0e481bd133a232c59c8002803702940128b0100360c040528025003a271426e829f0806270401d8685138500ee1eb891e803b000400d8301145a000c0e0899d168a193c12f401b814a0094580801d138a006c5168003007607044ce403b814a00040128b010806007400d8a2d000612cc29589c504922e3c0f88b45138e0a145a884ab0e06269a00dc0a5004a00744e28b0112c2071c0de801b13390076052801d12c2009426e8b010a1a06dc4e3401d814a009426e829f145e068401d8129003205dc0bf817d132a007419c8024803b00040f180251256232c543899d168a07e45a88901134e01f400e8a8b0fda2aba01dc0a5004a100c4e0892b009e010c01d803f119626c448080dd122a01f42e54025800200940018095017a01dc03884c711960d2c1bb89bb138e))) (q (ReplayFast.packedGroup 6 0x3402a8b4d17e20012006c00310f206cc007801705fe0462002c0030016001c06982190a5604d40a08055169a00140c28a29036a07942bf87ff0472110411540058006034c10c8135000a007c05f8911121a06e448940058052001410889528013002c0038219026a0024006896f032e00544c781b9134607340094015971a004e04d89d8801b086409a8161028204440e4804903ce0a240098055001a089c09384e903461c52006c57b087a03ca004c219026a034c0098b4d00aa14942868505001205f4006896f036e2762006c0d3022209d4139828b001a07943514009843204d40698013169a143402e805502c2057400a8165013a06dc0044015820e25ba005c0070432149c09a8161028225f40b781f301a615ec5cd800b002703a41f5400b800e05040b081f302de0864293897d053a000c14982190a5604b40058429032a06a405c400b800604b427d8357022a13ec0b081991249001e003811f0016051c090400b837e02c4011873d032e1bd43c480a1156204ec1da40078006001c3ba81bf01621b3405f873d020a002c37a813b01421e22003c147000d0046240805b0ada04d40ec843901de035c016400b853a096408285f30c1e0acc0dc825a800f000c01f81750229001628782088007000c0098005026a0052002c0270036001402c8055006900160028013000601641c581b0800b00c400d8013001604cc00883cd14320f3c1748007000a306a003c01b026600441e682e9079e2864018800b000e001603a81e70096024c00981330006052403a852b000a002a003c0190266000c00981490a56002c4118005800a001a00cc01b026600441e682e9079e28640e78031001602ac00c882307222edc0e480328063020c0098031013200ec009813308c900c601b80308077016407d403780160a2400340318006002c00981130a56005200dc013000614a400ac0590291004e00980150061004e01c80110016000c00d800700a6003c009801704a202a40eb81290faa284c61b8bb70111006e01c8011006e000c01e801b053e00ea01ec039002200dc003800b000600f406581d309f6048458f8124807700e4008803709be001c0058003007a032c2438041018e2d545e18447013e01e410240378016159c0018007188201a2018c0590022015401b83d504462f8a015c36b1805002e005802b0062116c227808f037a0342018c02b0016044405c81330062250a015c059000600ac0a4813500ad00ae015805f001600ac008845b089e110c01d804517c6088c01b404580161a54221845b089e00ac01d889500820044077868d00ea053a01dc00b0d2a22540208055078e076c0dd84b7031100ae02080110016116c1e683d50a5e14dc0478055089e1a5422188eb13ca07dc10189ec8017002c4c980278876009c022400b801600ac018c3310266004400181490a520c9c1e6402b80160e2c21d8027809e089c0278003167e045c1d287ee8017011438c8111075e00c402c8027001600ec07e80ff0202112c0d389d7128e275434885f304ae09640158a790ccd00ee225892e80170044022800301f2002c05d870b07aa0f3c0d78b2b065601d41834027808a009c0fd80f90176002a018c44f0882162434885f304b202ec026400b92860552001c0030af215dc0238575006200ec10e8b93043630a4038807503ce081c1b4830309f2001c029800b002604ac05380670f560474206403b800e000c18281cf0aee011c01d803100a6002c2438001001e130c035851300de01cc031868d186d01ae033800f000615e42bb856d007615d4018812b04021a3415480ef078e0562033c0030af215dc02381410aea00c40cd83d5068e07a4321812a800715dc023803b0062001c0018067090e00043c885c4800708942ba8579000e15dc023803101f6000c03f8af3033d019e0238575039e223459b820c80cb21a40cb85f10cd217f452381c10a6101861cc8596809b01640fd4003809a000a02ec0e100050156072800280a303ac0014047828a000a020c139000500ee09b800280730324001403180fa000a017c12d047e1baa014c1970d9d008e0b98ae70e7619a40a6808a8043050410f401d82c2046200dc0590022072c15380c7071e023c1118b56802b000c02c80110682043a005c00300b20044196810e800f048400580a5000e005426686f4802b002c00380590f7e023c221887c80170484005823f0999002e35180bd00b2004405b8c110882089c37a4007847e001c05286f4800f01643df808f088602da001c003000e058c0058003000e04d400d80c50aee0c042b6802302c6064c0b080590042007400a8a330062036200dc007000605840b18301004200a451980d900ea0e3400d802f06960c1c16a813f02f100be0038163000600a406c802104020164011851d02a100a6010817b000602cc05a81ea8047008c25b8023026a001c00180df02c2058c1808021018a15dc0148a3301b200bc018c07506961eb402e818e8053000c0118135018a15b405980b503bd008e0c180028043000c0718006802b0d2c00a80b3016a0bf433a817903d6017200ec003000e037c3358015005d002e185830d002a01d406c4005851206aa000c5790aea061409e8229164a0002001c023000600740038059085a001c1ee8757000a1d9c0f8848101b615d402a8665093d) (q (ReplayFast.packedGroup 4 0x19409040018bbe000c003842d0c720002003c003000229ac0d08161025e001c27d857b0afa127400e8055169a050c01f8c4300420482003c003000206840978a2d0432149c22d80d30322127c16e8007007e0e64004808d00450026001803f011a0452003c161028210f40848b9b022202e424b40058ece000400280010322095c2f885fd02421ca43b54005800606742818187059e0be424c8163002100060018009000a077400381c3000200940b18197001604b405883df089225ca005c0650011001e264806501b900060018009000a07740b1848d000e02bc0e1842d001a065c4ac896b00160004017883b07be1052006c009000a07740e1823b040e080422b8009000a07740e18163000e065c49b896b12da117c33480b0801725640e089508013000c0038005001204d4005888d010202842ba80d3038a05246118b0d00a22af41f3400b801204d410c82208013000c0038009025a0374529847f00c217fa004c0050012103c0e3873a801314243b54007853a0482002c00901720024149800b000e0864295813502c200140a98c2f02060754007800d002621e450a80e68027058450281e1031a089a006c15f06ea086409a81610282300c0ae838908ee2f0c118800c801f010c0bb81a9021600aa002c00b000e086409a816101a6) (ReplayFast.packedGroup 1 0xa000c00080db0ed5000e090800314460492001c0010072048421280030316089a001c003085900160908509035a2a7a000c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21921 : (runProg 6 (evenMask 217) (s21921,get4 s21921 0) p21921).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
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
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h56 h64 h76 h80 h84 h90 h91 h99 h102 h107 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u35 := (R u99 Z1765 99)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4541 u38 38) u56 56) u102 102) u120 120)
  have u67 := (R (R (R (R Z4542 u38 38) u56 56) u102 102) u120 120)
  have u5 := (R (R (R (R Z4543 u38 38) u56 56) u102 102) u120 120)
  have u69 := (R (R (R (R Z4544 u38 38) u56 56) u102 102) u120 120)
  have u20 := (R (R (R (R (R Z5145 u38 38) u56 56) u84 84) u102 102) u120 120)
  have u26 := (R (R (R (R (R Z5370 u38 38) u56 56) u90 90) u102 102) u120 120)
  have u27 := (R (R (R (R (R Z5461 u38 38) u56 56) u91 91) u102 102) u120 120)
  have u43 := (R (R (R (R (R Z5722 u38 38) u56 56) u102 102) u107 107) u120 120)
  have u53 := (R (R (R (R (R Z5747 u38 38) u56 56) u102 102) u117 117) u120 120)
  have u63 := (R (R (R (R (R Z5751 u38 38) u56 56) u102 102) u120 120) u127 127)
  have u25 := (R u57 (R u27 (R u26 Z1239 26) 27) 57)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u59 := (R u63 (R u57 (R u43 Z3030 43) 57) 63)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s21921 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z6248,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1119,(R u76 Z2287 76),Z3575⟩,⟨⟨(R u7 Z337 7),Z6596,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1496,(R u121 Z2535 121),Z3873⟩,⟨⟨Z618,(R Z6996 u28 28),Z618,Z618⟩,(R Z1764 u102 102),(R u62 Z2790 62),Z5515⟩,⟨⟨(R u65 Z845 65),(R Z7589 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2054 u38 38) u56 56),(R u126 Z3210 126),(R (R Z5820 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z6336 u80 80),(R u1 Z38 1),(R u1 Z38 1)⟩,(R u7 Z1146 7),Z2346,Z3665⟩,⟨⟨(R u1 Z389 1),(R Z6754 u28 28),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1581,Z2608,Z4932⟩,⟨⟨Z653,(R Z7255 u28 28),Z653,Z653⟩,Z1836,(R u121 Z2951 121),(R (R Z5601 u38 38) u102 102)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z7695 u28 28),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,(R u57 (R u43 Z2099 43) 57),Z3328,Z5984⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6416,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1206 u56 56),Z2401,Z3735⟩,⟨⟨(R Z462 u12 12),Z6830,(R Z462 u12 12),(R Z462 u12 12)⟩,(R Z1656 u80 80),(R u99 Z2659 99),Z5015⟩,⟨⟨Z703,(R (R Z7451 u28 28) u80 80),Z703,Z703⟩,Z1860,(R u121 Z3046 121),(R (R Z5669 u56 56) u120 120)⟩,⟨⟨(R u20 Z977 20),(R Z7759 u28 28),(R u20 Z977 20),(R u20 Z977 20)⟩,Z2164,Z3384,Z6060⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6500,(R Z294 u69 69),(R Z294 u69 69)⟩,(R (R (R u27 (R Z1363 u25 25) 27) u28 28) u59 59),Z2463,Z3823⟩,⟨⟨(R u76 Z580 76),Z6869,(R u76 Z580 76),(R u76 Z580 76)⟩,(R Z1734 u38 38),(R (R Z2717 u84 84) u120 120),(R (R Z5261 u38 38) u102 102)⟩,⟨⟨(R u71 Z748 71),(R Z7526 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1992 7),Z3121,(R (R Z5732 u38 38) u102 102)⟩,⟨⟨(R (R Z1075 u69 69) u117 117),Z7809,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,(R u43 Z2244 43),Z3475,(R Z6176 u80 80)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z6272,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1125,Z2304,Z3593⟩,⟨⟨(R u7 Z341 7),Z6660,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u126 Z1535 126),(R u121 Z2548 121),Z3877⟩,⟨⟨(R Z625 u5 5),Z7066,(R Z625 u5 5),(R Z625 u5 5)⟩,(R u99 (R Z1814 u67 67) 99),(R u63 (R u53 Z2836 53) 63),(R (R Z5534 u38 38) u102 102)⟩,⟨⟨(R u65 Z853 65),(R Z7594 u28 28),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2074,(R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64),(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6356,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u71 Z1161 71),(R u62 Z2354 62),Z3691⟩,⟨⟨(R u65 Z415 65),Z6777,(R u65 Z415 65),(R u65 Z415 65)⟩,(R Z1603 u127 127),Z2613,Z4979⟩,⟨⟨Z663,(R Z7354 u28 28),Z663,Z663⟩,(R u99 Z1846 99),(R u121 Z2956 121),(R (R Z5629 u56 56) u120 120)⟩,⟨⟨Z917,(R Z7737 u28 28),Z917,Z917⟩,(R u121 Z2126 121),Z3351,Z6008⟩⟩,⟨⟨⟨(R u20 Z160 20),Z6436,(R u20 Z160 20),(R u20 Z160 20)⟩,(R (R Z1230 u84 84) u120 120),(R u63 (R u43 Z2407 43) 63),Z3762⟩,⟨⟨(R u76 Z477 76),(R Z6842 u28 28),(R u76 Z477 76),(R u76 Z477 76)⟩,(R u1 Z1666 1),(R u20 Z2670 20),(R (R Z5033 u56 56) u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z7466 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,Z1871,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z5691⟩,⟨⟨(R u20 Z986 20),(R Z7763 u28 28),(R u20 Z986 20),(R u20 Z986 20)⟩,Z2177,Z3390,Z6084⟩⟩,⟨⟨⟨(R u7 Z316 7),Z6524,(R u7 Z316 7),(R u7 Z316 7)⟩,Z1447,Z2482,Z3837⟩,⟨⟨(R u76 Z588 76),Z6876,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1740,(R u53 Z2725 53),Z5270⟩,⟨⟨Z774,(R Z7530 u28 28),Z774,Z774⟩,(R u99 (R u71 Z2010 71) 99),(R u62 Z3191 62),(R (R Z5741 u38 38) u102 102)⟩,⟨⟨Z1082,Z7815,Z1082,Z1082⟩,(R u43 Z2250 43),Z3524,Z6192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6296 u80 80),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1129,(R Z2318 u61 61),Z3616⟩,⟨⟨(R u71 Z361 71),Z6680,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 Z1546 126),Z2576,Z3882⟩,⟨⟨Z635,Z7105,Z635,Z635⟩,Z1818,(R (R Z2874 u117 117) u120 120),Z5544⟩,⟨⟨Z864,Z7627,Z864,Z864⟩,(R (R Z2080 u102 102) u120 120),(R (R Z3315 u120 120) u127 127),(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6380,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u71 Z1169 71),(R u62 Z2367 62),Z3710⟩,⟨⟨(R u65 Z424 65),(R Z6796 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1614,(R u99 Z2645 99),(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z685,Z7372,Z685,Z685⟩,(R u99 Z1850 99),(R u121 Z2960 121),(R (R Z5650 u56 56) u120 120)⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z7743 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2141,Z3359,Z6028⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6452,(R u76 Z185 76),(R u76 Z185 76)⟩,(R u121 Z1279 121),(R Z2449 u107 107),Z3780⟩,⟨⟨(R Z491 u90 90),(R Z6846 u28 28),(R Z491 u90 90),(R Z491 u90 90)⟩,(R u65 Z1692 65),(R u20 Z2682 20),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R u7 Z719 7),Z7492,(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R (R Z1920 u69 69) u102 102) u117 117),Z3106,(R (R Z5705 u56 56) u120 120)⟩,⟨⟨(R u53 Z1032 53),(R Z7768 u28 28),(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2186,Z3441,Z6108⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6548 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R (R (R Z1472 u25 25) u30 30) u61 61),(R Z2503 u80 80),Z3859⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z6899,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,Z1753,(R u53 Z2735 53),Z5292⟩,⟨⟨Z782,Z7544,Z782,Z782⟩,(R u71 Z2018 71),(R u126 Z3198 126),(R (R Z5765 u56 56) u120 120)⟩,⟨⟨Z1103,Z7846,Z1103,Z1103⟩,Z2279,Z3563,Z6212⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z6312 u28 28) u80 80),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u7 Z1139 7),Z2336,Z3635⟩,⟨⟨(R u71 Z367 71),Z6704,(R u71 Z367 71),(R u71 Z367 71)⟩,(R u27 Z1558 27),(R Z2585 u58 58),(R (R Z4926 u38 38) u102 102)⟩,⟨⟨(R Z649 u69 69),Z7172,(R Z649 u69 69),(R Z649 u69 69)⟩,Z1832,(R u57 Z2945 57),(R (R Z5569 u56 56) u120 120)⟩,⟨⟨(R u26 Z882 26),Z7686,(R u26 Z882 26),(R u26 Z882 26)⟩,(R u57 (R u43 Z2086 43) 57),Z3321,Z5968⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6404,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u71 Z1175 71),(R u126 Z2384 126),Z3718⟩,⟨⟨(R u65 Z431 65),(R Z6808 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1637,(R u99 Z2651 99),(R (R Z5005 u38 38) u102 102)⟩,⟨⟨(R Z699 u80 80),(R (R Z7413 u28 28) u80 80),(R Z699 u80 80),(R Z699 u80 80)⟩,(R u99 Z1854 99),(R u121 Z2964 121),(R (R (R (R Z5660 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨(R u20 Z971 20),(R Z7747 u28 28),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2154,Z3376,(R Z6044 u80 80)⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u38 38),Z6476,(R (R Z269 u5 5) u38 38),(R (R Z269 u5 5) u38 38)⟩,(R (R (R (R u26 (R Z1311 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z2453 u107 107) u127 127),Z3801⟩,⟨⟨(R (R (R Z545 u67 67) u91 91) u107 107),Z6858,(R (R (R Z545 u67 67) u91 91) u107 107),(R (R (R Z545 u67 67) u91 91) u107 107)⟩,(R u65 Z1703 65),Z2695,Z5241⟩,⟨⟨(R u7 Z725 7),Z7513,(R u7 Z725 7),(R u7 Z725 7)⟩,Z1977,Z3117,(R (R Z5715 u38 38) u102 102)⟩,⟨⟨(R Z1070 u69 69),Z7796,(R Z1070 u69 69),(R Z1070 u69 69)⟩,(R u43 Z2202 43),Z3469,Z6128⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6580,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1485,Z2507,Z3863⟩,⟨⟨Z599,(R Z6961 u28 28),Z599,Z599⟩,(R Z1760 u102 102),(R (R u53 Z2744 53) u61 61),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u1 Z817 1),(R Z7578 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u71 Z2023 71),(R u126 Z3203 126),(R (R Z5776 u56 56) u120 120)⟩,⟨Z1114,(R u76 Z2283 76),Z3569,Z6232⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6252,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1121,(R u76 Z2288 76),Z3579⟩,⟨⟨(R u7 Z338 7),Z6600,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1497,(R u121 Z2541 121),Z3874⟩,⟨⟨(R Z620 u5 5),(R Z6999 u28 28),(R Z620 u5 5),(R Z620 u5 5)⟩,(R u99 Z1792 99),(R u126 Z2816 126),Z5516⟩,⟨⟨(R u65 Z847 65),(R Z7591 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z2055 u56 56),(R u63 Z3231 63),(R (R Z5825 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z6340 u80 80),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u7 Z1148 7),Z2347,Z3670⟩,⟨⟨(R u1 Z392 1),(R Z6769 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1582,Z2610,(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z654,Z7292,Z654,Z654⟩,Z1837,(R u121 Z2953 121),(R (R (R (R Z5605 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨(R Z913 u84 84),Z7703,(R Z913 u84 84),(R Z913 u84 84)⟩,(R u121 Z2115 121),Z3333,Z5988⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6420,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1210,(R u43 Z2402 43),Z3739⟩,⟨⟨(R u76 Z467 76),Z6837,(R u76 Z467 76),(R u76 Z467 76)⟩,(R Z1657 u80 80),Z2661,Z5016⟩,⟨⟨(R Z704 u80 80),(R Z7456 u80 80),(R Z704 u80 80),(R Z704 u80 80)⟩,Z1861,Z3071,Z5670⟩,⟨⟨(R u20 Z980 20),(R Z7760 u28 28),(R u20 Z980 20),(R u20 Z980 20)⟩,Z2167,Z3385,(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z6512,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,(R (R (R u27 (R Z1364 u25 25) 27) u28 28) u59 59),Z2472,Z3830⟩,⟨⟨(R u76 Z581 76),Z6872,(R u76 Z581 76),(R u76 Z581 76)⟩,(R Z1735 u38 38),(R (R Z2718 u84 84) u120 120),(R (R Z5262 u38 38) u102 102)⟩,⟨⟨(R u71 Z749 71),(R Z7527 u28 28),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u7 Z1993 7),Z3123,(R (R (R (R Z5735 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨Z1076,Z7810,Z1076,Z1076⟩,(R u43 Z2245 43),Z3512,Z6180⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6276,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1126,Z2310,Z3613⟩,⟨⟨(R u7 Z342 7),Z6664,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u126 Z1536 126),(R Z2556 u117 117),Z3879⟩,⟨⟨Z628,(R Z7080 u80 80),Z628,Z628⟩,(R (R u99 (R Z1815 u67 67) 99) u107 107),(R u63 (R u53 Z2839 53) 63),(R (R Z5535 u38 38) u102 102)⟩,⟨⟨(R u65 Z854 65),(R Z7595 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z2077 u102 102) u120 120),(R u126 Z3302 126),(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6360,(R u1 Z43 1),(R u1 Z43 1)⟩,(R u71 Z1163 71),(R u62 Z2358 62),Z3692⟩,⟨⟨(R u65 Z418 65),(R (R Z6783 u28 28) u80 80),(R u65 Z418 65),(R u65 Z418 65)⟩,(R (R Z1604 u91 91) u127 127),Z2620,(R (R Z4980 u38 38) u102 102)⟩,⟨⟨Z665,(R Z7357 u28 28),Z665,Z665⟩,(R u99 Z1847 99),(R u121 Z2957 121),(R (R Z5635 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z922 20) 27),(R Z7738 u28 28),(R u27 (R u20 Z922 20) 27),(R u27 (R u20 Z922 20) 27)⟩,(R u121 Z2128 121),Z3352,Z6012⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),Z6440,(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,(R (R Z1231 u84 84) u120 120),(R u63 (R u43 Z2413 43) 63),Z3763⟩,⟨⟨(R u76 Z479 76),(R Z6843 u28 28),(R u76 Z479 76),(R u76 Z479 76)⟩,(R u1 Z1668 1),(R u20 Z2675 20),Z5037⟩,⟨⟨(R u7 Z713 7),(R Z7488 u80 80),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u53 Z1885 53),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z5695 u56 56) u120 120)⟩,⟨⟨(R u20 Z989 20),(R Z7764 u28 28),(R u20 Z989 20),(R u20 Z989 20)⟩,Z2180,Z3413,Z6092⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6528,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1461,Z2485,Z3840⟩,⟨⟨(R u76 Z592 76),Z6878,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1741,(R u53 Z2729 53),(R (R Z5274 u56 56) u120 120)⟩,⟨⟨(R Z779 u12 12),Z7535,(R Z779 u12 12),(R Z779 u12 12)⟩,(R u71 Z2012 71),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R (R (R (R Z5744 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨Z1088,Z7835,Z1088,Z1088⟩,Z2254,Z3530,(R Z6196 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6300 u80 80),(R u65 Z31 65),(R u65 Z31 65)⟩,(R u7 Z1132 7),(R Z2319 u61 61),Z3619⟩,⟨⟨(R u71 Z363 71),Z6688,(R u71 Z363 71),(R u71 Z363 71)⟩,Z1553,(R Z2581 u58 58),Z3883⟩,⟨⟨Z644,Z7126,Z644,Z644⟩,Z1829,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5548 u56 56) u120 120)⟩,⟨⟨(R u26 Z873 26),Z7641,(R u26 Z873 26),(R u26 Z873 26)⟩,(R Z2081 u120 120),Z3318,(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6384,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u71 Z1171 71),(R Z2370 u38 38),Z3713⟩,⟨⟨(R u65 Z427 65),Z6797,(R u65 Z427 65),(R u65 Z427 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2646,(R (R Z4991 u38 38) u102 102)⟩,⟨⟨Z687,Z7375,Z687,Z687⟩,(R u99 Z1851 99),(R u121 Z2961 121),(R (R Z5653 u38 38) u102 102)⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R Z7744 u28 28),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,Z2145,Z3372,Z6032⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z6456 u28 28),(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R u121 Z1280 121),(R (R Z2450 u107 107) u127 127),Z3782⟩,⟨⟨Z493,(R Z6847 u28 28),Z493,Z493⟩,(R u99 (R u65 Z1698 65) 99),(R u20 Z2686 20),(R (R Z5054 u56 56) u120 120)⟩,⟨⟨(R u7 Z720 7),Z7499,(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R (R Z1921 u69 69) u102 102) u117 117),Z3114,(R (R Z5709 u38 38) u102 102)⟩,⟨⟨(R Z1044 u5 5),Z7787,(R Z1044 u5 5),(R Z1044 u5 5)⟩,Z2187,Z3443,(R Z6112 u80 80)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6560 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1475,(R Z2504 u80 80),Z3860⟩,⟨⟨(R u76 Z596 76),Z6930,(R u76 Z596 76),(R u76 Z596 76)⟩,Z1754,(R u53 Z2738 53),Z5293⟩,⟨⟨(R Z783 u12 12),Z7561,(R Z783 u12 12),(R Z783 u12 12)⟩,(R u71 Z2019 71),(R u126 Z3199 126),Z5768⟩,⟨⟨Z1105,Z7851,Z1105,Z1105⟩,Z2280,Z3564,Z6216⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z6316 u80 80),Z35,Z35⟩,(R u7 Z1141 7),Z2342,Z3641⟩,⟨⟨(R u71 Z370 71),Z6708,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u27 Z1559 27),Z2602,Z4929⟩,⟨⟨(R Z650 u69 69),(R Z7217 u28 28),(R Z650 u69 69),(R Z650 u69 69)⟩,Z1833,(R (R (R (R u57 (R Z2948 u25 25) 57) u58 58) u59 59) u61 61),(R (R Z5584 u56 56) u120 120)⟩,⟨⟨Z897,(R Z7688 u28 28),Z897,Z897⟩,(R u57 Z2089 57),Z3323,(R Z5972 u80 80)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6408,(R u65 Z67 65),(R u65 Z67 65)⟩,Z1182,(R u126 Z2386 126),Z3719⟩,⟨⟨Z440,Z6809,Z440,Z440⟩,(R Z1653 u80 80),(R u99 Z2655 99),(R (R Z5006 u38 38) u102 102)⟩,⟨⟨(R Z700 u80 80),(R Z7418 u80 80),(R Z700 u80 80),(R Z700 u80 80)⟩,Z1856,(R u126 (R u121 Z2992 121) 126),(R (R Z5661 u38 38) u102 102)⟩,⟨⟨(R u20 Z973 20),(R Z7754 u28 28),(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z2157 u58 58),Z3378,Z6048⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u38 38),Z6484,(R (R Z270 u5 5) u38 38),(R (R Z270 u5 5) u38 38)⟩,(R (R (R u26 (R Z1312 u25 25) 26) u28 28) u58 58),Z2454,Z3803⟩,⟨⟨(R u76 Z574 76),Z6859,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u65 Z1704 65),Z2700,(R (R Z5244 u56 56) u120 120)⟩,⟨⟨(R u71 Z742 71),Z7519,(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1981 7),Z3118,(R (R Z5725 u38 38) u102 102)⟩,⟨⟨(R (R Z1072 u69 69) u117 117),Z7803,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,(R (R u43 (R Z2210 u35 35) 43) u59 59),Z3470,Z6136⟩⟩,⟨⟨⟨Z334,Z6584,Z334,Z334⟩,Z1487,(R u57 Z2509 57),Z3864⟩,⟨⟨Z606,Z6980,Z606,Z606⟩,(R Z1761 u102 102),Z2772,(R (R Z5310 u56 56) u120 120)⟩,⟨⟨(R u1 Z823 1),Z7579,(R u1 Z823 1),(R u1 Z823 1)⟩,Z2030,(R u126 Z3207 126),Z5777⟩,⟨Z1115,(R u76 Z2284 76),Z3570,(R Z6236 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z6256 u28 28),(R u1 Z7 1),(R u1 Z7 1)⟩,Z1123,(R Z2289 u107 107),Z3589⟩,⟨⟨(R u7 Z339 7),Z6624,(R u7 Z339 7),(R u7 Z339 7)⟩,Z1498,(R u121 Z2542 121),Z3875⟩,⟨⟨(R Z621 u5 5),Z7014,(R Z621 u5 5),(R Z621 u5 5)⟩,(R u99 Z1797 99),(R (R (R Z2821 u102 102) u117 117) u120 120),(R (R Z5518 u56 56) u120 120)⟩,⟨⟨(R u65 Z849 65),(R Z7592 u28 28),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2056 u38 38) u56 56),(R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64),(R (R Z5829 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z6348 u80 80),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u7 Z1149 7),Z2348,Z3689⟩,⟨⟨(R u1 Z396 1),Z6771,(R u1 Z396 1),(R u1 Z396 1)⟩,(R (R Z1601 u91 91) u127 127),Z2611,(R (R Z4968 u38 38) u102 102)⟩,⟨⟨Z656,(R Z7305 u80 80),Z656,Z656⟩,Z1838,(R u121 Z2954 121),(R (R Z5614 u56 56) u120 120)⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z7710,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,(R u121 Z2117 121),Z3339,(R Z5992 u28 28)⟩⟩,⟨⟨⟨Z141,Z6428,Z141,Z141⟩,Z1222,(R u63 Z2404 63),Z3742⟩,⟨⟨(R u76 Z470 76),(R Z6839 u28 28),(R u76 Z470 76),(R u76 Z470 76)⟩,(R Z1658 u80 80),Z2666,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z705,(R Z7457 u80 80),Z705,Z705⟩,Z1863,(R (R (R Z3092 u58 58) u59 59) u64 64),Z5680⟩,⟨⟨(R u20 Z982 20),(R Z7761 u28 28),(R u20 Z982 20),(R u20 Z982 20)⟩,Z2169,Z3386,Z6068⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z6516,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,(R u76 Z1439 76),(R Z2477 u64 64),Z3833⟩,⟨⟨(R u76 Z586 76),Z6874,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1736,(R u53 Z2722 53),(R (R (R (R Z5265 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨(R u71 Z751 71),(R Z7528 u28 28),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u7 Z1997 7),(R u126 (R u121 Z3156 121) 126),(R (R Z5736 u38 38) u102 102)⟩,⟨⟨Z1077,Z7812,Z1077,Z1077⟩,(R u43 Z2247 43),Z3519,Z6184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6284,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1127,Z2313,Z3614⟩,⟨⟨(R u7 Z343 7),Z6668,(R u7 Z343 7),(R u7 Z343 7)⟩,(R u126 Z1541 126),Z2560,Z3880⟩,⟨⟨Z631,Z7093,Z631,Z631⟩,(R (R u99 (R Z1816 u67 67) 99) u107 107),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5537 u38 38) u102 102)⟩,⟨⟨(R u65 Z856 65),(R Z7596 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z2078 u102 102),(R u126 Z3303 126),(R (R Z5850 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z6364 u28 28),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u71 Z1165 71),(R u62 Z2360 62),Z3696⟩,⟨⟨(R u65 Z421 65),Z6793,(R u65 Z421 65),(R u65 Z421 65)⟩,(R (R Z1605 u91 91) u127 127),(R (R Z2634 u35 35) u59 59),Z4983⟩,⟨⟨(R Z676 u30 30),(R Z7360 u28 28),(R Z676 u30 30),(R Z676 u30 30)⟩,(R u99 Z1848 99),(R u121 Z2958 121),(R (R Z5640 u56 56) u120 120)⟩,⟨⟨(R u27 (R u20 Z926 20) 27),(R Z7739 u28 28),(R u27 (R u20 Z926 20) 27),(R u27 (R u20 Z926 20) 27)⟩,(R Z2131 u107 107),Z3353,Z6020⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6444,(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R Z1233 u84 84) u120 120),Z2429,Z3775⟩,⟨⟨(R u76 Z481 76),(R Z6844 u28 28),(R u76 Z481 76),(R u76 Z481 76)⟩,(R u1 Z1669 1),(R u20 Z2676 20),(R (R Z5039 u56 56) u120 120)⟩,⟨⟨(R u7 Z714 7),Z7490,(R u7 Z714 7),(R u7 Z714 7)⟩,(R u53 Z1888 53),Z3104,Z5696⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z7765 u28 28),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,Z2183,Z3415,Z6100⟩⟩,⟨⟨⟨(R u71 Z320 71),Z6532,(R u71 Z320 71),(R u71 Z320 71)⟩,(R (R (R Z1469 u25 25) u30 30) u61 61),Z2501,Z3854⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z6879,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,Z1746,(R u53 Z2731 53),Z5286⟩,⟨⟨(R Z780 u12 12),Z7536,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u71 Z2013 71),(R u126 Z3195 126),(R (R (R (R Z5750 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨(R Z1098 u30 30),Z7843,(R Z1098 u30 30),(R Z1098 u30 30)⟩,Z2256,Z3534,Z6200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6304 u80 80),(R u65 Z32 65),(R u65 Z32 65)⟩,(R u7 Z1135 7),Z2332,Z3620⟩,⟨⟨(R u71 Z364 71),Z6692,(R u71 Z364 71),(R u71 Z364 71)⟩,(R u27 Z1554 27),(R Z2582 u58 58),Z3885⟩,⟨⟨(R Z646 u69 69),(R Z7132 u28 28),(R Z646 u69 69),(R Z646 u69 69)⟩,Z1830,(R (R Z2876 u120 120) u127 127),Z5559⟩,⟨⟨(R u26 (R u20 Z875 20) 26),(R Z7647 u28 28),(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,(R (R Z2082 u102 102) u120 120),Z3319,Z5956⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6392,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u71 Z1172 71),(R u126 Z2377 126),Z3715⟩,⟨⟨(R u65 Z428 65),Z6804,(R u65 Z428 65),(R u65 Z428 65)⟩,(R (R (R Z1629 u28 28) u30 30) u64 64),(R u99 Z2647 99),Z4992⟩,⟨⟨Z695,Z7390,Z695,Z695⟩,(R u99 Z1852 99),(R u121 Z2962 121),(R (R Z5656 u38 38) u102 102)⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z7745 u28 28),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,Z2149,Z3373,Z6036⟩⟩,⟨⟨⟨Z247,Z6460,Z247,Z247⟩,(R (R Z1282 u90 90) u91 91),(R Z2451 u127 127),Z3789⟩,⟨⟨(R u43 (R u27 Z512 27) 43),Z6854,(R u43 (R u27 Z512 27) 43),(R u43 (R u27 Z512 27) 43)⟩,(R u99 (R u65 Z1700 65) 99),(R Z2687 u56 56),Z5222⟩,⟨⟨(R u7 Z722 7),Z7510,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R (R Z1922 u69 69) u102 102) u117 117),Z3115,(R (R Z5710 u38 38) u102 102)⟩,⟨⟨Z1051,Z7788,Z1051,Z1051⟩,Z2188,Z3445,Z6120⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6568 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1476,(R Z2505 u80 80),Z3861⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z6944 u80 80),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,Z1758,(R (R u53 Z2740 53) u61 61),(R (R Z5295 u56 56) u120 120)⟩,⟨⟨(R Z784 u12 12),Z7564,(R Z784 u12 12),(R Z784 u12 12)⟩,(R u99 (R u71 Z2021 71) 99),(R u126 Z3201 126),(R (R Z5771 u56 56) u120 120)⟩,⟨⟨Z1106,Z7852,Z1106,Z1106⟩,(R u76 Z2281 76),Z3566,Z6220⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6328 u80 80),(R u1 Z36 1),(R u1 Z36 1)⟩,(R u7 Z1143 7),Z2344,Z3661⟩,⟨⟨(R Z386 u80 80),Z6712,(R Z386 u80 80),(R Z386 u80 80)⟩,(R u63 (R u27 Z1560 27) 63),Z2605,Z4930⟩,⟨⟨(R Z651 u69 69),(R Z7249 u28 28),(R Z651 u69 69),(R Z651 u69 69)⟩,Z1834,(R u121 Z2949 121),(R (R Z5587 u38 38) u102 102)⟩,⟨⟨Z909,(R Z7692 u28 28),Z909,Z909⟩,(R u57 (R u43 Z2095 43) 57),Z3326,Z5976⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6410 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u20 Z1187 20),(R u126 Z2390 126),Z3722⟩,⟨⟨(R u26 Z446 26),Z6816,(R u26 Z446 26),(R u26 Z446 26)⟩,Z1654,(R u99 Z2656 99),(R (R (R (R Z5009 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨(R Z701 u80 80),(R (R Z7445 u28 28) u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,Z1857,(R u126 (R u121 Z2996 121) 126),Z5665⟩,⟨⟨(R u20 Z974 20),(R Z7755 u28 28),(R u20 Z974 20),(R u20 Z974 20)⟩,(R Z2159 u58 58),Z3380,Z6052⟩⟩,⟨⟨⟨Z287,Z6488,Z287,Z287⟩,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2459,Z3806⟩,⟨⟨(R u76 Z575 76),Z6860,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1712,Z2706,(R (R Z5258 u38 38) u102 102)⟩,⟨⟨(R u71 Z745 71),Z7520,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1986 7),Z3119,(R (R Z5726 u38 38) u102 102)⟩,⟨⟨(R (R Z1073 u69 69) u117 117),Z7806,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,Z2242,Z3471,Z6148⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6588,(R u7 Z335 7),(R u7 Z335 7)⟩,Z1490,(R u57 (R u53 Z2512 53) 57),Z3866⟩,⟨⟨Z609,Z6990,Z609,Z609⟩,Z1762,(R u62 (R u53 Z2777 53) 62),(R (R Z5510 u38 38) u102 102)⟩,⟨⟨(R u65 Z840 65),Z7586,(R u65 Z840 65),(R u65 Z840 65)⟩,(R Z2052 u38 38),(R u126 Z3208 126),(R (R Z5780 u56 56) u120 120)⟩,⟨Z1116,Z2285,Z3572,Z6240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6260,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1124,Z2295,Z3591⟩,⟨⟨(R u7 Z340 7),Z6656,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u126 Z1530 126),(R u121 Z2547 121),Z3876⟩,⟨⟨(R Z623 u5 5),Z7036,(R Z623 u5 5),(R Z623 u5 5)⟩,(R (R u99 (R Z1813 u67 67) 99) u107 107),Z2825,Z5524⟩,⟨⟨(R u65 Z851 65),(R Z7593 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2061,(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),(R (R Z5835 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z6352,(R u1 Z41 1),(R u1 Z41 1)⟩,(R u71 Z1158 71),(R u62 Z2351 62),Z3690⟩,⟨⟨(R u1 Z398 1),Z6774,(R u1 Z398 1),(R u1 Z398 1)⟩,(R (R Z1602 u91 91) u127 127),Z2612,Z4971⟩,⟨⟨Z657,(R Z7322 u28 28),Z657,Z657⟩,(R u99 Z1845 99),(R u121 Z2955 121),Z5625⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z7736 u28 28),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,(R u121 Z2119 121),Z3341,Z5996⟩⟩,⟨⟨⟨(R u20 Z157 20),Z6432,(R u20 Z157 20),(R u20 Z157 20)⟩,(R Z1229 u84 84),(R u43 Z2406 43),Z3756⟩,⟨⟨Z473,(R Z6840 u28 28),Z473,Z473⟩,Z1659,Z2668,Z5019⟩,⟨⟨(R u7 Z707 7),(R Z7458 u80 80),(R u7 Z707 7),(R u7 Z707 7)⟩,Z1870,(R (R (R (R Z3093 u28 28) u58 58) u59 59) u64 64),(R (R Z5690 u56 56) u120 120)⟩,⟨⟨(R u20 Z983 20),(R Z7762 u28 28),(R u20 Z983 20),(R u20 Z983 20)⟩,Z2171,Z3388,Z6080⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6520,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R (R Z1442 u84 84) u90 90) u91 91),(R Z2480 u64 64),Z3835⟩,⟨⟨(R u76 Z587 76),Z6875,(R u76 Z587 76),(R u76 Z587 76)⟩,(R Z1738 u38 38),(R u53 Z2723 53),(R (R Z5266 u38 38) u102 102)⟩,⟨⟨(R Z754 u80 80),(R Z7529 u28 28),(R Z754 u80 80),(R Z754 u80 80)⟩,(R u71 Z2007 71),(R u126 (R u121 Z3157 121) 126),(R (R (R (R Z5740 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨Z1079,Z7813,Z1079,Z1079⟩,(R u43 Z2248 43),Z3521,Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6292,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1128,(R Z2316 u61 61),Z3615⟩,⟨⟨(R u7 Z344 7),Z6672,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u126 Z1542 126),Z2570,Z3881⟩,⟨⟨Z632,(R Z7097 u28 28),Z632,Z632⟩,(R (R u99 (R Z1817 u67 67) 99) u107 107),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R (R Z5539 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨Z859,Z7603,Z859,Z859⟩,(R (R Z2079 u102 102) u120 120),(R u126 Z3306 126),(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z6368,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u71 Z1167 71),(R u62 Z2364 62),Z3708⟩,⟨⟨(R u65 Z422 65),Z6795,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1606,(R u99 Z2642 99),Z4986⟩,⟨⟨Z683,Z7367,Z683,Z683⟩,(R u99 Z1849 99),(R u121 Z2959 121),(R (R Z5644 u56 56) u120 120)⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R Z7742 u28 28),(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,Z2136,Z3355,Z6024⟩⟩,⟨⟨⟨(R u76 Z182 76),Z6448,(R u76 Z182 76),(R u76 Z182 76)⟩,(R (R Z1234 u84 84) u120 120),(R (R Z2448 u107 107) u127 127),Z3776⟩,⟨⟨Z484,(R Z6845 u28 28),Z484,Z484⟩,(R u99 (R u65 Z1689 65) 99),(R u20 Z2681 20),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z7491 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R Z1893 u5 5) u38 38),Z3105,(R (R Z5699 u56 56) u120 120)⟩,⟨⟨Z1023,(R Z7766 u28 28),Z1023,Z1023⟩,Z2185,Z3417,Z6104⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6536 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R (R (R Z1470 u25 25) u30 30) u61 61),(R Z2502 u80 80),Z3858⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z6881,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,Z1752,(R u53 Z2732 53),(R (R Z5289 u56 56) u120 120)⟩,⟨⟨(R Z781 u12 12),Z7537,(R Z781 u12 12),(R Z781 u12 12)⟩,(R u99 (R u71 Z2016 71) 99),(R u126 Z3197 126),Z5762⟩,⟨⟨(R Z1101 u30 30),Z7844,(R Z1101 u30 30),(R Z1101 u30 30)⟩,Z2259,Z3550,Z6204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z6308 u80 80),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u7 Z1137 7),Z2334,Z3633⟩,⟨⟨(R u71 Z366 71),Z6700,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u63 Z1557 63),(R Z2584 u58 58),Z3886⟩,⟨⟨(R Z647 u69 69),(R Z7135 u28 28),(R Z647 u69 69),(R Z647 u69 69)⟩,Z1831,(R (R Z2877 u117 117) u127 127),(R (R Z5563 u56 56) u120 120)⟩,⟨⟨(R u26 (R u20 Z879 20) 26),(R Z7650 u28 28),(R u26 (R u20 Z879 20) 26),(R u26 (R u20 Z879 20) 26)⟩,Z2083,Z3320,Z5964⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6400,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u71 Z1174 71),(R u126 Z2380 126),Z3716⟩,⟨⟨(R u65 Z430 65),Z6807,(R u65 Z430 65),(R u65 Z430 65)⟩,(R (R (R Z1632 u28 28) u30 30) u64 64),(R u99 Z2649 99),(R (R Z5002 u38 38) u102 102)⟩,⟨⟨Z696,(R Z7402 u80 80),Z696,Z696⟩,(R u99 Z1853 99),(R u121 Z2963 121),(R (R Z5657 u38 38) u102 102)⟩,⟨⟨(R (R Z969 u67 67) u91 91),(R Z7746 u28 28),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,Z2151,Z3375,Z6040⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6472,(R Z268 u5 5),(R Z268 u5 5)⟩,(R (R (R (R u26 (R Z1310 u25 25) 26) u28 28) u30 30) u58 58),(R (R Z2452 u107 107) u127 127),Z3795⟩,⟨⟨(R u76 Z520 76),Z6857,(R u76 Z520 76),(R u76 Z520 76)⟩,(R u99 (R u65 Z1701 65) 99),Z2694,(R (R Z5236 u38 38) u102 102)⟩,⟨⟨(R u7 Z723 7),(R Z7512 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1923 u69 69) u117 117),Z3116,(R (R (R (R Z5714 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨Z1054,Z7791,Z1054,Z1054⟩,(R u43 Z2196 43),Z3452,Z6124⟩⟩,⟨⟨⟨(R u71 Z332 71),Z6572,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1484,(R Z2506 u80 80),Z3862⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z6957,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,(R Z1759 u102 102),(R (R u53 Z2741 53) u61 61),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨Z811,(R Z7568 u28 28),Z811,Z811⟩,(R u99 (R u71 Z2022 71) 99),(R u126 Z3202 126),Z5772⟩,⟨Z1108,Z2282,Z3568,Z6224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6332 u80 80),(R u1 Z37 1),(R u1 Z37 1)⟩,(R u7 Z1145 7),Z2345,Z3663⟩,⟨⟨Z387,(R Z6721 u28 28),Z387,Z387⟩,(R u63 (R u27 Z1566 27) 63),Z2607,Z4931⟩,⟨⟨Z652,(R Z7252 u28 28),Z652,Z652⟩,Z1835,(R u121 Z2950 121),(R (R Z5598 u38 38) u102 102)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z7693 u28 28),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,(R u57 (R u43 Z2097 43) 57),Z3327,Z5980⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6412 u28 28),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u20 Z1193 20),(R u126 Z2393 126),Z3733⟩,⟨⟨(R u26 Z459 26),(R Z6829 u28 28),(R u26 Z459 26),(R u26 Z459 26)⟩,(R Z1655 u80 80),(R u99 Z2658 99),Z5014⟩,⟨⟨(R Z702 u80 80),(R (R Z7448 u28 28) u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,Z1859,(R u126 (R u121 Z2997 121) 126),Z5666⟩,⟨⟨(R u20 Z976 20),(R Z7757 u28 28),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2161 u58 58),Z3382,Z6056⟩⟩,⟨⟨⟨Z290,Z6492,Z290,Z290⟩,(R u27 Z1358 27),Z2461,Z3809⟩,⟨⟨(R u76 Z576 76),Z6861,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1726,(R (R Z2715 u84 84) u120 120),(R (R Z5260 u38 38) u102 102)⟩,⟨⟨(R u71 Z746 71),(R Z7522 u28 28),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1987 7),Z3120,(R (R (R (R Z5729 u38 38) u56 56) u102 102) u120 120)⟩,⟨⟨(R (R Z1074 u69 69) u117 117),Z7808,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,(R u43 Z2243 43),Z3472,Z6168⟩⟩,⟨⟨⟨(R u7 Z336 7),Z6592,(R u7 Z336 7),(R u7 Z336 7)⟩,Z1495,(R u57 (R u53 Z2518 53) 57),Z3868⟩,⟨⟨Z615,(R Z6992 u28 28),Z615,Z615⟩,(R Z1763 u102 102),(R u62 (R u53 Z2781 53) 62),Z5513⟩,⟨⟨(R u65 Z843 65),(R Z7588 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2053 u38 38) u56 56),(R u126 Z3209 126),(R (R Z5786 u56 56) u120 120)⟩,⟨Z1118,(R u76 Z2286 76),Z3574,Z6244⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21921 ok21921)
