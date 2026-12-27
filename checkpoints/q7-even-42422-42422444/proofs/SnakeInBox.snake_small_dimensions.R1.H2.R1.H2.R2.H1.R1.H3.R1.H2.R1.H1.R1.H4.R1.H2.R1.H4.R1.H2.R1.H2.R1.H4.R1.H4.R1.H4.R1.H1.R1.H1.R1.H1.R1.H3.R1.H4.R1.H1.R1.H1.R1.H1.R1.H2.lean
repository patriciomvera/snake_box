import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s15735 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080973869248479290) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 62125695672361) (lf 15101321435) (lf 954873081494143048)) (node (node (lf 1302667) (lf 108860778528776) (lf 1302667) (lf 1302667)) (lf 106115691389105) (lf 1117024664420122824) (lf 125351036928028)) (node (node (lf 50031738724379) (lf 6051252716781923729434) (lf 50031738724379) (lf 50031738724379)) (lf 14564270277) (lf 25233924214) (lf 7114014760)) (node (node (lf 55528088969221) (lf 118760007204926) (lf 55528088969221) (lf 55528088969221)) (lf 103367511432038939215151126) (lf 3457383) (lf 112155286782004))) (node (node (node (lf 10000343173) (lf 9150593976835685220424) (lf 10000343173) (lf 10000343173)) (lf 3959857203) (lf 123709890961569) (lf 7113867292)) (node (node (lf 11879456909) (lf 7305604284502109274124) (lf 11879456909) (lf 11879456909)) (lf 14161633475) (lf 16175194319) (lf 954875276826345500)) (node (node (lf 6375612447) (lf 7305766425083811184672) (lf 6375612447) (lf 6375612447)) (lf 182524098150412) (lf 3449251) (lf 136347495776296)) (node (lf 1035927981531652230) (lf 53332287348821) (lf 3449251) (lf 1008916274136809524))) (node (node (node (lf 1630343) (lf 5682227753418909384712) (lf 1630343) (lf 1630343)) (lf 7010591510958326464662) (lf 195719848542276) (lf 100059182432284)) (node (node (lf 46732801187861) (lf 12349177868) (lf 46732801187861) (lf 46732801187861)) (lf 117111478853765) (lf 1666396739890462770) (lf 1035947767908483100)) (node (node (lf 1318945) (lf 8191246171619522560036) (lf 1318945) (lf 1318945)) (lf 14966972615) (lf 3195179) (lf 8412535047308448284716)) (node (lf 26941055131685) (lf 14564384969) (lf 9328607260) (lf 1080980466318344244))) (node (node (node (lf 1155085) (lf 87970057289736) (lf 1155085) (lf 1155085)) (lf 532533) (lf 16577781927) (lf 918834384642424860)) (node (node (lf 14563942551) (lf 87970862596116) (lf 14563942551) (lf 14563942551)) (lf 127008023060679) (lf 8121147495) (lf 109955995041832)) (node (node (lf 2885984291) (lf 828759099868315690) (lf 2885984291) (lf 2885984291)) (lf 14698569875) (lf 3391835) (lf 8486511174787770613804)) (node (lf 3154468903) (lf 999920078253867210) (lf 105562444922932) (lf 963870381587251254)))) (node (node (node (node (lf 1597573) (lf 1008923970718318650) (lf 1597573) (lf 1597573)) (lf 91882494649641645491191824) (lf 14967070935) (lf 1117010364661170262)) (node (node (lf 1433759) (lf 6124985642184786214924) (lf 1433759) (lf 1433759)) (lf 869299194036617376) (lf 136355549855944) (lf 136347495383068)) (node (node (lf 981871590588432522) (lf 7453205266386399789082) (lf 981871590588432522) (lf 981871590588432522)) (lf 1663051) (lf 1121531563521802424) (lf 1117002666804314152)) (node (node (lf 125905692565637) (lf 122058944790596) (lf 125905692565637) (lf 125905692565637)) (lf 122610110881943) (lf 3457387) (lf 123151745237044))) (node (node (node (lf 11074117765) (lf 9150621000632472748108) (lf 11074117765) (lf 11074117765)) (lf 100067571941522) (lf 123709958062240) (lf 94561892663324)) (node (node (lf 1543675923) (lf 6125039685380314759180) (lf 1543675923) (lf 1543675923)) (lf 55530505150531) (lf 1080995317645164718) (lf 1026932871938015260)) (node (node (lf 6375858207) (lf 118757993938976) (lf 6375858207) (lf 6375858207)) (lf 112713499443340) (lf 3211529) (lf 900814488306352172)) (node (lf 26940786663433) (lf 66526963769431) (lf 3219847) (lf 1117002666804314164))) (node (node (node (lf 9740061023700435124228) (lf 7305577260705321746440) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 9076653868811560468630) (lf 125909316706469) (lf 112155286732828)) (node (node (lf 116558232961156) (lf 6051225691885624573972) (lf 116558232961156) (lf 116558232961156)) (lf 125907840311429) (lf 2007219) (lf 1080987063388209180)) (node (node (lf 10625612834976808796176) (lf 7305703377987562766374) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 1728595) (lf 3359031) (lf 1008900880973905964)) (node (lf 3020201997) (lf 14564368585) (lf 7113768971) (lf 1080981565829988404))) (node (node (node (lf 112711552868493) (lf 828753600028393480) (lf 112711552868493) (lf 112711552868493)) (lf 434205) (lf 131407143297191) (lf 1008906378532012060)) (node (node (lf 12416360585) (lf 7305604289999667413014) (lf 12416360585) (lf 12416360585)) (lf 8486466154191170060422) (lf 7986798647) (lf 119852807651368)) (node (node (lf 15235063971) (lf 972878686393663536) (lf 15235063971) (lf 15235063971)) (lf 1531272257522401300) (lf 3318163) (lf 900819985864507444)) (node (lf 7449600047) (lf 999919527894007962) (lf 119856096297012) (lf 7896161326730020814902)))) (node (node (node (node (lf 1335443) (lf 1117019159478976570) (lf 1335443) (lf 1335443)) (lf 106114751766673) (lf 14967038111) (lf 100059182333980)) (node (node (lf 1187857) (lf 81373255860236) (lf 1187857) (lf 1187857)) (lf 106115221553312) (lf 1630363545429098538) (lf 954873077803057180)) (node (node (lf 15944730714125) (lf 108861986488346) (lf 15944730714125) (lf 15944730714125)) (lf 8043708269824413548682) (lf 16040845503) (lf 1117009263874179112)) (node (node (lf 1026915284114751620) (lf 122059079008326) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 122609976533143) (lf 3441009) (lf 131948912001076))) (node (node (node (lf 13221798021) (lf 9150566962934502342742) (lf 13221798021) (lf 13221798021)) (lf 11437512784544503578646) (lf 7181492323) (lf 954857684640038940)) (node (node (lf 12013707411) (lf 87970325725196) (lf 12013707411) (lf 12013707411)) (lf 55531042086981) (lf 24696987696) (lf 1117004865827602460)) (node (node (lf 14966595743) (lf 7969741127546529169444) (lf 14966595743) (lf 14966595743)) (lf 1695823) (lf 3260687) (lf 981879282806980652)) (node (lf 1400875) (lf 66526426865737) (lf 94560953008135) (lf 1008918473160097844))) (node (node (node (lf 106507) (lf 7305586267904576503816) (lf 106507) (lf 106507)) (lf 16711688377) (lf 13208400242012121219110) (lf 123151745187868)) (node (node (lf 14429905047) (lf 7305604288900155785236) (lf 14429905047) (lf 14429905047)) (lf 8412634141899923931268) (lf 1859795) (lf 94561892663336)) (node (node (lf 15100813471) (lf 999900283486847014) (lf 15100813471) (lf 15100813471)) (lf 14430150867) (lf 3391821) (lf 7822320301741961707564)) (node (lf 792728653582860428) (lf 16711885001) (lf 9328558120) (lf 1117012562409111604))) (node (node (node (lf 7527046280383705464964) (lf 828759097586614280) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 12953575607) (lf 16711999717) (lf 1116992771199516700)) (node (node (lf 14564139169) (lf 6493992586751244533782) (lf 14564139169) (lf 14564139169)) (lf 48933166964805) (lf 2023655) (lf 131948911951912)) (node (node (lf 12013887651) (lf 999903583229689918) (lf 12013887651) (lf 12013887651)) (lf 119311307415701) (lf 3490145) (lf 981884780365135924)) (node (lf 16040468655) (lf 15101305045) (lf 9329000500) (lf 8486466144289054965814)))) (node (node (node (node (lf 872488965) (lf 9150539933640156676168) (lf 872488965) (lf 872488965)) (lf 864788446912544912) (lf 1585320401457315872) (lf 116553870016540)) (node (node (lf 3288473609) (lf 82472767504396) (lf 3288473609) (lf 3288473609)) (lf 15235326147) (lf 62129856929871) (lf 1035937872303685660)) (node (node (lf 1946329101) (lf 6494001599448057430048) (lf 1946329101) (lf 1946329101)) (lf 981897982089117834) (lf 15973728446) (lf 1117012562409111592)) (node (lf 127005875298467) (lf 9076770979996205891734) (lf 3391859) (lf 918844280247222324))) (node (node (node (lf 581639) (lf 1117010363385987158) (lf 581639) (lf 581639)) (lf 105015777091735) (lf 15504007363) (lf 1026915279751708700)) (node (node (lf 14161207443) (lf 828755799320117260) (lf 14161207443) (lf 14161207443)) (lf 125908377182403) (lf 974931) (lf 1035944469373550620)) (node (node (lf 12819095703) (lf 891813892295540772) (lf 12819095703) (lf 12819095703)) (lf 7449862223) (lf 3211553) (lf 1116987273641361452)) (node (lf 95669055742090) (lf 136903762043093) (lf 3489890315) (lf 963886874261880884))) (node (node (node (lf 1155211) (lf 6051252706886319079432) (lf 1155211) (lf 1155211)) (lf 532539) (lf 15504007335) (lf 131948911951900)) (node (node (lf 10134659209) (lf 6125039689778361270292) (lf 10134659209) (lf 10134659209)) (lf 1630279) (lf 2040053) (lf 1116987273641295912)) (node (node (lf 15101075617) (lf 107763280150566) (lf 15101075617) (lf 15101075617)) (lf 14698602707) (lf 3473749) (lf 8265096202707324796972)) (node (lf 96768634421388) (lf 1558297154224275482) (lf 100064886702132) (lf 1117018059967332404))) (node (node (node (lf 1187979) (lf 12349145096) (lf 1187979) (lf 1187979)) (lf 12819292319) (lf 16712081637) (lf 116553870163996)) (node (node (lf 972878685320429716) (lf 999900282413105174) (lf 972878685320429716) (lf 972878685320429716)) (lf 1477229061188665412) (lf 16577781943) (lf 1026920777309929512)) (node (node (lf 55528088969251) (lf 14497022040) (lf 55528088969251) (lf 55528088969251)) (lf 9002984002601856041108) (lf 3424613) (lf 1080963973643681844)) (node (lf 12819226791) (lf 1826911) (lf 105562444922938) (lf 9150593966940080570422))))) (node (node (node (node (node (lf 1138821) (lf 1117002666804314170) (lf 1138821) (lf 1138821)) (lf 62125695639569) (lf 15101321431) (lf 1117002668079775816)) (node (node (lf 1433739) (lf 118756383326216) (lf 1433739) (lf 1433739)) (lf 106115691389089) (lf 136355549855972) (lf 126450682773532)) (node (node (lf 86871821664394) (lf 6125039693076896153626) (lf 86871821664394) (lf 86871821664394)) (lf 13490495625) (lf 206716307161176) (lf 131948912001064)) (node (node (lf 55528894341157) (lf 7453376426261984362564) (lf 55528894341157) (lf 55528894341157)) (lf 122610110882003) (lf 3359083) (lf 116553870164020))) (node (node (node (lf 11074084997) (lf 1117002666804592712) (lf 11074084997) (lf 11074084997)) (lf 3959873587) (lf 123709958095064) (lf 136347495235612)) (node (node (lf 11879456905) (lf 7453178237092054122508) (lf 11879456905) (lf 11879456905)) (lf 15235375299) (lf 16175194287) (lf 963882476215304220)) (node (node (lf 2080595991) (lf 7305793446681575456800) (lf 2080595991) (lf 2080595991)) (lf 121509793849485) (lf 3482023) (lf 819749693805723692)) (node (lf 8486322024707295297670) (lf 48934106603593) (lf 3473785) (lf 1026930672914726964))) (node (node (node (lf 1122313) (lf 5903588682303826657288) (lf 1122313) (lf 1122313)) (lf 9076653869361651925142) (lf 195719848542244) (lf 3892740124)) (node (node (lf 46732801122309) (lf 7305793435686459179020) (lf 46732801122309) (lf 46732801122309)) (lf 125907571875973) (lf 2023669) (lf 1117012562409111580)) (node (node (lf 53328528793629) (lf 118758262374436) (lf 53328528793629) (lf 53328528793629)) (lf 16040714439) (lf 3178801) (lf 9150404810258172526636)) (node (lf 26941055131661) (lf 16711885015) (lf 109960491499548) (lf 1117009263874179124))) (node (node (node (lf 42334217805837) (lf 828752500516749320) (lf 42334217805837) (lf 42334217805837)) (lf 532525) (lf 15503777959) (lf 954863182198259740)) (node (node (lf 12416376969) (lf 12349243412) (lf 12416376969) (lf 12416376969)) (lf 127008023044291) (lf 8121147479) (lf 112155286732840)) (node (node (lf 11208532131) (lf 999900283755282474) (lf 11208532131) (lf 11208532131)) (lf 8043744303020015894674) (lf 3440987) (lf 9150593961442522431532)) (node (lf 7449468971) (lf 999920078253867162) (lf 112155286732811) (lf 1116992771199549494)))) (node (node (node (node (lf 1204363) (lf 1035945568885194810) (lf 1204363) (lf 1204363)) (lf 106114751783085) (lf 14967070927) (lf 1117019160754192486)) (node (node (lf 1695903) (lf 828743704692031500) (lf 1695903) (lf 1695903)) (lf 106115624272048) (lf 136355549839560) (lf 900825483422728220)) (node (node (lf 18143888236565) (lf 87971265249306) (lf 18143888236565) (lf 18143888236565)) (lf 58829979623499) (lf 1999068) (lf 1117004865827602472)) (node (node (lf 94569074278532) (lf 111063962566726) (lf 94569074278532) (lf 94569074278532)) (lf 135804250415303) (lf 3285391) (lf 125351036928052))) (node (node (node (lf 13221601413) (lf 8265105231896812109908) (lf 13221601413) (lf 13221601413)) (lf 34638307581975) (lf 123709823844512) (lf 864785690750451740)) (node (node (lf 1812127763) (lf 828750301761896460) (lf 1812127763) (lf 1812127763)) (lf 46734412161093) (lf 1974385) (lf 1035940071326973980)) (node (node (lf 10805829787) (lf 828753601907441700) (lf 10805829787) (lf 10805829787)) (lf 120960038027404) (lf 3195149) (lf 918828887084269612)) (node (lf 26940786647049) (lf 66526426882121) (lf 3416479) (lf 954875276826345524))) (node (node (node (lf 9731907717) (lf 5682272789415183171592) (lf 9731907717) (lf 9731907717)) (lf 12953526455) (lf 15369543845) (lf 116553870114844)) (node (node (lf 1237015) (lf 6125012668180596998164) (lf 1237015) (lf 1237015)) (lf 125908377182341) (lf 2023651) (lf 136347495776284)) (node (node (lf 10625756950164884652048) (lf 7969786164642314584102) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 5839167571) (lf 3408201) (lf 1080958476085575724)) (node (lf 97318390292645) (lf 16711885013) (lf 136348770959388) (lf 1117010363385823284))) (node (node (node (lf 112711552835717) (lf 7305658325498614562824) (lf 112711552835717) (lf 112711552835717)) (lf 368669) (lf 135805189808295) (lf 1026920777309929500)) (node (node (lf 14563844233) (lf 7969687076654419230742) (lf 14563844233) (lf 14563844233)) (lf 8486466157489772093574) (lf 7986667575) (lf 123151745187880)) (node (node (lf 11476983971) (lf 7305793455477668479024) (lf 11476983971) (lf 11476983971)) (lf 121510330785989) (lf 3375457) (lf 918834384642424884)) (node (lf 11879702699) (lf 15101305051) (lf 125353654517812) (lf 8265096208204882935862)))) (node (node (node (node (lf 1597587) (lf 9150503904843137646664) (lf 1597587) (lf 1597587)) (lf 132504104607917) (lf 8265145767599913156766) (lf 3892641820)) (node (node (lf 1140957193) (lf 6051207673089068548108) (lf 1140957193) (lf 1140957193)) (lf 13356277955) (lf 1630361895557480490) (lf 963880277192015900)) (node (node (lf 18143888187405) (lf 6125057710773940551712) (lf 18143888187405) (lf 18143888187405)) (lf 927853687049044106) (lf 16510730462) (lf 1008923970718318632)) (node (node (lf 125355869642884) (lf 130855172161606) (lf 125355869642884) (lf 125355869642884)) (lf 9076798002144061571270) (lf 3457393) (lf 136347495383092))) (node (node (node (lf 73735) (lf 8486511197877514797142) (lf 73735) (lf 73735)) (lf 11437512780695877238806) (lf 15504023779) (lf 963864884028997660)) (node (node (lf 14161191059) (lf 828752500785184780) (lf 14161191059) (lf 14161191059)) (lf 125907571876035) (lf 16175194289) (lf 963886874261880860)) (node (node (lf 10671579287) (lf 828755800930730020) (lf 10671579287) (lf 10671579287)) (lf 6375989323) (lf 3293455) (lf 1008900880973856812)) (node (lf 90067113590792198824411146) (lf 66526963769417) (lf 94560953008139) (lf 1026932871938015284))) (node (node (node (lf 221195) (lf 82472499068936) (lf 221195) (lf 221195)) (lf 136352328261814) (lf 13208400238163494748198) (lf 125351036878876)) (node (node (lf 118209782145171) (lf 7453178241490100633620) (lf 118209782145171) (lf 118209782145171)) (lf 8412670170696942895236) (lf 1859763) (lf 864785690750451752)) (node (node (lf 123708011454623) (lf 7305766428382346068006) (lf 123708011454623) (lf 123708011454623)) (lf 14698586323) (lf 3457357) (lf 8265042159511796252716)) (node (lf 96768634470564) (lf 9150593986187843240136) (lf 136348770959400) (lf 1035951066443415604))) (node (node (node (lf 918828891648401546) (lf 7305703361494888349704) (lf 918828891648401546) (lf 918828891648401546)) (lf 12953575599) (lf 15504023753) (lf 105557411708956)) (node (node (lf 14564139145) (lf 6494019608349008805910) (lf 14564139145) (lf 14564139145)) (lf 40136939708425) (lf 2023639) (lf 136347495333928)) (node (node (lf 15235113123) (lf 13154844740) (lf 15235113123) (lf 15235113123)) (lf 121510330671253) (lf 3514795) (lf 1008906378532012084)) (node (lf 11745452199) (lf 15101305037) (lf 131950724382772) (lf 9150548930943806783542)))) (node (node (node (node (lf 2483101701) (lf 8265105225299742343240) (lf 2483101701) (lf 2483101701)) (lf 1080961229026328720) (lf 193520556769312) (lf 117653515862044)) (node (node (lf 3288604689) (lf 6051225687487578062860) (lf 3288604689) (lf 3288604689)) (lf 13624729795) (lf 62129856929839) (lf 109958276907036)) (node (node (lf 1302559) (lf 7305658338692754096160) (lf 1302559) (lf 1302559)) (lf 42336231399437) (lf 3195139) (lf 123152416636968)) (node (lf 819750800901554310) (lf 9076798002144061472918) (lf 3375481) (lf 954873077803057204))) (node (node (node (lf 1122439) (lf 8486511200076538052698) (lf 1122439) (lf 1122439)) (lf 105015642841255) (lf 15504007331) (lf 1035922479140667420)) (node (node (lf 12013756563) (lf 7305676342096147333132) (lf 12013756563) (lf 12013756563)) (lf 117111747322053) (lf 974899) (lf 116555346771996)) (node (node (lf 14966579351) (lf 12349374500) (lf 14966579351) (lf 14966579351)) (lf 13893198023) (lf 3277089) (lf 819749694074175532)) (node (lf 94569476931722) (lf 14564384981) (lf 9328558108) (lf 1008922871206674484))) (node (node (node (lf 1269899) (lf 6125039683181291503624) (lf 1269899) (lf 1269899)) (lf 483381) (lf 16577847527) (lf 136347495333916)) (node (node (lf 12416376981) (lf 828750302298767380) (lf 12416376981) (lf 12416376981)) (lf 56630687899719) (lf 2007269) (lf 100059182432296)) (node (node (lf 123708011454609) (lf 108862791794726) (lf 123708011454609) (lf 123708011454609)) (lf 14430134467) (lf 3490133) (lf 9150539918246993887276)) (node (lf 3288719403) (lf 1558295504352788506) (lf 9060171828) (lf 1080990361923141684))) (node (node (node (lf 1302673) (lf 972878683709308936) (lf 1302673) (lf 1302673)) (lf 864796144030826654) (lf 16175112393) (lf 117653516009500)) (node (node (lf 972878684649324680) (lf 107762206408726) (lf 972878684649324680) (lf 972878684649324680)) (lf 1477229061188648968) (lf 16577650871) (lf 109955995090984)) (node (node (lf 29140078370853) (lf 14899675230) (lf 29140078370853) (lf 29140078370853)) (lf 9003002018649834291348) (lf 3457381) (lf 1116992771199516724)) (node (lf 16040452263) (lf 53332690034775) (lf 126450682773515) (lf 9150620988537844842550))))) (node (node (node (node (node (lf 1204357) (lf 963886874261880890) (lf 1204357) (lf 1204357)) (lf 91880723694654925561987088) (lf 15101321423) (lf 1117004867103031372)) (node (node (lf 1695883) (lf 122054918258696) (lf 1695883) (lf 1695883)) (lf 106115691323553) (lf 131956832239816) (lf 7114014748)) (node (node (lf 119857371897994) (lf 828750302701420570) (lf 119857371897994) (lf 119857371897994)) (lf 14564270217) (lf 25233924184) (lf 1026926274868150312)) (node (node (lf 88255274378863047984037892) (lf 108864805060676) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 119311441748167) (lf 3391851) (lf 117653516009524))) (node (node (node (lf 13221568645) (lf 9150539935839179931724) (lf 13221568645) (lf 13221568645)) (lf 12282388643) (lf 1013431976714764448) (lf 94561490010140)) (node (node (lf 11879587985) (lf 84671790792716) (lf 11879587985) (lf 11879587985)) (lf 8338874188302428700867) (lf 16040911055) (lf 981896874993221660)) (node (node (lf 6375596059) (lf 107762877497376) (lf 6375596059) (lf 6375596059)) (lf 121509793800333) (lf 3514795) (lf 94561892728876)) (node (lf 26940786663461) (lf 66526426882133) (lf 3506553) (lf 1035937872303685684))) (node (node (node (lf 40134925950981) (lf 5682263782215928414216) (lf 40134925950981) (lf 40134925950981)) (lf 9076626847213796245654) (lf 15369789637) (lf 105557411659804)) (node (node (lf 14295408787) (lf 108861046964236) (lf 14295408787) (lf 14295408787)) (lf 125908377247941) (lf 2007267) (lf 1035951066443415580)) (node (node (lf 53328528777233) (lf 7305676356389798494246) (lf 53328528777233) (lf 53328528777233)) (lf 16040845519) (lf 3211569) (lf 900814488306401324)) (node (lf 24741897609229) (lf 136904298930389) (lf 112159514787868) (lf 1008923970718318644))) (node (node (node (lf 80999653353768227677749252) (lf 7305649318299359805448) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 532509) (lf 131407143526599) (lf 963870381587218460)) (node (node (lf 14563860617) (lf 107762072190996) (lf 14563860617) (lf 14563860617)) (lf 7896134315035445444742) (lf 8121147447) (lf 116553870114856)) (node (node (lf 11476967587) (lf 108863060230186) (lf 11476967587) (lf 11476967587)) (lf 1531272257522516036) (lf 3473755) (lf 9150611975841031946284)) (node (lf 4228243495) (lf 999920078253801626) (lf 112159514787892) (lf 7896107283534492270646)))) (node (node (node (node (lf 1335435) (lf 1080981565829988410) (lf 1335435) (lf 1335435)) (lf 132503030849709) (lf 14967070879) (lf 94560953106460)) (node (node (lf 1695919) (lf 7305577262904345001996) (lf 1695919) (lf 1695919)) (lf 106115624272032) (lf 61030076604459) (lf 1116998268757737500)) (node (node (lf 18143888236557) (lf 7453232287984164061210) (lf 18143888236557) (lf 18143888236557)) (lf 58829979639883) (lf 16577847487) (lf 963886874261880872)) (node (node (lf 125355869642914) (lf 8781560015069509140550) (lf 125355869642914) (lf 125355869642914)) (lf 122609976631495) (lf 3309935) (lf 126450682773556))) (node (node (node (lf 11074183301) (lf 9150548947436481200212) (lf 11074183301) (lf 11074183301)) (lf 11437260579116744491030) (lf 6913040483) (lf 900814488306286620)) (node (node (lf 10134659219) (lf 7305631306099873546252) (lf 10134659219) (lf 10134659219)) (lf 55530505183301) (lf 24696987758) (lf 112157300195356)) (node (node (lf 10805829783) (lf 7305658340891777351716) (lf 10805829783) (lf 10805829783)) (lf 990904631520952460) (lf 3162383) (lf 954857684640104492)) (node (lf 1333091880732508196) (lf 53332287332425) (lf 3383707) (lf 963882476215304244))) (node (node (node (lf 13490069641) (lf 6272568599774962565128) (lf 13490069641) (lf 13490069641)) (lf 136902151184567) (lf 1099004218327990436) (lf 117653515960348)) (node (node (lf 10256632915856606773254) (lf 6493947549655459119124) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 8412670172896167502018) (lf 2023635) (lf 94561490010152)) (node (node (lf 10625756967207516225552) (lf 12349390886) (lf 10625756967207516225552) (lf 10625756967207516225552)) (lf 6107603027) (lf 3457353) (lf 8412580083304722071596)) (node (lf 97318390292621) (lf 15101272265) (lf 3489988615) (lf 1008926169741606964))) (node (node (node (lf 774698310208405636) (lf 91268592222216) (lf 774698310208405636) (lf 774698310208405636)) (lf 1564735) (lf 9076870067985174806694) (lf 1035927976698888220)) (node (node (lf 14564139157) (lf 7305631311597431685142) (lf 14564139157) (lf 14564139157)) (lf 8486466157489704943750) (lf 2040055) (lf 126450682724392)) (node (node (lf 12013854883) (lf 107763951239216) (lf 12013854883) (lf 12013854883)) (lf 117112149942421) (lf 3408225) (lf 954863182198259764)) (node (lf 11879702695) (lf 14832853205) (lf 126450682724363) (lf 9150539923744552026166)))) (node (node (node (node (lf 1597603) (lf 7896161336625625464904) (lf 1597603) (lf 1597603)) (lf 132503030833297) (lf 1843297) (lf 109955994943516)) (node (node (lf 2214731789) (lf 6272568601973985820684) (lf 2214731789) (lf 2214731789)) (lf 13624713411) (lf 1957999) (lf 981894675969933340)) (node (node (lf 2214830101) (lf 6493992592248802672672) (lf 2214830101) (lf 2214830101)) (lf 981897982156300426) (lf 16510730430) (lf 1117010363385823272)) (node (node (lf 56628540153895) (lf 122059347443786) (lf 56628540153895) (lf 56628540153895)) (lf 8191327264458147414166) (lf 3482023) (lf 1026926274868150324))) (node (node (node (lf 188423) (lf 9150593984532266614870) (lf 188423) (lf 188423)) (lf 11437512784544503480342) (lf 15369789635) (lf 981879282806915100)) (node (node (lf 10403111059) (lf 91268860657676) (lf 10403111059) (lf 10403111059)) (lf 117111747289283) (lf 16175186096) (lf 981901273039798300)) (node (node (lf 12819095707) (lf 828759099465662500) (lf 12819095707) (lf 12819095707)) (lf 7449731147) (lf 3277079) (lf 1035922479140732972)) (node (lf 96218878664867) (lf 123709622509781) (lf 3489890311) (lf 1035940071326974004))) (node (node (node (lf 352267) (lf 5903651732698609958920) (lf 352267) (lf 352267)) (lf 3959840795) (lf 16040911075) (lf 126450682724380)) (node (node (lf 118209782210711) (lf 84672327663636) (lf 118209782210711) (lf 118209782210711)) (lf 8412670172895966150788) (lf 1728691) (lf 918828887084204072)) (node (node (lf 12953329809) (lf 7305793449980110340134) (lf 12953329809) (lf 12953329809)) (lf 14295916739) (lf 3375445) (lf 9150485875051465343020)) (node (lf 96768634470540) (lf 52232909840411) (lf 94567328546860) (lf 1080987063388209204))) (node (node (node (lf 918828891447050372) (lf 96766150443016) (lf 918828891447050372) (lf 918828891447050372)) (lf 12953575583) (lf 16712081639) (lf 109955995090972)) (node (node (lf 828750302433935496) (lf 7305703369191469744150) (lf 828750302433935496) (lf 828750302433935496)) (lf 48933166964745) (lf 2023607) (lf 864791188308672552)) (node (node (lf 8338730055520019054755) (lf 13289062470) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 9003002018649834406084) (lf 3375461) (lf 1026920777309929524)) (node (lf 12819226795) (lf 14832804045) (lf 136348770959412) (lf 8265123229802647207990)))) (node (node (node (node (lf 4630585349) (lf 9150548940839411433544) (lf 4630585349) (lf 4630585349)) (lf 1080969475564880016) (lf 123710025212121) (lf 123151745089564)) (node (node (lf 9731940489) (lf 6125012663782550487052) (lf 9731940489) (lf 9731940489)) (lf 14161600707) (lf 13503521126143666798638) (lf 1080973869248479260)) (node (node (lf 2214846487) (lf 7305703374689027883040) (lf 2214846487) (lf 2214846487)) (lf 182524098199620) (lf 3285391) (lf 1117015860944044072)) (node (lf 1035923583015338118) (lf 9076798001593970114710) (lf 3408249) (lf 963880277192015924))) (node (node (node (lf 1237127) (lf 9150621011627589025888) (lf 1237127) (lf 1237127)) (lf 105015642841239) (lf 1035953273856082082) (lf 1080958476085461020)) (node (node (lf 14161240211) (lf 7453250294686092181516) (lf 14161240211) (lf 14161240211)) (lf 125907840344261) (lf 811091) (lf 1008923970718318620)) (node (node (lf 14966841503) (lf 107763145932836) (lf 14966841503) (lf 14966841503)) (lf 14966972619) (lf 3195173) (lf 7527091331768779194412)) (node (lf 95668988559498) (lf 123709622509769) (lf 9060171804) (lf 1026937269984591924))) (node (node (node (lf 1400971) (lf 6493974564656153624584) (lf 1400971) (lf 1400971)) (lf 483373) (lf 16040911047) (lf 100059450884124)) (node (node (lf 10805764233) (lf 7305631310497920057364) (lf 10805764233) (lf 10805764233)) (lf 118210990497987) (lf 2007253) (lf 3892740136)) (node (node (lf 1008911880453079184) (lf 8191246172719034187814) (lf 1008911880453079184) (lf 1008911880453079184)) (lf 14430134419) (lf 3359063) (lf 8486466138791496826924)) (node (lf 3288719399) (lf 122610379350227) (lf 3892740107) (lf 1117019159478976564))) (node (node (node (lf 1433745) (lf 104462731952136) (lf 1433745) (lf 1433745)) (lf 1581121) (lf 16711983305) (lf 119852807700508)) (node (node (lf 972878685320429704) (lf 108861718052886) (lf 972878685320429704) (lf 972878685320429704)) (lf 13490512069) (lf 2039929) (lf 117653516009512)) (node (node (lf 55528357437477) (lf 107764890763326) (lf 55528357437477) (lf 55528357437477)) (lf 52232641372183) (lf 3506533) (lf 105557411708980)) (node (lf 16040583343) (lf 53332690001951) (lf 136348770959418) (lf 918844280247222330))))) (node (node (node (node (node (lf 1335429) (lf 1008922871206674490) (lf 1335429) (lf 1335429)) (lf 91882494582086001678942224) (lf 15101321375) (lf 1117009265149542484)) (node (node (lf 1695879) (lf 6051198665889813790732) (lf 1695879) (lf 1695879)) (lf 106115288670369) (lf 136354878750920) (lf 131948912001052)) (node (node (lf 119857170497674) (lf 7305631313796454940698) (lf 119857170497674) (lf 119857170497674)) (lf 972888033719779464) (lf 16711884985) (lf 105560230330408)) (node (node (lf 125905692565667) (lf 118760409858116) (lf 125905692565667) (lf 125905692565667)) (lf 122610110881991) (lf 3441003) (lf 119852807700532))) (node (node (node (lf 10000375941) (lf 9150548943038434689100) (lf 10000375941) (lf 10000375941)) (lf 12282388627) (lf 123709958095008) (lf 819749693805658140)) (node (node (lf 792721505079361672) (lf 6051252709085342334988) (lf 792721505079361672) (lf 792721505079361672)) (lf 1613893) (lf 16040911023) (lf 1008918473160097820)) (node (node (lf 6375596055) (lf 108862389141536) (lf 6375596055) (lf 6375596055)) (lf 120960038027460) (lf 3178761) (lf 864785690750517292)) (node (lf 22542605918217) (lf 53332287348809) (lf 3187075) (lf 1080973869248479284))) (node (node (node (lf 40134926016521) (lf 5903624711100845686792) (lf 40134926016521) (lf 40134926016521)) (lf 9076653869361651826838) (lf 15369789605) (lf 109955995041820)) (node (node (lf 14295408773) (lf 118756651761676) (lf 14295408773) (lf 14295408773)) (lf 117111747289221) (lf 2007251) (lf 123152416636956)) (node (node (lf 53330676293661) (lf 828759099599880230) (lf 53330676293661) (lf 53330676293661)) (lf 1071978770998051014) (lf 3309873) (lf 918828887084318764)) (node (lf 26941055082509) (lf 15101272277) (lf 117653515763723) (lf 1035945568885194804))) (node (node (node (lf 95117487743109) (lf 90169080578056) (lf 95117487743109) (lf 95117487743109)) (lf 434221) (lf 127008828350631) (lf 981884780365135900)) (node (node (lf 14564139159) (lf 111060607123476) (lf 14564139159) (lf 14564139159)) (lf 8486430125394151096454) (lf 7986798679) (lf 117653515960360)) (node (node (lf 12013838499) (lf 8781541985277836836906) (lf 12013838499) (lf 12013838499)) (lf 1531272257522515988) (lf 3277151) (lf 100059450884148)) (node (lf 7449468967) (lf 990912328639266970) (lf 117657073008692) (lf 9150503894947532996662)))) (node (node (node (node (lf 1597579) (lf 1117010363385823290) (lf 1597579) (lf 1597579)) (lf 132504104607919) (lf 14967038159) (lf 3489988636)) (node (node (lf 7600842271574581133446) (lf 7453151215494289850380) (lf 7600842271574581133446) (lf 7600842271574581133446)) (lf 106115624206496) (lf 1630363545429098570) (lf 918844280247222300)) (node (node (lf 2214830107) (lf 999900282681540634) (lf 2214830107) (lf 2214830107)) (lf 113813212455107) (lf 16577716415) (lf 1008922871206674472)) (node (node (lf 125355399856260) (lf 118760544075846) (lf 125355399856260) (lf 125355399856260)) (lf 118211661586583) (lf 3408241) (lf 7114014772))) (node (node (node (lf 13221666949) (lf 9150593983432754987092) (lf 13221666949) (lf 13221666949)) (lf 11437512784544503578662) (lf 7181475939) (lf 918828887084204060)) (node (node (lf 10403094675) (lf 7453205258689818394636) (lf 10403094675) (lf 10403094675)) (lf 55531042054213) (lf 202317723713584) (lf 1080976068271767580)) (node (node (lf 12819112095) (lf 91270471270436) (lf 12819112095) (lf 12819112095)) (lf 120960037978252) (lf 3211535) (lf 963864884029063212)) (node (lf 1333091880732491784) (lf 66526963769429) (lf 2684583947) (lf 981896874993221684))) (node (node (node (lf 900799099506311300) (lf 6493929528659879837704) (lf 900799099506311300) (lf 900799099506311300)) (lf 16711622839) (lf 1892455) (lf 119852807651356)) (node (node (lf 14429642899) (lf 828747003763834900) (lf 14429642899) (lf 14429642899)) (lf 7822338331541218279556) (lf 2023603) (lf 819749693805658152)) (node (node (lf 12953329823) (lf 972878685722574886) (lf 12953329823) (lf 12953329823)) (lf 6107619411) (lf 3490121) (lf 7527172396562072010796)) (node (lf 97318390243469) (lf 16711950553) (lf 3489988619) (lf 1035947767908483124))) (node (node (node (lf 918813498284261508) (lf 7969741112153366380552) (lf 918813498284261508) (lf 918813498284261508)) (lf 35738356244535) (lf 16175128805) (lf 100062672109596)) (node (node (lf 14563942537) (lf 6272631657866327261206) (lf 14563942537) (lf 14563942537)) (lf 1646665) (lf 16712130775) (lf 7113965608)) (node (node (lf 15235080355) (lf 108863462883376) (lf 15235080355) (lf 15235080355)) (lf 121510599237829) (lf 3440993) (lf 963870381587218484)) (node (lf 12819243183) (lf 14832853197) (lf 126453166161972) (lf 8265105215404137693238)))) (node (node (node (node (lf 7158066364012550996100) (lf 8265096218100487585864) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 132504104607889) (lf 193520556818520) (lf 112155286634524)) (node (node (lf 2214731785) (lf 6493929530858903093260) (lf 2214731785) (lf 2214731785)) (lf 14161584323) (lf 62129856929895) (lf 1008916274136809500)) (node (node (lf 2214830093) (lf 7305649331493499338784) (lf 2214830093) (lf 2214830093)) (lf 981896882577490058) (lf 16510599358) (lf 1008926169741606952)) (node (lf 100617059360931) (lf 9076798002144061571222) (lf 3359091) (lf 1116998268757737524))) (node (node (node (lf 319495) (lf 9150621006130030886998) (lf 319495) (lf 319495)) (lf 105015777091751) (lf 15369789603) (lf 1008900880973791260)) (node (node (lf 12013723795) (lf 7969741114352389636108) (lf 12013723795) (lf 12013723795)) (lf 125907840311491) (lf 974947) (lf 1008922871206674460)) (node (node (lf 14966579355) (lf 7305703376888051138596) (lf 14966579355) (lf 14966579355)) (lf 6375989319) (lf 3178785) (lf 1080958476085526572)) (node (lf 783720904639398026) (lf 119311441764553) (lf 9060122652) (lf 1080976068271767604))) (node (node (node (lf 614411) (lf 84671522357256) (lf 614411) (lf 614411)) (lf 34638576050203) (lf 15504007367) (lf 7113965596)) (node (node (lf 7896026205551422750854) (lf 6051252713483388846100) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 8412670172896167501956) (lf 1108019663920054450) (lf 963864884028997672)) (node (node (lf 15100813457) (lf 7453367402570055188518) (lf 15100813457) (lf 15100813457)) (lf 14295916691) (lf 3391829) (lf 8486421102795223040044)) (node (lf 95119165653132) (lf 1558297154224275530) (lf 94567328596012) (lf 1117015860944044084))) (node (node (node (lf 81605370723245044590002182) (lf 7969786148149640167432) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 12819292335) (lf 16711999689) (lf 112155286781980)) (node (node (lf 972865490509791368) (lf 7969786155846221561878) (lf 972865490509791368) (lf 972865490509791368)) (lf 48933166948361) (lf 16577781975) (lf 1008906378532012072)) (node (node (lf 1351717) (lf 13557497930) (lf 1351717) (lf 1351717)) (lf 9003002018649834406036) (lf 3391845) (lf 1035927976698888244)) (node (lf 16040452267) (lf 1008927827197329612) (lf 1116992772475125814) (lf 8855446061760190873654)))) (node (node (node (node (lf 9463472261) (lf 9150566955237920948296) (lf 9463472261) (lf 9463472261)) (lf 3691421747) (lf 123710025179297) (lf 125351036780572)) (node (node (lf 10805715085) (lf 828747003226963980) (lf 10805715085) (lf 10805715085)) (lf 15235342531) (lf 16175194343) (lf 1117002666804314140)) (node (node (lf 4228128799) (lf 96767761055776) (lf 4228128799) (lf 4228128799)) (lf 182524098199564) (lf 3318163) (lf 1117018059967332392)) (node (lf 1035927981061849222) (lf 1777753) (lf 3424633) (lf 981894675969933364))) (node (node (node (lf 1368199) (lf 5460866824533992112136) (lf 1368199) (lf 1368199)) (lf 135802505322647) (lf 1876069) (lf 1116987273641295900)) (node (node (lf 1220629) (lf 828759097855049740) (lf 1220629) (lf 1220629)) (lf 125908377215173) (lf 679987) (lf 1117010363385823260)) (node (node (lf 8191210140627843104918) (lf 108862657576996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 16040714443) (lf 3457321) (lf 7896026213243641315372)) (node (lf 1417261) (lf 15101272279) (lf 3892543499) (lf 1035944469373550644))) (node (node (node (lf 1663115) (lf 7305631303900850290696) (lf 1663115) (lf 1663115)) (lf 483357) (lf 16040911015) (lf 900819985864507420)) (node (node (lf 12416458903) (lf 7453205263087864905748) (lf 12416458903) (lf 12416458903)) (lf 118211393167559) (lf 2023543) (lf 105557411659816)) (node (node (lf 1335331) (lf 118758396592166) (lf 1335331) (lf 1335331)) (lf 14698569923) (lf 3424599) (lf 8486484153190006341676)) (node (lf 7449485359) (lf 122610379350219) (lf 9328607284) (lf 954863182198292534))) (node (node (node (lf 1695889) (lf 107761266884616) (lf 1695889) (lf 1695889)) (lf 35738356162593) (lf 16712081609) (lf 123151745237020)) (node (node (lf 972878685320413320) (lf 111060741341206) (lf 972878685320413320) (lf 972878685320413320)) (lf 13490512009) (lf 206716307161176) (lf 126450682773544)) (node (node (lf 55528894308389) (lf 108864402407486) (lf 55528894308389) (lf 55528894308389)) (lf 103367511432038939215151174) (lf 3359079) (lf 109955995090996)) (node (lf 1450033) (lf 12913153249393756454942) (lf 918844284475113544) (lf 963880277192015930))))))
set_option maxRecDepth 524288 in
private def p15735 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x16c53bc35908120fa253aca6d04be096c2dd45d984b61762539c25b0be929b653685c08bf317e413085de914b044c08588a494e3020c03c821a94df13bc1e1850894db09a42ef4a6b83e605ac0ce4a6983da299a0b9c17102e6135a533c163033916b614985ac94cb015c199852c94c70294530c12f011d297e0528a5d8262023a52dc34305d5296609781ef050a09ea52bc42f13410f661a683d88977267c28044658a46168a11ac3430a2508b611684bb04690a7e1c3829f0a261194020448d891a127252ac1f90335294e0f7827a94a300c400b451f8872081627c84d683b7084403481d48367076c102851f0365293e1a082ea94830cec5204a4d826a07d413d4071814201c2525c52309610d9e1a583a106cd292612f8654948f0fc41ba4a4586b20f8a521c35306e9290614d804085af11042b98586859b0b3400482d6947f0fb41a982e6897b155c2bb8441097a0d9251ec34b0aae0d9251dc2bf14730d441bc4a3786a20b9a51ac2c5089928ce27d80d1048527461d289d0946315b420b4a2f89f603441dd8396945b16742814a2b89b6142a514c437086a005a513c35307c108561068214944b128c04745fb84260a3a2f6c5ed04b617ea511c2130969288602b8051063d287e27f859f0b0d28764f98a1b8ac6167c281452b80b2027c0474149800a062a032c1490a56019250cc02b00dd26ae18a8319052a26aa50bc01f00dd04ce09980b502052856279851494270f342144a1181460e6e012839a941f035c1c480fe8b4304ac081439185260e442d040bd8206041405e83e0932b265419b898a941b10f426b4a0b87ea282626e850a940f13d42894a058806108a14ec29f053a135a4f5c297059d274e2508512934b0d0417645ad85fa01022d5c4f30806145a2d4c1f11409169e18280f8825b00f40964539827a09ea15dc3b706a20aea295c52b0a7108fe11f823d09ad16861a082e48b2f0fd4173459582d2063a2c6c01505a1162e26c850a829714b40a5457984f607f4289429989e6144a14bc299052e135a123c4f30806144a120c241099e091a032c05100c9157e2d0855e8ae716842bc45518b561542296c5a70a5915c62b985708ab715cc2ad454f8ae6153a2c4c5950b1116062ca85808aa716542a9454d8b2a15322bdc5950af513062d684c08b0716b42c1457f8b5a15fa2b4c5690b19159e2c585668a77162c29d453d8b5214f2260c5970981237e0fa81bc915f00fc4f5437789de274a0dbc05d036d01d602c807480e30164038419b807e066a189c05f06250c5e02f8316833f00fc0cf419d807e06720d0c03f034106f602e81bc837301740dc41bb80ba06ea173c4dd06ed010602082e681af00f406b406f80b201ba036c05900d901ce02c8072889b136c226437b89ba0dea1bcc4dd06f10dd626e8374809f00ec027450989b21422081c05b0205041e02d810685d3010417442eb80820baa172c04105c9223e01189a4834700fc0d145418a820434085888e8a8322bc08888de8a3f147c2a042ed80820bb2502c4b30435280e0bf89a09403058c2ccc1fb007e1662096c12d011d27fe1708398934701744d149fd8076008c0274531868211b203bc53100ed27ee1e6842a8b33117c0ce431580be0c5210ac215011d0c6602f83188a5f0564147452d8a5a01da28dc5ab0b321302024c033034e006c0244001800201dc297851a93d301744f449f582ca27d24fcc16503a927de12d867493db01744f649f580ba072c0dd49f3869e0fec1ec49df807e277a4f8c34d06c906ce02a81b293df084c0c5468584b61a122a2c0590142073c2a249ed82d607cc0de49eb83da066a29fc5950a7d1496292855a93bf07b44ef49e38ade10622b0c5ab0ac1195e12f86568ddf10642b785028b3f16842cf45338a6601da2abc5ab0aad151e380825b0ddd14d604e85348a87096c314452b8b5214aa103c543040d1516014806c8a6b016400f806c8413082403b451f8b521512066c077019a14c2104c5330412147c2a3451d809201dc4f18526819b147429a80cc93d305940de452f8b5214ba0a5c5370295279e04d814900ee278c29b410580b604120c9c05d032526ce02f89b28b0b16ac2c2419383ea06e20c6c18d000e064a4f2c2050a8701dc2a189e38b4e14b24f0c03f03f2277e0b1819a8b2700fc0fc81630339148e291859293bb13fc290c59f0a42164425649db801200540c5410980b604224ecc49f0a29275e27d824b01a2089412149d5876626f215dc4dd05760fd41ba49d389ba0ee4284416d82da05bc26b49d186ce273e2ad85030a4b14942d249cd89c213fa4e5c169002d15262d6854893930d341b349c787de142a4e2c21f032a08ba4e1c4ed0a2915762d6855c937f26fc26b49c1842e083c04749bf8022004c21e41b783e606da4dec4ff082e15be2cf85a10add26ee1d189b986960d924dbc00500260b3a188c29b062126d61a0813b0722104a043c085010e005a0b4c16702d2135a4d9c33d063126c61f9832a935f132c2688396935b04c420949ab87e60cba4d4c4d909da14224d3c08902b9269601d80a3009d0e6e01d8303009d0c4602f833b06210e561cd84cd0729268e0fb81b893431404221899f8b3a15de2d58576933b0fcc28543db86160f6a4cdc3b30a0926661aa8357002d068e0b581f30345265e1fd834f07ad) (q (ReplayFast.packedGroup 6 0x26ca545c42f15152ce614982e8966f0c2c413463989ee135c21cc4390c710e061c0859a943b0ea450e45738ae6124259acadf165e104a599c577150512462178490966310c4274849708a306542284b2f93860d1456f42df881e0b7c1ca45658aca123a596c01506c50c76185831c95ab0a741764a1d89c628722efc4e115aa177a595ca1508261462594c35b0f2d2afe19e831495730a9c55a4a3386b6135a100c20108c9273619e8312906b0aac4dd482f89ca1dda416c3f9082d20ae24a8512903b092c5194231843e08c240dc12100c9154e1b2831d0aa6156240cc0d1157d205e0038015059d081626d843304091f5e2708431157227323ddc21f09ca08ba3c7c78f0f521f5c1d687c28f1f1eec3c783b30f351eee3d083b10f75205640b881d102a206240bc817103620b240bc82b105e0eac40b481b874a0ec440d482d90420e8c41a4819905a0e9c40c4b2787521e72518c9f307f628c2592c33d067e1912591c4e509c61dba590c34513592c7e1a88796963b01fc2094b1b886e05d258cc3450a292c5e04684128b3f0a5418945918b3e16424c4c35107720dd22b1c295062d157e1bf855f0ac522164c4899105e622123afc2670ebd1d861338760962b13e421d84d69627060c0bf86d896231344266819908d9267e4cf84fe961f0fb41a98375147e0a54586c02f05a12bee27b84d68c570c5418b833f1446259a25dc4bb152d15f61578a990ab7156c2be42638c56098a369c18302fe1b4a131cafb04c518ae13082690c552c2e01882d296072c0c2ac83648e5b1cb4135864a961309ac3204b078afe166a582c42d09c22682260c21f09d21302322c4ed0a2518ae133862a84c718941318644960715ec54b4b0189c2140257fcafd0c952aa624a84b480eb00a403a42a185422aa24b3c0150012259a57dc26515f52bf6133863095f709ac393496785460a544b34af9889a11ec1674af7805201ba4fbc24b05150cee27a851685370a6c19d83128d7b0e9435e45dd869a2b122dfc5dd04d2096c2df45dd8b72097c2ee479789e6135a346c38b04d227da2c3c68d0f2d15ce2c38573152d2bd60f581bc946315845184af386b6005a562c43109c22b12578c2a708991a3613482610d191e5e32d82650f2d20561d483b310292bbe1ae84d695db13b44e949d186962742575c009031d2ba619f84b495cf13c42414ae5855e26ea32bc6850cad274606089d095c70af422649d189c62742570c2c90efb0624226412b8256023a33fc2690cfd19ce339877c8f231e4412f865895bf13b428b481d875a0ebc1d0881c95bb2b6c134825b0cfd2b6e3c4825f0ca12b663c58ac984b609a433c478b8c96097c3c1468584d21a12339c26104d2096c33946538f16097c329477d8efa099412c86428f1f0eb41d787a88caf195c3c7477d8c8a097c3be4aa784b21dfa1c5c64704be1dfa14fc38b053d283e09d8a0e919f0d644674a9d814a2b22531c4dd1539175e0f78a6280db0284036445984a2175a055c4590155007e00f8aa695af094453744938862124a56ac5870b3f167c2804a1b82c6066a4cbc4e31436265a569c3b706e92b461388aaa959f0f041ca4acd83da0682565c011000a063a564c28702b92b1e0b1819e88cb12c42328504942f10245224a07805a032249bc09d142d24b61a983e28c7310ec00b461f88ba2ab20dbc16b036d183649681a9126d0736503827a8247048c0e6862502fe18e20e6c17b02fa194a091c60d0c3e060c30740ab89961314268816d03da0672036c1cd00a700ac036400180a602ac0918000958b2ae4280499d89b62672561c5570ada106a560c36f0a15259e0c5844c812b237c1474065812a01920f0c1e703c2259a49bc1a7126d2afe27d82488a9f153c17c4abd89c6140a55dc4ff157313042cd4ab789a2132c1cc454f8a9e169255ac48b09122ace219844c91430fd451b40198032147242ac2f512e9211e1798972908b2114483811111592116089810b1141149628285251375210e4f1850490830fb4285483f9082211c41f810d10892106420884302222152420c113021621024a4c213052124b649681ab129121de4a181a5034e21da2b5c1a9034e24d22aec4170aba15aa558c4fb05392abe26884d502e92ab61a18040955713d428a4aa98546135a553c09d009d2a9619f82a306252a8e2c4848e8acb16242b24aa182b203da54fc4f10a252a761a88a9b89f6135a54cc2af152f10bc22048cf81a213ec4678a90952b13d4138851695230d641f08a4107392a2e156844085af10bc16b848e8bbf125c218848e8baf0f2c28445d58baa177c2eb43818aba0e024ecc4f113b122e60e388b89133226418d88fa950b078429645d584ba1752540c3f31509236e0ac82908ab7156c1b248cf87820e5a445c8db119e043444545fd87d62a022ecc2510bfa2a2c2ec8a6c919b23340d288c88bb317642eac25b0ba917662ec8a8f152207fc2728a4b8a02292c2d14a9380b2000c02e800d031e075a548ca8d04b617ca547c05900ba0752546c05900ba084c0ea4a8b84ba177e13385de951313942804a8789ee27fa443c8d7021a221a542c05f00b20caa541c42f08852a0602f805b08020f9253fc30b07ad29ce02f805b07da29fa2feca730bf929fe1a983e694fb016402e81d688ab115426b4a7b800600340c74a7980be) (ReplayFast.packedGroup 6 0x12b20bac19902e92dc65b882909737141c4a44151973605440ab8a250a26146425a84f514a52e6e1f9842695f729fc1cc430f80d20c3a1f2c0c106d1006602880330126006205ec0bd07c929be05b8228912b0fd41ba4893805e2e6a0e3c1c711262252122c43315f5090e5cb829c82db090c12281f902d91166276845891df23bc28b4a3786a228dc1ba802f05a20a4c06d8398919f10241f788ce849f093c5374ba187522af25cfc18d13f2063a5cec25b0e052006400825b0f4d2e0e5aa8b8114492c5622f8b72962313c420288f3894a144a477c28d05162d5c28a41078206041c09b83e0838f018444988ef038e23ca0e1c061038622e2579c29d05c929ce0fc85388f471e8c532c79905621e6a530c09f00e50cbe19783ef06320ca22bcc4f10a2d09fe2bc851682c3026c13f825702c127fe01981a903ba14724cbc07901020572059c0b315e5246604f8915804e01ba489c29d05d121761e089fe90b70ea44cb485990b2216c42e81a71231216e0d581a510b5216648a88590352244a52ec3f50b1516ae13885aa867b017c19e8a5c94a3133426a824291e3084c145403f807e23c24efc3511705261e1dd8a3692d309743c4490983fa2982480c2530a0e03da478c163052d239e0b589df03ad05b60b6819c88d70484532446788ce11ac26b48d7844a2c4458a48d382e606f2464c1370a2d228e1a182ec88b704e406b40a3853a010201dc03b0146023a14bc29714a1115622d8454913f289425a4897930e0bcc441488b913e222a449c893038a070444b48939126070c47842d589f60e5a0b7c8e706362242066c01502de25a416a40a981520332382c40513a51b7e01780c88be31bb412d86fe891b078c246442582a210922f4c0bb0205178636f86d30e0916ee012804e83230b4c00a819084b3096412d85e08acb020c03c805900ba08740ea45418bd216ec2f285f10616017c02c805b0a82159448481131145159602f805900b61504469432d87ea0b1419643d7861615941eb48a980c60c82443c8871191229e45389010222235a1e2c085010229cc1e283b90825223608888a8908b21144464b9b86e20b4a5ccc35907d12e5e00a801304511df6165877c972b075c5c9c0a100dd0a662048298952f0ac454b4a05877a28125c8ca8d0ba91f7e12d87de971f007c44781d4971b04043c14b8b881e274a215c15708552e2627c824888a313a42284b87892e12b25c2c1ff088528b625e8a2c8477135c236816d0475219e43382f5127d1636003858c847707e411d819a97070fd416283748ec71d8c00b4b57868a2d5a5c0c4f30822145a5b3c19516cd2df60198b7c96ff026404d886096fb00d401c8850923f025c48f4b7b86a22de627d80d10731210626e884095a7138c1fd89bc95330fac0844a7f81b628da517c351145d267e54c83b1133d23de017837491bb0d3c53f489f91ba23dc44f490586a22b4a46ec113113d2276089810b1139236625483450a2d23460fb81bc91572d5428b488d91a22232444c8ab1111234646e810d11a122ae465810d11b1227e455810b113d23de088890491eb1c7c37981830db11f660bd817d0fb11d0647a877502f61d0247ac17f02fa1c8a427c8f7109e0bd447a4a09801e0b42475c24b0bb123a61f88a089097212c47582f511d11f9627284e30fc92dde0028b768e97096c3a541b3878e10aa0b0c161038206ca5bbc01305a12cfe00a8013167d07ce334861d032a1b120b5c16b03e6066a055c0ab14d2113219cc339082d08ce01a803704652dd61f5840107c52dce0fd81a096e307fc2584b61880610a207ec0d101f910661fd8418832300c40c8458989a20f8c1f382a31399153e2a784fe8af70d741cc4443885e15ec2c48b6108852dbe0b6819e8b5b118c2d6492d87da24b25b6c3cb13512dae2ab854a8b7b096c13485bc96d304044f94b67844608ba1bfc34b06fd0e061c08abc96cb0ebc3774b6386b210241ce45918b2212ba5b0c49102ee06c40e94a3d947a1672234c469168502e61fc80b894870fb452140cd806a03325afc2110416023a5a8c3eb16a12d76276851303fa2b7a5adc4f1094e1452512c4a114492d665aa85150a2e0a341458b5783e2297a5aac27504e6023a5a9c15b051d2d46200842681f703441e080fa969f07640eb820b03790cb602c805f06592d360698399169725b41cb4b4981a609123b1c75b0ec52d1e21b8968968b0d6c1524a3389f628ca59bc1d703b208340de4aef8dc20ecc37549618dca1b8415586e2926713dc57748b992c222e4499421980f2020c10c41eb83d606e254dc35915352be64b3831295d304d4084414980220522562c831166e20e24cac317086a0a542264969800e005457c43338426076205cc33313290256109809503a500f601e813901722bcc06b494f85560c8243dc87b12d206a44a7496d86820102495c87512da0bcc4b74871939a0f9a434cae90629218e27c875b09ad15ae43488630ad624aa3b1c4fb15dd1d463a983af0ea11d6e1128b44875b1d543b183ad0eb51d2612d874884430884562486990d221c25a2c227002d2d0e0fd819c90d306ac0d28868968313ec1ae822709ad200e401825b0f51251e068824090e3251c2b58870967f08a414b40b1816202cc26b4b3d816e0e6241ec71d032a20f259dc1950ecd0c3e4d889ab061e))) (q (q (ReplayFast.packedGroup 6 0x1c60e780708fdf004c18947eb82b2261212ecb9904ba18923f4c7e90fde1faa3f4c3af07521fa22afc3fb0abd097612e8642969709a430c4afd84d22bf2481c2691696189a335c2690cd523de1db8a38827304ec09c8516913b0d741ce47ef874a1fba446c8f7144d2226444889d111a240a3f8c4e10fe11cee39d825d04b61c8a39dc73b04ce1d9a09ec13d02720e525ccc26b16a7097c3924b4d8792290a5a5c26716111fc627184e50fe128fe47b81d2813f027c0ea40af815e28fa3a5cb3f059d18f631e874b04d619624d2c28b051a053c4e048a3914626942894af781422452389ca6b0e252aae5538b52884b10942028422948f134c21b8baa935f0d744d749df84ee128c555474b84ce1d2a01fc819168200fa403c08900f6086a402cb9d0de11c4e402819c85cf1c4c173480583da074a35ec8050752201a35bc6bd0d6d26be27d8b4c91ef2bdc0ea470f89b62382386c3bb13bd1b4621a89ae82bb01fc045815c87cf13d413c8bb8827f0fac285410786a20e72057c35307da041c05783e681ab035409f46cd8d9a096c13386d0826704cc5cc46cd8dba0974366437b89ba0d4c26b437591ee005a173c70d07521c3a15ac3f506f60b9c1ba82b509ed0dee1fa8355133213dc163837a9213074c5a581d491ef23dc17348bd952a0d14568415782ae2422215c0d3117910961e684250855129e25384a5011d160e13885828c730d6c31c43b5876a291a349c6930d2124b60b981ba91b3103456f81351259109620384248ab70ea42ad430f880a0c3a345c4f30812145a130c2610d15160e27a824b11dd15d646c8514892315d42c18490885710ac0474b17962e09ea1c4c4090711269e03e89a692ef103c04748c1850a0caa18dc8c112ee0c6c4b94bbf8baa297a5dcc4070a2d23ce279840f11e52c8628b8b210a290b4659f82d08df72ee437d4bbd83a6075c050821c97772e5c579446d89a213542364b5f84d2197a34bc2690d2d04ae01a812a96b309a434746938d3e0e9434945b7814201ca02dc5b700b522f62db88bc96ab16dc5ac43618b6e0d821afc5b706bd1d8e2db876291ff16dc47f4a458b6e29124c3c5b7130d21fe2db887e865716dc19544f78b6e13da477c5b711dd05462db8150867b16dc19e40b38b6e02ca21cc5b7087118e62db8638825716dc09542978b6e0a5a484c5b71211227e2db889e90c716dc4314a298b6e28a2455c5b711552a9e2db8b5e94bf16dc5aa4a258b6e28923adc5b70eb5278e2db8a5e8baf16dc2eb42158b6e0852295c5b70a5527062db89c0811f16dc04740178b6e005a4ccc5b71331156e1fd89e284c3098455344b78f4a09a434c4453842e12d214dc29b07d10e262798389142d1106134867485630ac422984b70972156c220430f8b6e2a042038215096a0c3c5124bb7837a23440fa85148e8b2edc3a24bb984b61b825dbc25d04b61ca23a2c74504ce1dfa5c2c523170a12ba5dac9e903a92ece1df8428965b0fe454f47fd80222cb23a7c7fd04ba1d3a5d2c4010a252e0e204839695a70ad444a4abb85e6256255bc5a50ae2168c291882b882e12b41fc882a8bb70fec5d245bd87522b4a2dbc5db0b7a16da2edc25f04d2176a519c2f3124d285646f85fa91c30fdc28548b189c2125c2c848a78752278a44dc34b157521be1f884228e6f06ac437463d8c7a09a439b489183ea1e42443c1950f751ece13c8b8082572e0c5aa8a148227008402741118226221a085c10b02220434470410b9122042c458405b80b604aa3d1c7a30f7a0aac3d94113914e044c085889a8383070445948bd89f60e6455b84d50ec5014602a805100ae22f23b1ca330ec523fe27b837886c3135c1afc36106be005a44cc89911fd1c4e1d283af0e252dee011818e931311d44c446df940e1b7c2264b57864a28625a5c029031d29fe12f825b0cb52916145829102aa24224d7cb7b135d1d4e1d883af0ea5150e13482670a8522ee2008a9e915b1a2412e863e865714545ab8516864f015402888ba8127025c04988ac80a70cac029832687470e8c4dd8b6b05f128de27a84010a2d11b6579846c931311fc23c84ef06a20ee44c48a4506ee29fc51b82b516952ec609b8104975f077c19c89e4975b13cc14989130081261e1a88987077627ec27b829306e927261d789c897572aac5a188189413000c5044451886211425c5c013001203225bdc96d156d2bee4db86de948f0d445234a9189a605b24dfc5e9137e040a50bc3590812285c2798133072d29162778afb06ed28ee1ac8409142e13cc28b8797026a17a21c4ca91071204cc5224791899e132426a88d28d0f1e4412d82690d0d244e2078234816f02dc22d4107820e0f9a42ec85d11bb1e1412f864c90bb09a412d867a8abf0d3c2af88dc89ef03140638016891b13dc42e4335866a1232160c3c9058113162628912923f026448f4a278426074a4fdc3bb16f5272e1db8a3a931f0fb4513403589e62e2a000c035000126161f989fa912f027c50c487f805a272a17bc2f7112e0bd4178887e85ef263c4c282f71101244e26584d3122528b60fc81a088a70ac41d78a2c885b13ac16d842d032a114a5b3c4e916cd2af624f8ad093c7278c55e4ba98816274a5d3c1550bf527ce138828a883327cc0878418974b138c1d789bc97470fbc2c542c1818e0b041bc41998a46) (ReplayFast.packedGroup 6 0x56c2d9856f16b116ce13486ae8adf0bec23281ab035224ba18fc2690d4d0116282859d0aa2045c33984fd156a0a9c0e4815b11d209f42b7831f16be14142d285710b4615342ce8551037e011218fc4fd063e1fda2b7c5050b3a154427e8117156a0a9c0e4815b0ce606fc13e85b300ca09a418f869c80cb14142d285710b4615342ce8551008b15bc20b82fb06420484022826900c916ce4748117039214142ce853509ca16c62a8854f8a9e16160ff8a4a8a9f13f410b453584d21b220e4c15b0ce6045c47481c90ed61dcc3b4899b076616742a884930666289c1098841003e05ac3b887370b7a0eec3b7449389fa1de418fc31f08c907264748673022e1394280859d0aa216140e48a330a6a11bc51388410f9a06c43cf86570616124a29aca3309fa1e9c525831f83fe085a0e4c15b0ce6045c0e4831f0666289c1098841003e05ac39b856b077603b407888590bf61d6429a864f0b7a193229ac10f022a2334465431f8392139428085a50ae2168c291867304fa0c7c32c85b90b6a077a18fc11709fa2ad416588e502d60a9c0e484e50a0216942b885a30a9a056c18f87b70bc61e644ea854f08360bec0908337008a119435b81ab125d0c7e27e8ab5054e072427285010b4a15c42ce8551173a106a10bc1d900c22ae419041c991d22b6a0adc15b0392080612d8612839309a40ad41ad84d218720adc8e9022e06fc339827d09b62bbc37585cd0b9e183c36d850509ca16942b8841b028605140ad86f1144e210437485bd0dce0d44279871082b714142d2857108ca2ebc4ee411791d228340ad8117040223a40d68673042e17541348841025618d20d6c8e9022e19cc13e853482b7099c08bc2010b6e23a436681ad0e521ccc31287230ade056c2378735159a065408b88b4835b2c2447482010d9a25a428285a30a7e16dc0ff815b08de2b3413586551082065432781ad0b7a072432683bb116d056e18f815a840323a45068745040216c433986cd0b661cc4282859b0a9211bc2b7814104d20a3c313863b04da221a2d9cb530c4916c6133825c84031b34474867304fa16cc1008a0d0a6b099c31e85050b4a15c42d185230b621d22100ca0d02b714142d185a50c7a148c2b8815b0962250c100841b0356189408b88830a6a231a2d9c8e90d9a19cc18f82670e6218f41cf850504ce16942b885a30a4609f42d8c2690b6216cc0ef473191d21d2218fc39f0a0a16942b8859d0ac2154431e815b0836105c10083f90c4a1cac08b831f06120eec4c7872f08321cc20adc7d504021cca0a9c15302b529560ec85438a860972396cafd0e591e9e3ea83b30f4d28ce3d883b30f3128363a283b30fa71f4c31b82670ca11f4e1358a0c8f9b1e941d987d28f3f1f341d9879e941b09a439947c5845220221d5c3ab07662c9a3d0c35d14190eae3e283ab0f4128362798b3d0f2d0f964f883e50dd1065e535819717792456472891500fa06f24bec1ef0439252e1d889f08703138c1c0490d80ba2392435c4f5011209e42ba48378016003c1b147fb80f62c721cac3bb14710e4e1ca839280c7188c38580630db118ce306886b034a21ca318c6310c5e18cc41a862c8923124454146358c6e18d42de863280e305a45064029805201c2388c173176d1c0e1398b5a8cc7186435c8b310cc51c060a08b708dff2a245838b3089d71c0c3808b870dfd13a627487f309ce1fea274c4e909d620da173c2e70e3a1c541d0871091930654080890c90130d643cb40d5811e104413c80d48fdf2d742544425879a10922d0c7ef0b410e5e4d181930a2902ce0828135119102b600b80b3015a0e5a05ec33f01791af635e83a5075e2022057cb0f015d24ce430892594662492498c82310260c2c40f429d930225f4178897e81af035c07a4087853a021c56a42a5899a132c15248e5972a074a14dc387053521e614e83988bff017c02c831b0bfd20fe43c883e8aff15fc39042f392fa21f4179897e8c7324cc31c801682df05bc47248fb80260b4a444c437089921e608881a71111215642a897890a723ec43c8852915f211c3464877915e2954147473790ee252c39b8930805f00bc169415b82b628925e0c2cd05ed2ee622582f692a30b34423419188960642436c86d05ea256a47cc97111f208ac4a84bad90da2aee55d895a91fb025c0a6487985e623f2423c975108e21e242ac85510f1293e5278a5b0c8915fe385830b0e3115562bf8554975707c42544b9d822e0c825ccc2f312212e0e514875b14c5218e18784268a3f13d45d244398a3e10e4431456f8766106c2b7899a954703b406d8a5786b213cc5c149e787920afc19cc44d09a20de20efc4ad0836105c258833903be04844f345dd843e177244ac3ef142d22461dd835111290e5601e8394899f133c46888910a291e6e3cd83b107561ee23cdc79d074a1e6a4ffc7b90f360b6c3df46b38d661ae416d86908e4f007c50881d88da7075c57a81d882fb1b4c2f0817d0e4d25de5518558882310444bb429f8ea60a7a368c4330da10ac61d782b0861f10041874913975a2ce2066c16301991d6609a81048ea713cc48940b7847a02da28ec0330a391ade04c89fe838707fc0e140cd800e03321d6c6b707591d4652b86568d6f1d443a983b30eb115f635b83af07521aca25cc68d133e12e42be4b33899a11b24c2cb330b1d)) (q (ReplayFast.packedGroup 6 0x2a520a1c15904960a2208bc36b0a1503c62be825f0d79037e24a80c3895e1a1a032c27109ea23ba030c24b008b01940788061008a2d2c339811701860ccc23d8937042601942378045168e067c26d84fd0ad60e7c285809502b2037c40a8a5707ed03c61cf8117008a2d1c33984fd08f61e3c0a1879a80cb045c0228061168e19cc0618333126e0194237867301e21862032c26900c903c610981f281870114030872c80cb045c0228061168e19cc37280650e59018608b8061018603c41d8847b16bd03c6061804500c2045c2378b47033e19cc0a98213066624dc13480f10c21054e06180611205030e030811701860ec423d87688187018408b86db008a2d1c33981ad00cb0ccc49b81f480c307242728673008a045c5a380650186054c27f859d0aa209741998061126e07d4371894f0dc107d6109846f03e7067c07841c988f6045a0a9c4fd08f61e3a061c04500ca045c5a381530c92183c237865509ca19cc32b80c309fe16742d185570b0211ec2288647092a0aac4dd82470c99054e022806509ca045c5a3867309b6030c27f859d0aae11ec0a986e30dc20aac0e441538ce6045c0328045168e030c27284ff0b3a155c2d1858108f6154432b846f03e6114424a8a2308a2125412381530e561ca441a872e83e71ed43d2883503ea1f1a0a9c451092a091c0a982a7089a132c28a870508a62efa0a9c9b911521eb2061c39f07620e9423d81430f390196022815309ca045c2378b47033e19cc13e81f309fe16742d285510aae15c4134847b00ca185c30e861505560da420d84170642099c061881a80cb2d1c13e821704ce09a431686370c5e0aac03241f383e6045a10bc2130666007c078c56b0e6e03c404a41f387620ebc23d869682a7045c2378045168e067c339815308f607cc0fac3bf028507ce27284ff0b3a09a42ab8b4709b607cc13386310426142c1998a27003e1cdc2108a1483e7185c30d88350c29054e33984fd073e0ec4134847b0d26050e12384a3028606f451341438806091c2ea81530851045e3438045022e050c0f9821704d21dac32b826909b604fc3b8834d061607d42ef877683eb10cc239844d03ea1da210bc66f0cc2136c09f8667069a0c2c10b85df0cd9085e2198473089a197c0fac2a70762154a0a1c117008a050c0f9c7df0ed9050e0a1811704d21dcc32b873b0ed60ebc28285a30a4616742a88493170e11cc3bb4143822e13f433786610cd20ebc282873b08ca16742d181ff0aa2148c10b8b8708e619b208bc14304d2011408b84e503e5045e0a184e50a02167413481170b4616042ab84db03ea185c3568b310d5610cc239813f089a1a3c35282a7129507d60a182690402195c0a184e50a0209a42d185811662096c34184730286139412d826704d207d4314411789ca050c08b8269008a07ce28085a30b021aec3508aff0cc611cc0fa41178286139428082690b46148c2c0854d022e185c35386ad075e2cc4355843308e6113434782a713aa12b42b783f9092a11842894117828613942808269043e166c2a482330b4a15c42d185230ce609f40f985af07ca045a0f9c14309ca14041348045043e166c2a482330b4a15c42d185230b0219cc13e84fd04ce07cc153831d166209ac23981f50c6e0eb4032c26700ca1d1218ec6c70b920f92135c6c50bda0f920f9c4e50a0209a42d285710b46148c2c08ab303e61b1c1d7844d099620aa0f9cb31028b096c341414389ca14042d185230ce609f432b84b703e6050c37f81450ca2195425683af137a125459641458cae19cc13e84e50a0212dc0f981430dfe097c2a78501008a09ac27e878f0a6a10cc57885a50ae216742ab855106d2045408c832108361ec20a1c6570b4a15c42d185230b9a173c307811704d60ebc25684b10836126424d8145028627920f9c4b70cae1394280859d0aae15440f9831f0dfe16c4324865508e6191c155831c8b63097c2a784fd156907ce25b865709ca14042ce85570aa20a9c18f86ff03e6192432a831d08e6191a18ec3b113ba26ec18e84950c9a0a6432741f3854e097c0f9854f88e61e320f9c501008a16742ab84db0a9e1e641d8813f03e5153e280826b0b3a097c2a8854f0e4914d6280859d0aa21ed42a78734896f011432b84e50a0216742a886e50f561cb437f87bf08e6153a1f2c3af03bd0ece134825b0cb90ce6320825f0ecd0c7e307825f0db907d628085b10b3907ce3d589f10f5d072609f83e4808b011415f81c9008a0afc22689e7086a10dc2ea84f6839311342688435086e0b04486815a835b2c24391415b879223fa08bc1ad0dd5011608b867311d2056c0e4804508de0ccc10981f5073e0c7c147826d0b661394280859b0a921eec0ca8269096e0ecc0f9431f912e246419c41f58ce6045c0228a2702d60ccc00f815b042615ac42081c9037e23a439b83bb01e20a3c0fa853504d219942de866683eb09b4282859b0a9211bc3dd819503ea09a435541f58a0a166c2a4826d0f7606540fa846f0ce609f418f84b700ca0a9c44481bc863f09a40f94045839223a4022831f0b6714d41d98b5e8a6b09a4334431f808a07244748535063e0ecc5ac453589ca14042ce8551008a045c0e488e90a6a0ecc134854f0d3914d627285010b3a15442a78534808b011428285a30a9a045c27e8ab5059623940b582a70392) (ReplayFast.packedGroup 6 0x160a2b7c5fb02aa053c5128a22875b05542534165842609c445e8a9509ea277c2fd813102ca0eb22b1c3f30551154e51e8ba08a9f1b6413386f28857002c008842a8a9b0c6c38581950fcd0e761ce864887230e4452189b4859729ec165453989da191429c851486672abc1af42498a9a20420b2c9ed13be05c445e8a95176e0e5c124813b02ca17ec29583328a9b096c3ee4535812e052a298cbc10d1914be4c0852f10f9030633880c10fd905be001800b0b9618142fa8607019203040b741b3869e06ca17ac92710c20bd4494452f85ea25fa292c86d12bd148647a85210fb22c4c39c45218e3e1f643b24065849a0192129c25311e1146e3ce825b0ffd14064338942888311ec280844104b6140623d838a878f0f1c4374253974e094a1efc263054706240c3801682cf059c53742958a020a54151851b157e0f7c515451b889a146c0c3851911a212cc339809f0bf5140628083128a37276c57c8501939a0cfc28c40fd81fa17843ca817b0e99127e58a849e89f300c401586d289c72eec17244cf8fc6096c3bd44bf8e86099c3bd44bb80fa01ec13d44b988ba296a25bc8a11431015602a8a84895f04bc0988ade81431b4c0e980a112f9127e4e18a730c89126e00288fa893301f403d827b1669125e5168b7313850d161a285308393132c0e4449388c21b4a236c7ef0c89042e085846d121512465cc885688db042c45288d4856f136c15b82c9088a1d6c3b144698b4e03d2233c285013d01ae003818900d62d3a0b6c4fb0eb605b400b4461886e061c226445189a21df44cc409f813e28fa210c9fb05ba13da1ebc4fb084106ce1fd83d6819b0fc40d940ab815603340ce444387e2261a21fc2b705921d6a21dc069014d10be2c78701083510861138b48882f22f42098a9487cb0abc3d543d994fe1e4c1348688875b14ac0ea436982e6239219cc82705b620a20bec3bb02270344568827113ae251c528846916f103f621f817c81f3034407e811301f105e64a4815502f10c7e1a083430a310b2e43f8223802a2baa10fc5a50ae2168c291859d0aa228840ef410f8ce60c7c5058657021e0ce413484e5085e096c5018612821f087c2a18657067213941118add0f16097c280859d0b46155c2b082cb0d0e2e1424a84970f1a2a7c1fc8b65021e04541ec83670f0e102446e42238cae087c19c84e5085e0c7c32186510c960f9411183af0a0212e42ce851b069a193c1f783c1142d087e1d68269075a0c7c1f98657085e0ecc12d8ac909ca087c1b4899f0cf6281434643ad863e195c19c878b09ca267c1d643e59646190c320864b0c9a088c1b443db84be1e1a1d6c7eb0d190ce61d98338873b096c33b431f863e09a418f82a902ee097c3a884e50ecd0c7e18f82a902ee0f9218fc64109ca0aa40bb8750804f009c36942b1877e2d82154c0010ce508be49b8a19060d08b61f9886282e305c42674203802626ba0bac43b02e906c626e8b1e835b0d545694151950205420c0c079155505fe26e846682f3084c4464001800205e410085d10b0505e60008ad1035a05e40c0817f092a1a1c25689850cad06060d6800115a2060424a827103622b74290850517422c044cd839f0d1a2374125858301a217bc5288a86836317cc2c1418182f200045688495117a09c40d6854307ce16ac0c0817f04b62c1413486830b821c0c1d64181882e138c46e41798002011418e85eb0b05000618f800107660e74000817f09ca1d42000c339035a06c41ce8657085e139428084bb134216742d1859b05620a9c343818102f215dc2b082b90a4615243c584ad09622a2c154849b0932080c0d2868d084209b4117822d097e088c00083db169a1e1a210c1ad09fa011428085a30a461a1c256849515ce1452158c2b105710e3e553838e83630c7c1ce81b102fe0f963a884e5076506c60d6839d036212542a183e50cad105e28085a30333066434343e587ca139419c43e58a02168c5c286868363150c1238b23073a06b4280859d0aee195c34388dd07ca1e2c2c283f109fa06c41398045151e109424543e5885e2a5c1b4876b04461e020d8ca7503610eb6555808e873b01141acc31d0ca506c628c8405080e2a9c29741ad8a860ccc0d88271152a22f44ef81ad0bf506c60d8831f84020c7a0d8c543144e06c41ce835902fe288c24a84910cad0d661ac839d808a150c1098653073a125424f86570886168c2808b01105d0e765118542840309a4100438f82aa0a3a1b4c3a511350d66022831d84b609a434042cb84262aa422142b185622b7215cc64904be1e02144c4fd090d07e60d081f9051509ae0fe828e84bb2e5c150423d87621492119c8470bfd07d654d835903e905b6069816c832f065c3894027804e245210bc351077623fa0fac23d07390116022867283e70b6c030c60d0c662192022c04504e201820e4c4d115210186030804508e622f4568847b04962eac14541bb89fe168c29184b10d0d06de16582b91705045e59c8563068d01860308045036e10cc2a18211089a28640dd81d70866113427c84db169e045c0b941bb8a8606dc219844d00c2084450c81d70416205c0de41b981621b7a0dbc06109fa150c109848882eb08940ba419389f2064c0db81bb0372268c4968171011a235c5c4838f08d906b6098852a80c301844f98044833f09c42ba41538812)))) (q (q (q (ReplayFast.packedGroup 6 0xacc138847d07be0af40d4c0450b0d068e134867c82d705ac56681d2832309444d4418196761e320b7c1950e79055e12d880a82a307640118b9e824b04945bb414584d205120a5c14711d221741d28ad8828f2b741d4885c827f26ac4d8412f944a023c28a81ef096904a63838621028e1c6a086c10d0ded028e3a980a2824f03440b3803d09ad0496008800b056a126a090cb250625047e01a87b313be023a08bc3f51311043637a81470c2103ce2638b3281cb13941184055800a10aa01bc03700a903363f884e8817b054c3e240b589f607d2055c3030e4d02a61ad887881370e1414d40998062064204bc07b0301024e41e87f880eb2b1c0d18a2680db19fc3c4406187ea28aa02ec195129a015e56681f880a310040288579162222ec2fe815716a101465a88051146e147c20083e70bfa0fac05e815680a3015c02e805100ba015c2fe84a102ad0146097805108020fac5d284cd07c22dd413d808d02a2168202ec40107d6145c261850a80af0174200805715be120a02bc05d0bfa10041f5806103fa108c212805680c30fac200864500ba108c1e6848080bb0fac5154057879e1202028c15916a1011e1a0823480672cfc58640298942289420688aa803b05ac4f081d28033136c09f8657133a0074079846f02de01742c2801904be09a4014878d0b3a2c02014c55715b20e2c15c8787055600a200cc99d003a0114225801901e611bc066816f008e014402b83b100c21aac33682ab09ca273c019406182de11bc00e899d008a033407980190896011c02880570ce618ac563843100c2183c32786490c820c2c155819512ad018600e899d09c20ec427f825b0cfa16742ab859b069a27c426082ab0cc1015e34a86990c8e177432f4051933a0074022844b003211bc066816f00ba161419d84f5152a164c28984b304c200e416c8415125624cc4238885175a2dfc0ee8239066e0484158885302960df42e3404785b21a4435086b90d6a1acc27084310616091c24a82f7091e0e7c50f40338d32252c360401d803211bc23c816f133a007440980470671007623c846f0492006401982db003a011c41c401d88f211bc124801900660b6c00e86bf008f1614158401d88f211bc1248431003200cc16d80f3003a09a43e887c30f960c2c1a682ab048e0d9424a8976803b01742c2801c806711e40b78802805327c400ec39f08510066237816f0032161402e802908520efc174801d133a0bac08b8015001207b2014c4b5003b05bc02e8585176612e200cc05d133a0064198831503c9006623c846f0032092407980cd02de01744ce8585005212cc02884290066015c498857f008e24ac0308885108e2eb400e80e701da06a40ee819510a202a4424406188de28045a38b42808f112c40b8b4300c100ce01484b3133a21a44c5402981e611bc02e899d0b0a109c25a80ab008e07244ad8029003a2642014c0330052249a019c1e703c226344fa89948053025c01984151316265418b831513ea00a4009808b118a0c9c54c814b021a2442023c0cd1102267423c80190afe05bc49880f308de12d405580cd00ba011c442895d0896069c4a040478b0a2674079846f096a02ac0b78479003224c42bf806d1326017421483bf019a105400e804680db249448d844b034e245a023c4790afe24c402380e508de12d4055807503ce07a40f18bad12a625142258445136e01b43ac86df107d01d60198ac500ae12ac235853300ee14dc2b4856711fa0ffc13e83d5066a127418588250746144c28c849112ca13d4526405180a2217c04d887280a3026404b891c803b161409081250252049c483892111da02d45744019823e0724019899d008a112c02e85850956264402880b9096a247c500801d130625ac4aa892300ae06a40ee81210032081c46181bf00e9007648f80b9003a256c4b7898b124e06a40ee805702421472028c99d008a11bc25989f514d201440f0895a80a31614493805d132204842c28927039200cc20a811f133a011401489f500a201740f285350b0a024c296853704ca23f20f2c0b91321047e0e48033133a011422580f308de033402e8585082a21a418b8315084e12cc4fa802914d200540098009011a022c198832713de2a645c58845039a110417989251576079408f85348393033444040f380ba0f1a072c6cb0d860c2c35840b78a2e02dc26b40cd82de01742c280cd111e10a407988db0ce503362378479133a0114124816f003e01742c28427019a10a407583bf01e603941cd8727136e2ce403d8a991116188c32d857d0c7e05ec49c40e580ba161421480f301ca26742378479008a09244ca816f003e136c22684d1099607245b7854d129905be02e85851425017602e8673098a16141478511096901762018b9108f611e42378003001a267402e8219031607ca02ec479151e136c042847b001e11bc17680590016000c02e899d157e161428588e911ca107450382cf0b4e15040b7851b0b86274430041f3810600340ce800f010a0b9403c8003009e011430586090ba607cc30141ed93de19ca055c1ed0155169e4478bb8898b101420389c0868f259c4d940c181821dea08bc995068e045c262844c8b0b0564339437584921c5416d8708848b136c12241838e821b6c36781830df106b60d683748b0306544a6457d8d7e0b6c34f45779526) (ReplayFast.packedGroup 6 0x29c4538adc815b13b42788249015a1f4c2ad87ce815b13c427682490ec2156c3af40a780ae029c3ae82670f8d029e4a680a70dae099c37340a7832a1cfc133876e81430284053814109e2137c056883302961bba056c94d09ea02a43b781950dcd02a612d87e10b021bf2053c4f50142050427880a7114e1fd438b85811075029e0a080a10ab62b72050c8f109da13c403884891456082c05284f514ea020c0c381cb0a8a112c050805b025a26b447c897112c6243c12b87e2814329d4266831f12f60cf404ec2a50652056c1fb408389da13c42658a2b089a122415f8ae307ed01c62768ae680cf0f440c8405580d204fa01dc813103e208c0d9882080630f3c0c8402b873e051c013c24b022500961218040802b140429281a5034e21d2008c67309e60054008835109ba282c388802703ae07540b4802b018e03141658a75004900ae44784dd09e60d440b483bb072a00c41688449036208a40b3800b118203da013c3bb1416009c1088af7096e0e52013ca0b126e01641dd84f300220d4426e809f147e074c03381691212009406780c501ed009626e8017045228a4594402393f2076200ac3b705760d4426e8023076a241447b8b4d018a00940138a8f0056085c230801509e60b2a00ac4f3002900ae16e80850446076404e822e804f009c17082dd06a20b0415d8b93076e008c47b8b4d004a031400888e70ce60644109803b0056015418d85c504d2179202ac2a9021e0a8c1ac402b8022092401585d30b0217da01dc67304260edc0c8802705c20b7401180110bb200ae2418461042d009e1a883b7004623dc18380d909e60e62012c311157e0c1c06c8ace80470edc15d8023055219cc0c883d880470afc1a882c109ba16542778011057e0f64009c10f06b1004600880230026009401389fb05c613ec1a884dd02d229ec5658297042d009e51789fb068213745588040804b27ec06880110046004c27d835109ba123416e8070802327ec00882fd0049004600883bb01a2004c27d835109ba28e40638a7d11ca02a40b984f6804b004451789fb06820eec068802300260d442c68b7714120a4c27b801712da05fc0158025103207642eb80f680230eec0688351057622442cb82c714fa004c27d835106e20e6416a829312da0d4426e80110871005600a80268047004c531802301a20eec3684015800e0da2009c24f0106134c00980550efa0ed401d89fb0776005424482e30eb601e42b2824b01f1020e02a8225139611ec041842080ab004c113822509f60d4426e8891072a0b2c0134013844e089402a80a100b2004a050c8e900aa089411380a10027004c00b40a1816a02b411282270142029c5048083810601e427d835101a21234547819f043902d605680a1044e06dc2b288eb022502b600a8225166e01540c740a786a20fd40d6832d14f61b4a050c4dd1581015611284f88077089401d844300aa00ec50589a702ba28bc3c889e3013d01562c1803b810223a44cb8a8f153a05f2016c1910ce5004e14989fa80230044005801309ee034c27d802d01da15ec17e835d044e126c1028202805b00b406983d700260014008800b09f615ec05683410b5900b611380110016004c1ae80050782224c26d824502d9005601d803509ea005402a859f005a0266204813316c500b601d802d00aa136c2228b41036e1c3a02ac0150076026414a8085005a015426d844716820a8c2a1409980aa005401d84f509b628ac04c84b5088e144405a83f706a208fc0834099945600b401d801500aa1ecc01a821515f205240818a7713f60fda042c4351689015601d847900aa0114138858680ab113426989df08de20640ce8a67111100562378023006a010400a8009122610d4226818b007f0594339403b805a047c2378035004600ec489804114820054004843506521134034818a807700b408f803b00d2150a01dc02d0f6600d401d808508960284366403b807e00b44ef87b3006a13d426d80550076085425981eb0a2a0a64289834706520b242258445087e1d8c3cb8b1b070608dc42a4055806a02642258a54807f00b408f8035004600fc0528099089607643a2403f88f200b43d980350046015434f87a9007e05ec0bb8755014308540ec4055805a1ecc01a8055010b0cbc1948099042a259a02ac4db004600b423787b305920b14222843f16822a6c3cb80c902120d2408586470d3219d4110869a807f1ecc08f846f006a00fc0538055010a026422588cf0212044204cc9df09ea136c19783290542259c3c881d4810b004400982b7065d015626d80210e1a03ac02a80c8807f1ecc01a84f509b6085425982990a262ec4505834706520264222811116821b7a016c0790ce609c45688a8d0b5227da011c02d004609642fc402d804602140418ad108e611ec254402389ea11ec239802304e22b442ba81fb0496251a011c03f004611ec239802d04c611342698197103100b606883c105be00fc011847308f609dc13c808f0952013418381cd09ea136c1c6871104c611840504023804609c43394023804610cc523402382c6008c01681a9049603ea0d4c18904c5058e0b182dd06b60f045bc409d813a0fdc1db830682c7136c5a0875b002e058c40c403f89ea136c15982c30eb607240d48449007d06a623e82bd03520b0c159875b103a072626d84451682)) (q (ReplayFast.packedGroup 6 0x15c05380ac80fb01bc00988bd04e22b445d5814280df01f40378b81029615e409884f10a2a12544ec828f0a0a07fc2d18523018501be27885150a862a4c25384f10a2a12942bc8703005201e404b806f082501f6138801280eb07c41354063954e0844031406f97020e3c208405780ae004a031c4071155015e14484fd157a122a028c25d063100ee28a845314bd00a601485430aee004c014c02900a213f401d806307a611ec014805109fa00ec03183d308e628ac02b80638076136c0a983c105321a2c13a806f00c60fbc1c48433147501be2798a77013217a414f880880c713cc26d825d067e0c4a01dc4db0076054c14c8a57081204cc44a8045154a059c404403b807611cc23d8a2b00af052c028827d07de015c13887f100c61a1a02bc3ef00ae14542ba807d03ee07c451f8542807700a402884db138e01bc12f82690f061e143bf803b0f0101be078839d00de096c03686790cf619d4155855280df191c325864d00770aac11e402987da28aa011c0ab003e124a00cca3f11a2001c037802280032a34088801900761a2c0008515005211e4129403b8032136c4e38841151a084c139813508f613cc0968a2703aa05e42338189030e111c00f8aa3024e0d8405e80f716c602ec04d4019951a00ec09580110032136c285821307ee076c034802311be15ba01dc03b01822a3423784590ade09b408880cd029613fc2cd811f0a9208040a289c5076500ee0608a8d08de084c00c84db0a1611ec22c856f04ea0444066807500c2022456e8249096a125452d850d0a222894315803b0122055407683a701ea025422580ab06de005204aca8d08de084c25a8a5b022201d400c8add09b609f425581bf08c202540de8451088e075405b801f16fa22144958bad01720ff40ee81048183006426d850b07ee02241098a8d096a12842b78a5f0a1a030209ac4db138e21041398a8d08f6084c00c84b508f2143428883d3025a289c0ea84670312061c223801f06be043c05b80f6825b237c4f488171111047e546846f022213f42b7826d00322b74066847b0756140c2cd8549022616742b0827504e6136c10980b5096a14345128a5b023e0184060c0c103b5047e54682130ade12d42888273003211ec56e8045089627a40ea8937110a1dfc3238b69014102d608983fb0169044e08487850dce2d9c3b7411182ca150a084c1570f8d015601a84d9138e015203bc53b00ed00ee28d8823086200ea07fc229036103b635f8ac501d903d638c87210e2a1c2c1ba855f0e390226044808d04e6128c59540d58b7a19f2015c02b0b46148c3398ad1157a12542568686816706245708044805700ac28286730b56052a015c505005619ca052c433089a13c426d8a11014a035405985150a262b4414080ff06e60dbc1b583f101ea0e4411d40ff821e26dc50780f4816713c421980a501aa0114059847101fe04440878108822313c421980a5089a11c41b98109821622b207fc433089a136c08486d308aa0dac40b40a5850a0294195851514fa16a206ac4f1086628d4087844d07e611c438184db01fe0a0428a8517094a03542ec854303ae084420880c0821f136c0dc40d588de11c455a83f3086628d427880b309b603540c9880714e205d415b841681ab13c438181d714fa084406a80c081ff0a3413a8a1101fe0f4c53a88f3154e150a084c17109a61134264850b03a6075c1088b56820f16fc0ef40778b7e01da082c5bf0411040e4b9844b127503ee2438019091103e6563816a81db20c4227871504e209d451687f3020a232440740d988c2237a069c42d0aaa2b92068ca65055a0f92051c4ed09b2028c52740cf826a04dc56f40c985ee031e283884680ab015406380c909da01f409740c9842a023c21d806902a1031e10a89a70a56282c0ec822316160cba02ac4ed0e0a08b41878055150212bc5ae808e818b007c0a84025806a2e04012813c8183234c3fe81bc816b1dc43e786e916ce1e1a056c7eb0551029e0b2818c8143028412d81a281430f6c327409d9172070c0e289348127008c5bd408389061224225830680e3120c571848880af014402b83ed01e213d402884c3138e137c000868704fa13c4031c50315ba168c291805b0cae018c12f86490b6a087a031cb870f19016e28185a30a46096c27583b30d0a1bfc0a24057800213b42788a2b0905000600085fb0a8500060008a75050e05540a7889e800329d426184cd051a0a2c05280830002015c107850b07de0a54050851907d2128402d40578002020c27884f500ae2534146828b145601440ff814109da13d427884df07da018c03887e9037501c604987f301821fb41b383a11585018e0ff84f100c606540a284f109ea29240c0406387da0144276880505ce11941ec4001810613c427a8057129a0a3414580a509da130c04e850b07de00044788070800301cc0c68001049214840ca80631165028620589e2813b13d427684cf021e19ac3ba4083851a056405388f109e213b4050828d0516130c285848307f214642788a75029e2a9c19f831f11e213b40418187039e1334244844b0139029e050828b07f214640f8828d014a29d410d84a11349028627884f500ae0a3414584ed014202d42a784f109ea13b402b894d016a0a340a0828b0142029c0568195097d02d627a84f1051a050414580570142) (ReplayFast.packedGroup 6 0x644007841f08b2055425784d9011e102c4704017811a2d52007c01d001e008c0338adf0506064407784850d1a2bb44238017149d008e322801d08f211b41a18b2500fe2b7c141847d001e06440778a9514b20064530884706361d3a007cadf05060644077801d16ba2a540d08a5909da136418080230896162c2b5836f001e205c27c86cc80470c0456082cc803b12bc38180230c8a2a5456f84a514b2055400e40238e0613b40c88023004e066c014851508e20a0c23b846301de1a342c6884680531c0c01180270336003427688c1143627b425784a50a5607442a1402788be2b42011c1910046093413880e10481008e257802313860eb4276819109b20034001800b078a1764114847713d6117407788ae80471c0c25784ed14b20a0c0aa801d068a115c23884770d1a0644077845912a100760478a8f177d005e0c880a3070e010454a8b96802722e404e81c1117d003e1b7874a8003007401180130a8628ac00783f1086613c408785630312061c4ce84db0052000400b863914da096c2a040178026008c21984f109b6000426b85431456005c00785630e0627a45c7899d162200a418a83f1031200ac3a5818710ee105413e8af30d1a20dc0798063051e28fc01e851101222df44298885175a24ac499811d0172077403b814c8003150c0098a2b002e003c2b180230e0627a45c783f109e200ac219810f0002059c550839f083a0162011c017001e13f407d4017802e00740098543000213d41388ad1005601d42ba40178046007400985431456003c2b1800109b613f400b8405080e107401385d9154e0a3c2878a5f009a11cc02b8082804f003c00b8407080a150c00e829114ea2a9a00bc01d002d008e00e800f08060ef4214401d82b2003a00bca13001f004c0078017004611cc182801c8047004c2a1800109fa12240098543001e007c38184330166013c1088bb503b1005e0118017005214142d185a50a4615c412d806d04d2035403680170086004c2a1800110562032011c0130a862b7400086870086005c0378b23156e140a00bc39f001e004c2a1814b002e00742398022803b004c2a18017008a01ac53e804300de000426d807109a210dc38881d30416011c2ba4017801e010c03780130a86136c0c38189176e2e3c17f8a75088e1e841148b29002d003e021806f0026150c007801d004e061c0c4805b073e052c53a8047842209d41398aa70822011c1c9405b8026150c0008687003a07fc23240278026150c00e80430052011402d800f04ea29f4553804709fa000455a8307073e028403085050b3a155c02f80bf004e2b7202fc0130a860004007804300de007413a8a7d154e011c014805b09fa2ad4183839f0a0a166c2a48ab30502017c050828504da11a4065806907f201f4089834f070101f607283b280d3004c27e854300020074021805b156a003c13a8a7d154e011c183839f0a0a168c29181ff01be144a02fc00f008600742a18275002629f4553804700b613f40008ab507820c1a02dc013008a150c1088a2b000200a45ab82bd03ae0294038843715e9007600780130a8628ac00e804503a6076419280d8803b150c0098187151e003c13a80431456000401488df03aa007452f806907ee00440a5841300b3141428985a3092a066200ec5430026003c0c388df03aa01bc00e829103122a3c0218a2b005201fc0238a3f16ae01841918059081e02141c982a301ce227202ccadd01422b642ed885c804f272456c401d808600a400782830282150c009818700de007413a827304da28ac00084fd00b2237c0ea809f064a14ac030804700b6009c1e9887b05ee1bea013c473014214140138add0b360fec2a48109015202d202dc40f11e601f42444059801e0e7c2a180130312061c547827504e6010c037814b11be07542958047081e0e4a007c0430a8600a428b800f051e0504590801107f2009c56e83af15b1009e4218adc801f003c02d80130a8600041cf85050b46148c02181ff01be1452007c5430422082c02185150a2e009c009806f00021044254800f00b2017c2ec8a7d08e6187c22583290465016e2a1820b0086145428b802700de004c515800109b600a45908413010204ec07b805b167e022402282bd064a0294254408989b6112405882a280b7010c03780130a86009c0ff8515092a000426d8bab08e6138c17b88010fca1642021c4f30296004c2a184f100b6000427e80950912022404b82810a0a168c29f804315ba026c28c8307063e2eaa04dc5050b4a15c44164043899613c403881ff02ee010c0d788050be222c42a3409792f202260098543000213c4265809500520284038805b0a8a13cc04b80890651025e0098543000213f42788489079200a438740958026150c00084cb09e2112c038405b80520284279805b051e050456e855b10b9016e279814b0a0a16942b8802900de13c42cd85490b3a158413680a115ba016c32b811308320d3c50e86550c8609543eb405b80de004c2a1800109e6052c278868709be016a044c30915ba216c42e407189fa01c4022406f8026150c0008029011200ac037408995a209c412589d70b32251a03ec2bd159e0f0406e830680a30cfc028406f90d6105a02bc2431145009e58c85168027004c044807d00de015c014886b082e0f0401340898222004a03ec07d0026))) (q (q (ReplayFast.packedGroup 5 0x18c480400780da11fc527847914ba1a34021893701d227f4027810b00a2001c36981228027000402a806d08fe293c009837901d2010a009c00109da002c02a84bb08fe11e42dd812508b6240452e8032801f247c00d80490a4e14a429e818505ae15cc1868036801700040c883cb000213b40c88b9108f2002c23f85070d1a003c03f808b164a00d44e98b2f0682227c52c801300520ca2009c5bb008a00bc24d80d6801f00042768b910322141c01d84b31489003602282d28017000c03583f70079000e000847f0002017c005801709da11e4036868d001a293c007818d000601ec25788d9019e0b342988051003e013c010801280070004276800f0322127c284806d00be002c0068a4f002e006423c8047138602bc0018531144a12cc0c6868d003e012c071805d053a0144016818301fa08ac1378899038e1d1a023c00109da003c0c880171752175425d812e8027042c091400f800213b400b8ba9008e004c4e185d5001e2704529400f8002141c00989c300be015c00784ba80af000427680170baa011c5d4812e80ab0f2c000400f801e0a42009c841002e000423c806d09da017c005800d031a0b34527868d003212cc28380c7092e007c4a6801306361b540b78756808f01b400084ed00be002c0068a4f0d1a005c00c8ba908f2020403d84af11b2033c20688ab059a0fa424f8507031a01cc19980c70042042c18d806e801b0a640388098801713b403081208007000423c805f059a13b4036800d0006002c03c8a790452015c346804f0191005e02f8017000213b4036807508fe01c402a4017800213b423c806d06a60fb446c80470b120f8c00b837a80e3016c5564055800211e4166868d00e2015406440758002288c25a820d0a7101c60008479059a1a3400c81d7003e032200cc00109da016400c8adf07ba162a037c6a10c2e1aa433086a301a61aaa00cc05f000213b41cb8bb7036a01bc29c84bb09660062037c1911746003c5cd406d88ea0002035c009000300041ec4055803e223c0494011878600d417780111526085402a80c50a6101a6155868c80c70db40174051928624f4178893e80870bdc183868c805b257c4ac82f112b500261e7802c800b001c0028009008208a41b180428047008c02840618046097202fc023138d0096011802480bb008c168405b8046090a019c02300650166011871080af008c043404d804621fa023c023137d01160118b3e8087008c26b4041800e002421e403d8046142a015c3ef014100a600f8846804f0abc3464023800213641ec401d889e0172000c0010ce5005e26a85e9172e21c2007c25102aa13b453a801714ea) (ReplayFast.packedGroup 4 0x4243c681010009008e0008017032200241288add001e0e7c01185e700ca03e43b785810dcd008e1fd84e7000e15741bf40218002006400b80150c961ee43de899d0b162b740158b8d000900660018018803f00c456e40198002019c000825100622b7400c801b002a2b6200dc00103220e7c01384bd0ada10ba00cc001002a005c0c8839f0f921f041a580271606195a00bcad70001005622c800080270ba4457401188e20002006c9b916d6001c006400f805600f2002c0051461003617c868c80170bec346400785b61a32002c3a70d19000e2a1803f000213b4007806b0016000c0368479000e001424c847f0d1a293c027800d0191003e000847f09da01b41e180250d1a002c23c827f00260044131400780160004276847900da11fc00383b906ee0d44012827f022e003c51c80db0732004e02d896c801f049402e858d008203fa003c00b00060004276806b000e2c842578b1704fd001e0008b6d00020f2c00084ed000601ac0098b350272033c08d808115be1fec4e18023092a01b423f8a4f0016028423c849f0966001c34682a70b760114092852f1202149417a83730066018c27b805300b201340af81bf0a02005408681290456003c425884f02c22132009c00100aa002c25d847f000611e4009835706aa116c57480070b76)) (q (ReplayFast.packedGroup 3 0x1ee403487ac8013000412880110012001423c800f002e06441cf810300261eb43e4800b0aa20c8408c864c8017152c2c7800b035612c2009c00104a20044238803108f22b7400b8973167225d40068039001e06441cf827d1372001c2ac85570fb6148c2b6841b022a041a006c017002a27fa004c0010012005437280170dce06441cf8471001a1bb2008c00104a2001400a8010801f00041288005002a003c008c2cd12e6001400a80d10f45003e000825108e2238c000819101d609440028017002a2e2c57d80128013001400a8960800b000403380050032004432940058002005c0048add0a86003c01080230caa) (ReplayFast.packedGroup 2 0x339800104a2001413480030d0e0004002825b0b82019432e8067000e11c40a2801d0401001e0038015000a0c7400d8ad8800f007c00040058002019c0008251000a005c00884710012002c00680690f6a001c007400d800200441288471002e0034007ca4f12e9002e0028017002a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15735 : (runProg 6 (evenMask 217) (s15735,get4 s15735 0) p15735).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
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
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h28 h30 h40 h64 h76 h78 h84 h90 h93 h104 h116 h117 h118 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s15735 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5529 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1195,(R u127 Z2430 127),Z4476⟩,⟨⟨(R u71 Z324 71),(R (R Z6864 u40 40) u104 104),(R u71 Z324 71),(R u71 Z324 71)⟩,Z1637,(R u116 Z2713 116),(R (R Z4973 u78 78) u93 93)⟩,⟨⟨Z609,Z7293,Z609,Z609⟩,(R u116 Z1858 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R Z5111 u84 84) u93 93) u117 117)⟩,⟨⟨Z880,(R (R Z7787 u40 40) u104 104),Z880,Z880⟩,Z2212,Z3789,(R (R Z5329 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5691,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u57 Z1242 57),Z2493,(R (R (R Z4917 u78 78) u84 84) u117 117)⟩,⟨⟨(R u71 Z363 71),Z6925,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u65 Z1703 65),(R u127 Z2859 127),(R Z5002 u78 78)⟩,⟨⟨(R u7 Z714 7),Z7454,(R u7 Z714 7),(R u7 Z714 7)⟩,(R (R (R Z1950 u40 40) u46 46) u54 54),Z3333,(R (R Z5188 u84 84) u117 117)⟩,⟨(R Z968 u84 84),Z2243,Z3861,(R Z5356 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z6715,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1388,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z4937 u78 78) u90 90)⟩,⟨⟨Z459,(R (R (R Z6996 u28 28) u40 40) u104 104),Z459,Z459⟩,Z1753,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5031 u78 78)⟩,⟨⟨Z758,Z7549,Z758,Z758⟩,(R u71 Z2021 71),Z3519,Z5216⟩,⟨Z1077,(R u76 Z2277 76),(R (R Z4068 u78 78) u93 93),(R Z5379 u90 90)⟩⟩,⟨⟨⟨Z247,(R (R Z6788 u40 40) u104 104),Z247,Z247⟩,(R u62 (R u30 Z1513 30) 62),(R u116 Z2648 116),(R Z4955 u78 78)⟩,⟨⟨(R u76 Z579 76),(R (R Z7077 u40 40) u104 104),(R u76 Z579 76),(R u76 Z579 76)⟩,Z1799,(R u57 Z3020 57),(R (R Z5076 u84 84) u90 90)⟩,⟨⟨(R u1 Z817 1),(R Z7633 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u121 Z2128 121),Z3735,Z5293⟩,⟨(R u7 Z1141 7),(R Z2342 u125 125),(R Z4264 u90 90),(R Z5422 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5552 u93 93),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1206,(R u127 Z2439 127),Z4616⟩,⟨⟨(R u71 Z330 71),Z6888,(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1653 u94 94),(R u116 (R Z2717 u84 84) 116),(R (R Z4977 u78 78) u93 93)⟩,⟨⟨(R Z651 u93 93),Z7301,(R Z651 u93 93),(R Z651 u93 93)⟩,Z1871,(R Z3120 u128 128),(R Z5136 u84 84)⟩,⟨⟨Z909,(R (R Z7809 u40 40) u104 104),Z909,Z909⟩,Z2222,Z3806,(R (R Z5333 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5745,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1282 u90 90) u93 93),(R (R Z2505 u104 104) u128 128),(R (R Z4923 u78 78) u93 93)⟩,⟨⟨(R u1 Z389 1),Z6933,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1718,(R Z2874 u117 117),(R Z5006 u78 78)⟩,⟨⟨(R u7 Z725 7),(R (R Z7479 u40 40) u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1973 u104 104) u118 118),Z3352,(R Z5196 u90 90)⟩,⟨Z976,Z2248,Z3868,(R Z5361 u90 90)⟩⟩,⟨⟨⟨(R Z162 u12 12),Z6741,(R Z162 u12 12),(R Z162 u12 12)⟩,Z1393,Z2596,(R (R Z4941 u78 78) u90 90)⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z7054,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,Z1757,(R u121 Z2953 121),(R Z5039 u78 78)⟩,⟨⟨(R Z779 u12 12),Z7581,(R Z779 u12 12),(R Z779 u12 12)⟩,Z2083,Z3572,(R Z5228 u93 93)⟩,⟨(R u30 Z1093 30),(R u76 Z2283 76),(R (R Z4107 u78 78) u117 117),(R Z5387 u90 90)⟩⟩,⟨⟨⟨Z289,(R Z6808 u28 28),Z289,Z289⟩,(R u62 (R u30 Z1519 30) 62),Z2658,(R Z4959 u78 78)⟩,⟨⟨(R u76 Z586 76),Z7181,(R u76 Z586 76),(R u76 Z586 76)⟩,Z1815,(R u57 Z3033 57),(R (R Z5080 u84 84) u90 90)⟩,⟨⟨(R u65 Z847 65),(R Z7693 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2162 u46 46) u58 58),Z3756,(R Z5315 u90 90)⟩,⟨(R u7 Z1149 7),(R Z2347 u125 125),(R Z4284 u90 90),Z5464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5579 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1222,(R u127 Z2446 127),(R (R Z4906 u78 78) u84 84)⟩,⟨⟨Z334,(R (R Z6896 u40 40) u104 104),Z334,Z334⟩,(R (R Z1658 u94 94) u128 128),(R (R Z2741 u54 54) u61 61),(R Z4992 u78 78)⟩,⟨⟨Z657,(R (R Z7378 u40 40) u104 104),Z657,Z657⟩,Z1919,(R u127 Z3257 127),(R Z5155 u84 84)⟩,⟨⟨(R Z915 u90 90),(R (R Z7824 u40 40) u104 104),(R Z915 u90 90),(R Z915 u90 90)⟩,Z2233,Z3828,(R (R Z5337 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5794,(R u65 Z71 65),(R u65 Z71 65)⟩,(R Z1364 u28 28),(R u57 Z2518 57),(R Z4927 u78 78)⟩,⟨⟨(R u65 Z421 65),(R (R Z6941 u40 40) u104 104),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1729,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R Z5010 u78 78)⟩,⟨⟨(R u71 Z740 71),Z7497,(R u71 Z740 71),(R u71 Z740 71)⟩,Z1977,Z3386,(R Z5200 u90 90)⟩,⟨Z1023,Z2256,(R Z4053 u78 78),(R Z5366 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6757,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u76 Z1439 76),(R Z2635 u52 52),(R (R Z4945 u78 78) u90 90)⟩,⟨⟨(R u76 Z529 76),Z7061,(R u76 Z529 76),(R u76 Z529 76)⟩,Z1761,(R u121 Z2961 121),(R (R Z5059 u84 84) u93 93)⟩,⟨⟨(R u76 Z791 76),(R Z7594 u28 28),(R u76 Z791 76),(R u76 Z791 76)⟩,(R u121 Z2112 121),Z3672,Z5248⟩,⟨(R Z1123 u94 94),(R u76 Z2288 76),(R (R Z4128 u84 84) u90 90),(R Z5395 u90 90)⟩⟩,⟨⟨⟨Z296,(R Z6829 u28 28),Z296,Z296⟩,(R u127 Z1586 127),(R u116 Z2694 116),(R Z4964 u78 78)⟩,⟨⟨(R u76 Z591 76),Z7204,(R u76 Z591 76),(R u76 Z591 76)⟩,Z1820,(R u127 (R u121 Z3055 121) 127),(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z7738 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,Z2177,Z3762,(R Z5319 u90 90)⟩,⟨(R u71 Z1165 71),(R u126 Z2386 126),(R (R Z4300 u90 90) u117 117),Z5476⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z5670,(R u1 Z36 1),(R u1 Z36 1)⟩,(R Z1229 u84 84),(R (R Z2477 u46 46) u64 64),(R (R Z4911 u78 78) u84 84)⟩,⟨⟨(R u7 Z340 7),(R (R Z6912 u40 40) u104 104),(R u7 Z340 7),(R u7 Z340 7)⟩,(R u65 Z1695 65),Z2828,(R Z4997 u78 78)⟩,⟨⟨(R u30 Z669 30),Z7412,(R u30 Z669 30),(R u30 Z669 30)⟩,(R Z1923 u117 117),(R (R u127 (R Z3261 u125 125) 127) u128 128),(R Z5170 u84 84)⟩,⟨Z958,Z2239,Z3835,(R Z5352 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5812 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1373,(R u121 Z2547 121),(R Z4931 u78 78)⟩,⟨⟨(R u65 Z428 65),(R Z6972 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1746,(R u57 Z2940 57),(R Z5016 u78 78)⟩,⟨⟨(R u71 Z748 71),(R Z7524 u28 28),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u7 Z1997 7),Z3470,(R Z5206 u90 90)⟩,⟨(R (R Z1073 u93 93) u117 117),Z2271,(R (R Z4059 u78 78) u90 90),(R Z5373 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6779,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u62 (R u30 Z1504 30) 62),(R u116 Z2643 116),(R (R Z4949 u78 78) u90 90)⟩,⟨⟨(R u76 Z574 76),Z7069,(R u76 Z574 76),(R u76 Z574 76)⟩,Z1765,(R u126 (R u121 Z2992 121) 126),(R Z5071 u84 84)⟩,⟨⟨(R u76 Z803 76),(R (R Z7607 u40 40) u104 104),(R u76 Z803 76),(R u76 Z803 76)⟩,(R u121 Z2121 121),Z3712,Z5270⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z2318 u46 46) u61 61),(R Z4256 u90 90),(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z6843 u28 28) u40 40) u104 104),(R u71 Z318 71),(R u71 Z318 71)⟩,(R u127 Z1598 127),(R u116 Z2703 116),(R (R Z4969 u78 78) u93 93)⟩,⟨⟨(R u76 Z595 76),(R Z7254 u28 28),(R u76 Z595 76),(R u76 Z595 76)⟩,(R (R Z1839 u40 40) u52 52),(R u121 Z3059 121),(R Z5096 u84 84)⟩,⟨⟨Z868,(R (R (R Z7759 u28 28) u40 40) u104 104),Z868,Z868⟩,Z2186,Z3778,(R Z5324 u90 90)⟩,⟨(R u71 Z1172 71),Z2401,(R Z4372 u93 93),Z5492⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5530 u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,Z1201,(R u127 Z2433 127),Z4508⟩,⟨⟨(R u71 Z325 71),(R (R Z6874 u40 40) u104 104),(R u71 Z325 71),(R u71 Z325 71)⟩,Z1638,(R u116 (R Z2714 u84 84) 116),(R (R Z4974 u78 78) u93 93)⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z7294,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,(R u116 Z1860 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z5112 u84 84) u93 93)⟩,⟨⟨Z882,Z7797,Z882,Z882⟩,Z2216,Z3801,(R (R Z5330 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5703 u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,(R u57 Z1248 57),(R (R Z2501 u104 104) u128 128),(R (R Z4919 u78 78) u84 84)⟩,⟨⟨(R u71 Z366 71),Z6926,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u65 Z1704 65),(R u127 Z2860 127),(R Z5003 u78 78)⟩,⟨⟨(R u7 Z716 7),Z7461,(R u7 Z716 7),(R u7 Z716 7)⟩,Z1959,Z3335,(R Z5193 u90 90)⟩,⟨Z969,Z2244,Z3862,(R Z5357 u90 90)⟩⟩,⟨⟨⟨Z141,Z6716,Z141,Z141⟩,Z1390,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z4938 u78 78) u90 90) u93 93)⟩,⟨⟨Z460,Z7009,Z460,Z460⟩,Z1754,(R u121 Z2949 121),(R Z5034 u78 78)⟩,⟨⟨Z762,(R (R Z7557 u40 40) u104 104),Z762,Z762⟩,(R u71 Z2022 71),Z3545,Z5220⟩,⟨Z1079,(R u76 Z2278 76),(R Z4076 u78 78),(R Z5380 u90 90)⟩⟩,⟨⟨⟨Z267,(R Z6796 u28 28),Z267,Z267⟩,(R u62 (R u30 Z1515 30) 62),(R u116 Z2649 116),(R Z4956 u78 78)⟩,⟨⟨(R u76 Z580 76),(R (R (R Z7132 u28 28) u40 40) u104 104),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1805,(R u57 Z3021 57),(R (R Z5077 u84 84) u90 90)⟩,⟨⟨(R u65 Z840 65),(R Z7649 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,Z2131,Z3737,Z5296⟩,⟨(R u7 Z1145 7),(R Z2344 u125 125),(R Z4271 u90 90),(R Z5429 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5554 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1210,(R u127 Z2441 127),Z4704⟩,⟨⟨(R u71 Z331 71),(R Z6891 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R (R Z1654 u94 94) u128 128),(R u116 (R Z2718 u84 84) 116),(R Z4979 u78 78)⟩,⟨⟨Z653,(R (R Z7302 u40 40) u104 104),Z653,Z653⟩,Z1879,(R (R u126 (R (R (R Z3210 u94 94) u118 118) u125 125) 126) u128 128),(R Z5146 u84 84)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z7818 u40 40) u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2223,Z3823,(R (R Z5334 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5754,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1358,(R (R Z2506 u104 104) u128 128),(R Z4924 u78 78)⟩,⟨⟨(R u1 Z398 1),(R Z6936 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1723,Z2878,(R Z5007 u78 78)⟩,⟨⟨(R u71 Z733 71),(R Z7491 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z1974 u104 104) u118 118),Z3373,(R Z5197 u90 90)⟩,⟨Z982,Z2250,Z3875,(R Z5363 u90 90)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z6748,(R u76 Z178 76),(R u76 Z178 76)⟩,(R u76 Z1426 76),(R u116 Z2602 116),(R (R Z4942 u78 78) u90 90)⟩,⟨⟨Z493,Z7055,Z493,Z493⟩,Z1758,(R u121 Z2955 121),(R (R Z5052 u78 78) u117 117)⟩,⟨⟨(R Z780 u12 12),Z7584,(R Z780 u12 12),(R Z780 u12 12)⟩,(R u57 Z2086 57),Z3653,(R Z5232 u93 93)⟩,⟨Z1103,(R u76 Z2284 76),(R Z4116 u78 78),(R Z5388 u90 90)⟩⟩,⟨⟨⟨Z292,Z6811,Z292,Z292⟩,(R u62 (R u30 Z1520 30) 62),Z2659,(R Z4960 u78 78)⟩,⟨⟨(R u76 Z587 76),Z7184,(R u76 Z587 76),(R u76 Z587 76)⟩,Z1816,(R u57 Z3034 57),(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R u65 Z849 65),Z7705,(R u65 Z849 65),(R u65 Z849 65)⟩,Z2167,Z3758,(R Z5316 u90 90)⟩,⟨(R u71 Z1158 71),(R u126 Z2377 126),(R Z4292 u90 90),Z5466⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z5661,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1223,Z2449,(R (R (R Z4907 u78 78) u84 84) u93 93)⟩,⟨⟨(R u7 Z335 7),Z6903,(R u7 Z335 7),(R u7 Z335 7)⟩,(R u65 Z1689 65),(R (R Z2744 u54 54) u61 61),(R Z4993 u78 78)⟩,⟨⟨Z663,Z7398,Z663,Z663⟩,(R Z1920 u117 117),(R (R u127 (R Z3258 u125 125) 127) u128 128),(R Z5158 u84 84)⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z7826 u40 40) u104 104),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,Z2236,Z3829,(R (R Z5338 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z5797,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R Z1365 u28 28),(R u121 Z2535 121),(R Z4928 u78 78)⟩,⟨⟨(R u65 Z422 65),(R Z6949 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1741,(R u116 Z2911 116),(R Z5012 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z7502 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u7 Z1992 7),Z3388,(R Z5201 u90 90)⟩,⟨Z1044,Z2259,(R Z4055 u78 78),(R Z5367 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z6759 u40 40) u104 104),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R (R Z1442 u84 84) u90 90),(R Z2637 u52 52),(R (R Z4946 u78 78) u90 90)⟩,⟨⟨Z535,Z7062,Z535,Z535⟩,Z1762,(R u121 Z2962 121),(R Z5060 u84 84)⟩,⟨⟨Z794,Z7598,Z794,Z794⟩,(R u121 Z2115 121),Z3675,Z5251⟩,⟨(R (R Z1124 u94 94) u118 118),Z2289,(R Z4184 u84 84),(R Z5398 u90 90)⟩⟩,⟨⟨⟨(R Z297 u78 78),Z6832,(R Z297 u78 78),(R Z297 u78 78)⟩,(R u127 Z1588 127),(R u116 Z2695 116),(R (R Z4966 u78 78) u93 93)⟩,⟨⟨(R u76 Z592 76),Z7227,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1822,(R u127 (R u121 Z3056 121) 127),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨(R u65 Z856 65),(R (R (R Z7743 u28 28) u40 40) u104 104),(R u65 Z856 65),(R u65 Z856 65)⟩,Z2180,Z3763,(R Z5320 u90 90)⟩,⟨(R u71 Z1167 71),(R u126 Z2388 126),(R Z4304 u90 90),Z5479⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z5673,(R u1 Z38 1),(R u1 Z38 1)⟩,(R Z1231 u84 84),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R Z4912 u78 78) u84 84)⟩,⟨⟨(R u7 Z342 7),Z6918,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u65 Z1698 65),Z2829,(R (R Z4998 u78 78) u117 117)⟩,⟨⟨Z705,Z7416,Z705,Z705⟩,Z1931,Z3319,(R (R Z5174 u84 84) u117 117)⟩,⟨(R Z964 u84 84),Z2240,Z3858,(R Z5353 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5818,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1378,(R u121 Z2548 121),(R Z4932 u78 78)⟩,⟨⟨(R u65 Z430 65),Z6975,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1749,(R u57 Z2941 57),(R (R Z5017 u78 78) u117 117)⟩,⟨⟨(R u71 Z749 71),(R (R (R Z7526 u28 28) u40 40) u104 104),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u71 Z2016 71),Z3472,(R Z5208 u93 93)⟩,⟨(R (R Z1074 u93 93) u117 117),(R u76 Z2272 76),(R (R Z4060 u78 78) u90 90),(R Z5375 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6780,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u62 (R u30 Z1507 30) 62),(R u116 Z2644 116),(R (R Z4950 u78 78) u90 90)⟩,⟨⟨(R u76 Z575 76),(R Z7072 u28 28),(R u76 Z575 76),(R u76 Z575 76)⟩,Z1773,(R u126 (R u121 Z2996 121) 126),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z804,(R (R Z7613 u40 40) u104 104),Z804,Z804⟩,(R u121 Z2123 121),Z3713,Z5275⟩,⟨(R u7 Z1132 7),(R (R Z2320 u46 46) u61 61),(R (R Z4258 u90 90) u93 93),(R Z5409 u90 90)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6844 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,(R Z1600 u93 93),(R u116 Z2704 116),(R (R Z4970 u78 78) u93 93)⟩,⟨⟨(R u76 Z596 76),(R (R Z7267 u40 40) u104 104),(R u76 Z596 76),(R u76 Z596 76)⟩,(R (R Z1844 u40 40) u52 52),(R u121 Z3060 121),(R (R Z5103 u84 84) u93 93)⟩,⟨⟨Z875,(R (R (R Z7760 u28 28) u40 40) u104 104),Z875,Z875⟩,Z2188,Z3780,(R Z5325 u90 90)⟩,⟨(R u71 Z1174 71),Z2402,(R Z4403 u93 93),Z5501⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5542 u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1203,(R u127 Z2435 127),Z4548⟩,⟨⟨(R u71 Z326 71),(R (R Z6875 u40 40) u104 104),(R u71 Z326 71),(R u71 Z326 71)⟩,Z1640,(R u116 (R Z2715 u84 84) 116),(R (R (R Z4975 u78 78) u93 93) u117 117)⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z7297 u28 28),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,(R u116 Z1864 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5121 u84 84)⟩,⟨⟨Z887,(R (R Z7798 u40 40) u104 104),Z887,Z887⟩,Z2217,Z3803,(R (R Z5331 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5715,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u121 Z1276 121),(R Z2503 u128 128),(R (R Z4921 u78 78) u90 90)⟩,⟨⟨(R u71 Z368 71),(R (R Z6927 u40 40) u104 104),(R u71 Z368 71),(R u71 Z368 71)⟩,Z1706,(R u127 Z2868 127),(R Z5004 u78 78)⟩,⟨⟨(R u7 Z720 7),(R (R Z7463 u40 40) u104 104),(R u7 Z720 7),(R u7 Z720 7)⟩,Z1968,Z3337,(R (R Z5194 u90 90) u93 93)⟩,⟨Z971,Z2245,Z3863,(R Z5358 u90 90)⟩⟩,⟨⟨⟨Z157,Z6732,Z157,Z157⟩,Z1391,(R u116 Z2589 116),(R (R Z4939 u78 78) u90 90)⟩,⟨⟨(R u76 Z470 76),(R (R Z7017 u40 40) u104 104),(R u76 Z470 76),(R u76 Z470 76)⟩,Z1755,(R u121 Z2951 121),(R Z5037 u78 78)⟩,⟨⟨Z773,Z7571,Z773,Z773⟩,(R u71 Z2023 71),Z3546,(R Z5223 u93 93)⟩,⟨Z1082,Z2280,(R Z4080 u78 78),(R Z5383 u90 90)⟩⟩,⟨⟨⟨Z268,Z6799,Z268,Z268⟩,(R u62 (R u30 Z1516 30) 62),Z2651,(R Z4957 u78 78)⟩,⟨⟨(R u76 Z581 76),(R (R Z7147 u40 40) u104 104),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1813,(R u57 Z3022 57),(R (R Z5078 u84 84) u90 90)⟩,⟨⟨(R u65 Z843 65),(R (R Z7668 u40 40) u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2157 u46 46) u58 58),Z3738,Z5301⟩,⟨(R u7 Z1146 7),(R Z2345 u125 125),(R Z4272 u90 90),Z5445⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5556 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1212,(R u127 Z2443 127),(R (R Z4904 u78 78) u84 84)⟩,⟨⟨(R u71 Z332 71),Z6894,(R u71 Z332 71),(R u71 Z332 71)⟩,(R (R Z1655 u94 94) u128 128),Z2735,(R Z4989 u78 78)⟩,⟨⟨Z654,Z7326,Z654,Z654⟩,Z1885,(R u127 Z3255 127),(R Z5148 u84 84)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z7822,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,Z2226,Z3824,(R (R Z5335 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5759,(R u65 Z69 65),(R u65 Z69 65)⟩,(R Z1362 u28 28),(R u57 Z2509 57),(R Z4925 u78 78)⟩,⟨⟨(R u65 Z415 65),Z6939,(R u65 Z415 65),(R u65 Z415 65)⟩,Z1724,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R Z5008 u78 78) u117 117)⟩,⟨⟨(R u71 Z736 71),Z7494,(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z1975 u118 118),Z3382,(R Z5198 u90 90)⟩,⟨(R (R Z992 u28 28) u52 52),Z2253,Z3881,(R Z5364 u90 90)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z6752,(R u76 Z185 76),(R u76 Z185 76)⟩,Z1427,(R Z2611 u118 118),(R (R Z4943 u78 78) u90 90)⟩,⟨⟨(R Z514 u12 12),Z7057,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1759,(R u121 Z2956 121),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨(R Z783 u12 12),(R (R (R Z7592 u28 28) u40 40) u104 104),(R Z783 u12 12),(R Z783 u12 12)⟩,(R u57 Z2089 57),Z3656,Z5241⟩,⟨Z1105,(R u76 Z2286 76),(R (R Z4125 u84 84) u90 90),(R Z5390 u90 90)⟩⟩,⟨⟨⟨(R Z294 u78 78),(R (R Z6813 u40 40) u104 104),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1553,Z2665,(R Z4961 u78 78)⟩,⟨⟨(R u76 Z588 76),Z7195,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1817,(R u127 (R u121 Z3045 121) 127),(R (R Z5083 u84 84) u90 90)⟩,⟨⟨(R u65 Z851 65),(R (R Z7707 u40 40) u104 104),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2171,Z3759,(R Z5317 u90 90)⟩,⟨(R u71 Z1161 71),(R u126 Z2380 126),(R Z4295 u90 90),Z5471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5663,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1224,Z2454,(R (R Z4909 u78 78) u84 84)⟩,⟨⟨(R u7 Z336 7),Z6905,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u65 Z1692 65),Z2825,(R Z4994 u78 78)⟩,⟨⟨(R u30 Z664 30),Z7400,(R u30 Z664 30),(R u30 Z664 30)⟩,(R Z1921 u117 117),(R (R u127 (R Z3259 u125 125) 127) u128 128),(R Z5163 u84 84)⟩,⟨⟨Z926,(R (R Z7834 u40 40) u104 104),Z926,Z926⟩,Z2237,Z3830,(R Z5346 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5800,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1366 u28 28),(R u121 Z2541 121),(R Z4929 u78 78)⟩,⟨⟨(R u65 Z424 65),(R (R Z6966 u40 40) u104 104),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1743,(R (R (R Z2928 u104 104) u118 118) u128 128),(R Z5013 u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z7512 u28 28),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u7 Z1993 7),Z3427,(R Z5203 u90 90)⟩,⟨Z1050,Z2269,(R (R Z4057 u78 78) u90 90),(R Z5368 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6764,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u30 Z1453 30),(R u116 Z2640 116),(R (R Z4947 u78 78) u90 90)⟩,⟨⟨Z538,(R (R Z7063 u40 40) u104 104),Z538,Z538⟩,Z1763,(R u121 Z2963 121),(R Z5062 u84 84)⟩,⟨⟨(R u76 Z801 76),Z7605,(R u76 Z801 76),(R u76 Z801 76)⟩,(R u121 Z2117 121),Z3707,Z5256⟩,⟨(R (R Z1126 u94 94) u118 118),Z2310,(R Z4192 u90 90),(R Z5400 u90 90)⟩⟩,⟨⟨⟨(R Z298 u78 78),(R (R Z6834 u40 40) u104 104),(R Z298 u78 78),(R Z298 u78 78)⟩,(R u127 Z1589 127),(R u116 Z2697 116),(R (R Z4967 u78 78) u93 93)⟩,⟨⟨(R u76 Z593 76),Z7241,(R u76 Z593 76),(R u76 Z593 76)⟩,Z1827,(R u127 (R u121 Z3057 121) 127),(R Z5089 u84 84)⟩,⟨⟨Z859,(R (R (R Z7749 u28 28) u40 40) u104 104),Z859,Z859⟩,Z2183,Z3775,(R Z5321 u90 90)⟩,⟨(R u71 Z1169 71),(R u126 Z2391 126),(R Z4308 u90 90),Z5481⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z5678,(R u1 Z39 1),(R u1 Z39 1)⟩,(R Z1233 u84 84),Z2481,(R (R Z4914 u78 78) u84 84)⟩,⟨⟨(R u71 Z361 71),Z6919,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u65 Z1700 65),(R Z2849 u63 63),(R Z4999 u78 78)⟩,⟨⟨(R u7 Z710 7),Z7437,(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R Z1945 u40 40) u46 46) u54 54),Z3324,(R Z5176 u84 84)⟩,⟨(R Z966 u84 84),Z2241,Z3859,(R Z5354 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z5845,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1379,(R Z2556 u117 117),(R Z4934 u78 78)⟩,⟨⟨(R u65 Z431 65),Z6976,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1750,(R u57 Z2945 57),(R Z5022 u78 78)⟩,⟨⟨(R u71 Z751 71),(R (R Z7541 u40 40) u104 104),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u71 Z2018 71),Z3489,Z5211⟩,⟨(R (R Z1075 u93 93) u117 117),Z2273,(R (R Z4066 u78 78) u93 93),(R Z5376 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6782,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R u62 (R u30 Z1509 30) 62),(R u116 Z2645 116),(R (R Z4952 u78 78) u93 93)⟩,⟨⟨(R u76 Z577 76),Z7075,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1793,(R u126 (R u121 Z2997 121) 126),(R (R (R Z5074 u84 84) u90 90) u93 93)⟩,⟨⟨(R Z808 u78 78),Z7615,(R Z808 u78 78),(R Z808 u78 78)⟩,(R u121 Z2125 121),Z3716,Z5280⟩,⟨(R u7 Z1135 7),Z2322,(R (R Z4259 u90 90) u93 93),(R Z5410 u90 90)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z6851 u40 40) u104 104),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1606,(R u116 Z2706 116),(R (R Z4971 u78 78) u93 93)⟩,⟨⟨(R u76 Z597 76),(R (R Z7273 u40 40) u104 104),(R u76 Z597 76),(R u76 Z597 76)⟩,(R u116 Z1847 116),Z3071,(R (R Z5106 u84 84) u93 93)⟩,⟨⟨Z877,(R (R Z7771 u40 40) u104 104),Z877,Z877⟩,Z2207,Z3782,(R (R Z5327 u90 90) u93 93)⟩,⟨(R u71 Z1175 71),Z2408,(R Z4416 u93 93),(R Z5521 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R Z5544 u93 93),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1205,(R u127 Z2437 127),Z4584⟩,⟨⟨(R u71 Z329 71),Z6887,(R u71 Z329 71),(R u71 Z329 71)⟩,Z1649,(R u116 (R Z2716 u84 84) 116),(R (R Z4976 u78 78) u93 93)⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z7300,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,(R Z1866 u104 104),(R u116 Z3117 116),(R (R Z5123 u84 84) u117 117)⟩,⟨⟨Z897,(R (R Z7808 u40 40) u104 104),Z897,Z897⟩,Z2220,Z3805,(R (R Z5332 u90 90) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5723,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u121 Z1277 121),(R (R Z2504 u104 104) u128 128),(R Z4922 u78 78)⟩,⟨⟨(R Z386 u104 104),Z6932,(R Z386 u104 104),(R Z386 u104 104)⟩,Z1712,(R u127 Z2869 127),(R Z5005 u78 78)⟩,⟨⟨(R u7 Z723 7),(R (R Z7469 u40 40) u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1971 u104 104) u118 118),Z3351,(R Z5195 u90 90)⟩,⟨Z973,Z2247,Z3866,(R Z5360 u90 90)⟩⟩,⟨⟨⟨Z160,Z6733,Z160,Z160⟩,Z1392,(R u116 Z2590 116),(R (R Z4940 u78 78) u90 90)⟩,⟨⟨(R u76 Z481 76),(R (R Z7027 u40 40) u104 104),(R u76 Z481 76),(R u76 Z481 76)⟩,Z1756,(R u121 Z2952 121),(R (R Z5038 u78 78) u117 117)⟩,⟨⟨Z774,(R Z7578 u28 28),Z774,Z774⟩,(R Z2024 u104 104),Z3550,(R Z5224 u93 93)⟩,⟨Z1088,(R u76 Z2281 76),(R Z4087 u78 78),(R Z5385 u90 90)⟩⟩,⟨⟨⟨Z285,(R (R Z6801 u40 40) u104 104),Z285,Z285⟩,(R u62 (R u30 Z1518 30) 62),Z2655,(R Z4958 u78 78)⟩,⟨⟨(R u76 Z582 76),(R (R Z7158 u40 40) u104 104),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1814,(R u57 Z3032 57),(R (R Z5079 u84 84) u90 90)⟩,⟨⟨(R u65 Z845 65),Z7672,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z2159 u46 46) u58 58),Z3754,(R (R Z5313 u90 90) u93 93)⟩,⟨(R u7 Z1148 7),(R Z2346 u125 125),(R Z4280 u90 90),Z5462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5557 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,Z1217,(R u127 Z2444 127),(R (R (R Z4905 u78 78) u84 84) u90 90)⟩,⟨⟨(R u71 Z333 71),Z6895,(R u71 Z333 71),(R u71 Z333 71)⟩,(R (R Z1656 u94 94) u128 128),(R (R Z2740 u54 54) u61 61),(R Z4991 u78 78)⟩,⟨⟨(R u30 Z655 30),(R Z7359 u28 28),(R u30 Z655 30),(R u30 Z655 30)⟩,Z1898,(R u127 Z3256 127),(R Z5150 u84 84)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z7823 u40 40) u104 104),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,Z2230,Z3827,(R (R (R Z5336 u90 90) u93 93) u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5772,(R u65 Z70 65),(R u65 Z70 65)⟩,(R Z1363 u28 28),(R u57 Z2512 57),(R Z4926 u78 78)⟩,⟨⟨(R u65 Z418 65),Z6940,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1726,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z5009 u78 78)⟩,⟨⟨(R u71 Z739 71),(R (R Z7496 u40 40) u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z1976 u104 104) u118 118),Z3384,(R Z5199 u90 90)⟩,⟨(R (R Z996 u28 28) u52 52),Z2254,(R (R Z4051 u78 78) u84 84),(R Z5365 u90 90)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z6753,(R Z190 u84 84),(R Z190 u84 84)⟩,(R u76 Z1430 76),Z2613,(R (R Z4944 u78 78) u90 90)⟩,⟨⟨(R u76 Z523 76),(R Z7058 u28 28),(R u76 Z523 76),(R u76 Z523 76)⟩,Z1760,(R u121 Z2957 121),(R Z5058 u84 84)⟩,⟨⟨(R u76 Z790 76),(R Z7593 u28 28),(R u76 Z790 76),(R u76 Z790 76)⟩,(R u57 Z2095 57),Z3658,Z5247⟩,⟨Z1114,(R u76 Z2287 76),(R (R Z4127 u84 84) u90 90),(R Z5392 u90 90)⟩⟩,⟨⟨⟨(R Z295 u78 78),Z6814,(R Z295 u78 78),(R Z295 u78 78)⟩,Z1554,(R u116 Z2693 116),(R (R Z4962 u78 78) u117 117)⟩,⟨⟨(R u76 Z590 76),Z7203,(R u76 Z590 76),(R u76 Z590 76)⟩,Z1818,(R u121 Z3047 121),(R (R (R Z5084 u84 84) u90 90) u117 117)⟩,⟨⟨(R u65 Z853 65),(R (R Z7713 u40 40) u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2173,Z3760,(R Z5318 u90 90)⟩,⟨(R u71 Z1163 71),(R u126 Z2382 126),(R Z4296 u90 90),Z5474⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z5665,(R u65 Z34 65),(R u65 Z34 65)⟩,Z1228,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R Z4910 u78 78) u84 84)⟩,⟨⟨(R u7 Z339 7),Z6906,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u65 Z1694 65),Z2826,(R Z4995 u78 78)⟩,⟨⟨(R u30 Z666 30),Z7404,(R u30 Z666 30),(R u30 Z666 30)⟩,(R Z1922 u117 117),(R (R u127 (R Z3260 u125 125) 127) u128 128),(R Z5165 u84 84)⟩,⟨Z954,Z2238,Z3833,(R Z5350 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5809,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1372,(R u121 Z2542 121),(R Z4930 u78 78)⟩,⟨⟨(R u65 Z427 65),Z6967,(R u65 Z427 65),(R u65 Z427 65)⟩,Z1744,(R u57 Z2939 57),(R Z5014 u78 78)⟩,⟨⟨(R u71 Z746 71),Z7515,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u7 Z1995 7),Z3469,(R Z5205 u90 90)⟩,⟨(R Z1072 u117 117),Z2270,(R (R Z4058 u78 78) u90 90),(R Z5370 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z6774 u40 40) u104 104),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,Z1461,(R u116 Z2642 116),(R (R (R Z4948 u78 78) u90 90) u117 117)⟩,⟨⟨Z545,Z7068,Z545,Z545⟩,Z1764,(R (R u121 Z2964 121) u125 125),(R Z5064 u84 84)⟩,⟨⟨(R u76 Z802 76),Z7606,(R u76 Z802 76),(R u76 Z802 76)⟩,(R u121 Z2119 121),Z3708,Z5263⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z2316 u46 46) u61 61),(R Z4200 u93 93),(R Z5401 u90 90)⟩⟩,⟨⟨⟨(R u7 Z317 7),Z6835,(R u7 Z317 7),(R u7 Z317 7)⟩,(R u127 Z1597 127),(R u116 Z2700 116),(R (R Z4968 u78 78) u93 93)⟩,⟨⟨(R u76 Z594 76),Z7244,(R u76 Z594 76),(R u76 Z594 76)⟩,Z1833,(R u121 Z3058 121),(R Z5095 u84 84)⟩,⟨⟨Z864,(R (R (R Z7754 u28 28) u40 40) u104 104),Z864,Z864⟩,Z2185,Z3776,(R Z5322 u90 90)⟩,⟨(R u71 Z1171 71),(R Z2396 u78 78),Z4364,Z5491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z5685,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u57 Z1239 57),Z2487,(R (R Z4915 u78 78) u84 84)⟩,⟨⟨(R u71 Z362 71),(R Z6922 u28 28),(R u71 Z362 71),(R u71 Z362 71)⟩,(R u65 Z1701 65),(R u127 Z2856 127),(R Z5000 u78 78)⟩,⟨⟨(R u7 Z713 7),(R (R Z7439 u40 40) u104 104),(R u7 Z713 7),(R u7 Z713 7)⟩,(R (R (R Z1948 u40 40) u46 46) u54 54),Z3326,(R Z5181 u84 84)⟩,⟨(R Z967 u84 84),Z2242,Z3860,(R Z5355 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6713,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1386,Z2560,(R Z4935 u78 78)⟩,⟨⟨Z440,(R Z6982 u28 28),Z440,Z440⟩,Z1752,(R u57 Z2947 57),(R Z5027 u78 78)⟩,⟨⟨Z754,(R (R Z7547 u40 40) u104 104),Z754,Z754⟩,(R u71 Z2019 71),Z3512,Z5213⟩,⟨Z1076,(R u76 Z2275 76),(R (R Z4067 u78 78) u93 93),(R Z5377 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6786,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u62 (R u30 Z1510 30) 62),(R u116 Z2646 116),(R Z4954 u78 78)⟩,⟨⟨(R u76 Z578 76),Z7076,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1796,Z3018,(R (R Z5075 u84 84) u90 90)⟩,⟨⟨Z811,(R (R Z7623 u40 40) u104 104),Z811,Z811⟩,(R u121 Z2126 121),Z3719,Z5287⟩,⟨(R u7 Z1139 7),Z2323,(R (R Z4260 u90 90) u93 93),(R Z5421 u93 93)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R (R Z6858 u40 40) u104 104),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1614,(R u116 Z2709 116),(R (R Z4972 u78 78) u93 93)⟩,⟨⟨(R u76 Z598 76),(R (R Z7278 u40 40) u104 104),(R u76 Z598 76),(R u76 Z598 76)⟩,(R u116 Z1854 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z5110 u84 84) u93 93)⟩,⟨⟨Z879,(R (R Z7777 u40 40) u104 104),Z879,Z879⟩,Z2210,Z3784,(R (R Z5328 u90 90) u93 93)⟩,⟨Z1182,(R Z2425 u63 63),Z4472,(R Z5523 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15735 ok15735)
