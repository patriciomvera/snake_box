import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s10343 : Store4 := (node (node (node (node (node (lf 155653) (lf 14430134419) (lf 7010456379322219577356) (lf 155653)) (node (lf 10404224882845128286226) (lf 61029808136231) (lf 738678305187987488) (lf 10404224882845128286226)) (node (lf 128655344099490) (lf 3277083) (lf 128655344099490) (lf 128655344099490)) (node (lf 117111747289283) (lf 117661435084876) (lf 117111747289283) (lf 117111747289283))) (node (node (lf 1638537) (lf 1761481) (lf 792710507210866700) (lf 1638537)) (node (lf 121506572181645) (lf 15906726117) (lf 909815090625691680) (lf 121506572181645)) (node (lf 7449468971) (lf 3342663) (lf 7449468971) (lf 7449468971)) (node (lf 40136939708425) (lf 675614716265152520) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 3288473609) (lf 14832853205) (lf 720657308937617428) (lf 3288473609)) (node (lf 270365) (lf 16040960177) (lf 111056043720774) (lf 270365)) (node (lf 1351829) (lf 3342697) (lf 1351829) (lf 1351829)) (node (lf 1053962173398212802) (lf 855758702970912776) (lf 1053962173398212802) (lf 1053962173398212802))) (node (node (lf 12013756563) (lf 15504023779) (lf 6493992586751244533782) (lf 12013756563)) (node (lf 15369281699) (lf 1949886) (lf 15369281699) (lf 15369281699)) (node (lf 12685107357) (lf 7822194192156302082076) (lf 12685107357) (lf 12685107357)) (node (lf 6375989323) (lf 7010429357724455305228) (lf 6375989323) (lf 6375989323)))) (node (node (node (lf 548899) (lf 186922681647172) (lf 6125039685380314759180) (lf 548899)) (node (lf 120409073868947) (lf 15973802150) (lf 7231889376796291186720) (lf 120409073868947)) (node (lf 26941055082509) (lf 3162407) (lf 26941055082509) (lf 26941055082509)) (node (lf 954875284611965122) (lf 6051162634893771505672) (lf 954875284611965122) (lf 954875284611965122))) (node (node (lf 9887652997286160605188) (lf 52232909840411) (lf 6493929535256949604372) (lf 9887652997286160605188)) (node (lf 8117414157133615939724) (lf 15906676941) (lf 8191264183819008819232) (lf 8117414157133615939724)) (node (lf 11879678096) (lf 3342673) (lf 11879678096) (lf 11879678096)) (node (lf 57729796874309) (lf 6272613635771236352008) (lf 57729796874309) (lf 57729796874309))) (node (node (lf 5436219409) (lf 14832803997) (lf 792714903646765076) (lf 5436219409)) (node (lf 1335331) (lf 1666396739890462770) (lf 1335331) (lf 1335331)) (node (lf 7986470951) (lf 3482023) (lf 7986470951) (lf 7986470951)) (node (lf 44535388872717) (lf 882780300735184904) (lf 44535388872717) (lf 44535388872717))) (node (node (lf 14295474325) (lf 15504007363) (lf 792716003158392854) (lf 14295474325)) (node (lf 1368226) (lf 3178761) (lf 1368226) (lf 1368226)) (node (lf 1564735) (lf 8633995046589074866204) (lf 1564735) (lf 1564735)) (node (lf 14966972619) (lf 666609716033650700) (lf 14966972619) (lf 14966972619)))) (node (node (node (lf 13020446866) (lf 14295802005) (lf 7453205258689818394636) (lf 13020446866)) (node (lf 119859250946194) (lf 1925227) (lf 7231916398394055458848) (lf 119859250946194)) (node (lf 130304007577741) (lf 3195179) (lf 130304007577741) (lf 130304007577741)) (node (lf 1026937276964864197) (lf 7453115184498247565320) (lf 1026937276964864197) (lf 1026937276964864197))) (node (node (lf 385055) (lf 1558295504352788506) (lf 7010456383720266088468) (lf 385055)) (node (lf 2214846487) (lf 13503516619794991923246) (lf 765702103586127908) (lf 2214846487)) (node (lf 1466515) (lf 3359067) (lf 1466515) (lf 1466515)) (node (lf 13490495625) (lf 720650712538939400) (lf 13490495625) (lf 13490495625))) (node (node (lf 10805715081) (lf 1576312102422429726) (lf 909808493958610964) (lf 10805715081)) (node (lf 12013838499) (lf 15168323762) (lf 12013838499) (lf 12013838499)) (node (lf 1414164371814629418) (lf 3187075) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1062962225558880396) (lf 74773770665992) (lf 1062962225558880396) (lf 1062962225558880396))) (node (node (lf 1237138) (lf 125909316706469) (lf 882787997316579350) (lf 1237138)) (node (lf 1400875) (lf 3293453) (lf 1400875) (lf 1400875)) (node (lf 4765294659) (lf 1671244) (lf 4765294659) (lf 4765294659)) (node (lf 1513254010252492816) (lf 5903633720499123699724) (lf 1513254010252492816) (lf 1513254010252492816)))) (node (node (node (lf 1188989885118226436) (lf 12618104422856248672278) (lf 738667311682322444) (lf 1188989885118226436)) (node (lf 18143888187405) (lf 131407411962059) (lf 855771897110446112) (lf 18143888187405)) (node (lf 4228259887) (lf 3350935) (lf 4228259887) (lf 4228259887)) (node (lf 12027736550504854511682) (lf 6493920521460625080328) (lf 12027736550504854511682) (lf 12027736550504854511682))) (node (node (lf 1687696) (lf 122610245001371) (lf 6125039689778361270292) (lf 1687696)) (node (lf 6375596059) (lf 1958119) (lf 96764003221552) (lf 6375596059)) (node (lf 1466533) (lf 3318163) (lf 1466533) (lf 1466533)) (node (lf 981897982156300482) (lf 738665110377365512) (lf 981897982156300482) (lf 981897982156300482))) (node (node (lf 10403094675) (lf 14967038159) (lf 6493974572352735019030) (lf 10403094675)) (node (lf 15235080355) (lf 1810621) (lf 15235080355) (lf 15235080355)) (node (lf 855787295844221082) (lf 1277980) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 5436465227) (lf 6051198665889813790732) (lf 5436465227) (lf 5436465227))) (node (node (lf 1543675913) (lf 129757741613220) (lf 7231844337501482516506) (lf 1543675913)) (node (lf 102266125508770) (lf 3260687) (lf 102266125508770) (lf 102266125508770)) (node (lf 15235326147) (lf 1867876) (lf 15235326147) (lf 15235326147)) (node (lf 14295916739) (lf 7231799293808627335180) (lf 14295916739) (lf 14295916739))))) (node (node (node (node (lf 286725) (lf 14698569923) (lf 7231817308207136849932) (lf 286725)) (node (lf 10404369013426501148690) (lf 131407143526567) (lf 738678306798600224) (lf 10404369013426501148690)) (node (lf 26941055131685) (lf 3293467) (lf 26941055131685) (lf 26941055131685)) (node (lf 125908377182403) (lf 5460866824533992112136) (lf 125908377182403) (lf 125908377182403))) (node (node (lf 13422952585) (lf 1745097) (lf 909804095509413900) (lf 13422952585)) (node (lf 6936696433977169445004) (lf 1941733) (lf 87966299504672) (lf 6936696433977169445004)) (node (lf 4228243495) (lf 3342667) (lf 4228243495) (lf 4228243495)) (node (lf 57729796874311) (lf 675614717875765256) (lf 57729796874311) (lf 57729796874311))) (node (node (lf 5435957257) (lf 14832853197) (lf 720657309608706068) (lf 5435957257)) (node (lf 10805805200) (lf 1949932) (lf 999910174259494982) (lf 10805805200)) (node (lf 103366039732372) (lf 3457387) (lf 103366039732372) (lf 103366039732372)) (node (lf 44535388921925) (lf 882780298453483528) (lf 44535388921925) (lf 44535388921925))) (node (node (lf 14161240211) (lf 15772459235) (lf 738672809240461334) (lf 14161240211)) (node (lf 15369347237) (lf 1818814) (lf 15369347237) (lf 15369347237)) (node (lf 1548461) (lf 8412490002516081475612) (lf 1548461) (lf 1548461)) (node (lf 7449731147) (lf 7231790286609372577804) (lf 7449731147) (lf 7449731147)))) (node (node (node (lf 1335443) (lf 14295916741) (lf 7010483400919983849484) (lf 1335443)) (node (lf 102265051635858) (lf 57731273498697) (lf 765699902281170976) (lf 102265051635858)) (node (lf 97318390292645) (lf 3227943) (lf 97318390292645) (lf 97318390292645)) (node (lf 1026932878649893058) (lf 6272523563778688778248) (lf 1026932878649893058) (lf 1026932878649893058))) (node (node (lf 94568470151309) (lf 50033349713947) (lf 675621313334919188) (lf 94568470151309)) (node (lf 8117414155484147122316) (lf 15906676909) (lf 909815092638990368) (lf 8117414155484147122316)) (node (lf 483379) (lf 3375445) (lf 483379) (lf 483379)) (node (lf 44535120437257) (lf 6493974564656153624584) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 9731940489) (lf 14832738461) (lf 7453367392674450538516) (lf 9731940489)) (node (lf 2886000675) (lf 1859795) (lf 2886000675) (lf 2886000675)) (node (lf 1396180759832051734) (lf 3424627) (lf 1396180759832051734) (lf 1396180759832051734)) (node (lf 121509793849541) (lf 74772159971336) (lf 121509793849541) (lf 121509793849541))) (node (node (lf 116558702747794) (lf 15504007331) (lf 855766399552307222) (lf 116558702747794)) (node (lf 15436406946) (lf 3227913) (lf 15436406946) (lf 15436406946)) (node (lf 516155) (lf 1409068) (lf 516155) (lf 516155)) (node (lf 16040714443) (lf 8191020978444014092300) (lf 16040714443) (lf 16040714443)))) (node (node (node (lf 872488965) (lf 990909030104334484) (lf 720652911562194956) (lf 872488965)) (node (lf 18143888236565) (lf 1630363545429098570) (lf 792721500045443104) (lf 18143888236565)) (node (lf 8707709976289488437388) (lf 3309867) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12027664488512367419458) (lf 630578719991365640) (lf 12027664488512367419458) (lf 12027664488512367419458))) (node (node (lf 647215) (lf 122610379350219) (lf 7231817312605183361044) (lf 647215)) (node (lf 4228128799) (lf 1648378493358686254) (lf 792723701350400036) (lf 4228128799)) (node (lf 12550824099) (lf 3440987) (lf 12550824099) (lf 12550824099)) (node (lf 13490487432) (lf 720650714149552136) (lf 13490487432) (lf 13490487432))) (node (node (lf 11879456905) (lf 12913148743045081579550) (lf 5903651740395191353366) (lf 11879456905)) (node (lf 15235063971) (lf 974935) (lf 15235063971) (lf 15235063971)) (node (lf 105016045559979) (lf 3219847) (lf 105016045559979) (lf 105016045559979)) (node (lf 1062970472097464460) (lf 5534689831825006821388) (lf 1062970472097464460) (lf 1062970472097464460))) (node (node (lf 14362534034) (lf 129757741859012) (lf 909809593470238742) (lf 14362534034)) (node (lf 58827831877675) (lf 3162383) (lf 58827831877675) (lf 58827831877675)) (node (lf 5033746499) (lf 1736788) (lf 5033746499) (lf 5033746499)) (node (lf 6107603027) (lf 6051207673089068548108) (lf 6107603027) (lf 6107603027)))) (node (node (node (lf 1179785) (lf 14967038103) (lf 7453232280287582666764) (lf 1179785)) (node (lf 1279039888305586188) (lf 131407411962027) (lf 882793492593016864) (lf 1279039888305586188)) (node (lf 7449485359) (lf 3162439) (lf 7449485359) (lf 7449485359)) (node (lf 1646665) (lf 666607517010395144) (lf 1646665) (lf 1646665))) (node (node (lf 1187857) (lf 999920078253867162) (lf 6493974571253223391252) (lf 1187857)) (node (lf 4228112407) (lf 1958095) (lf 107757508804676) (lf 4228112407)) (node (lf 1466517) (lf 3342687) (lf 1466517) (lf 1466517)) (node (lf 1053955576194228418) (lf 738665112659066888) (lf 1053955576194228418) (lf 1053955576194228418))) (node (node (lf 10403111059) (lf 122610177982670) (lf 7010483406417541988374) (lf 10403111059)) (node (lf 12013887651) (lf 15839494332) (lf 12013887651) (lf 12013887651)) (node (lf 846779546229620890) (lf 125354795368476) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 5436465223) (lf 6124985642184786214924) (lf 5436465223) (lf 5436465223))) (node (node (lf 2214780937) (lf 1892455) (lf 720660607472500762) (lf 2214780937)) (node (lf 128654404575394) (lf 3293455) (lf 128654404575394) (lf 128654404575394)) (node (lf 15235375299) (lf 1917034) (lf 15235375299) (lf 15235375299)) (node (lf 14295916691) (lf 7453160222693544607756) (lf 14295916691) (lf 14295916691))))) (node (node (node (node (lf 548869) (lf 14698569875) (lf 693631313126834188) (lf 548869)) (node (lf 102814874558611) (lf 15973802210) (lf 6272640670563140157472) (lf 102814874558611)) (node (lf 26941055131661) (lf 3326235) (lf 26941055131661) (lf 26941055131661)) (node (lf 125907840344261) (lf 5682227753418909384712) (lf 125907840344261) (lf 125907840344261))) (node (node (lf 1155085) (lf 14363033800) (lf 909804097522712588) (lf 1155085)) (node (lf 8117288054694580748428) (lf 1941709) (lf 87967910117408) (lf 8117288054694580748428)) (node (lf 7449468967) (lf 3178833) (lf 7449468967) (lf 7449468967)) (node (lf 44535120453641) (lf 5903651732698609958920) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 3288604689) (lf 14832853149) (lf 720657311219318804) (lf 3288604689)) (node (lf 1319068) (lf 1949872) (lf 6979977286) (lf 1319068)) (node (lf 4228276263) (lf 3285391) (lf 4228276263) (lf 4228276263)) (node (lf 44535388921869) (lf 7453367386077380771848) (lf 44535388921869) (lf 44535388921869))) (node (node (lf 10537312403) (lf 15369789635) (lf 6494019608349008805910) (lf 10537312403)) (node (lf 125355869642914) (lf 3187075) (lf 125355869642914) (lf 125355869642914)) (node (lf 1548445) (lf 7527109337371195686940) (lf 1548445) (lf 1548445)) (node (lf 6375989319) (lf 666609715362562060) (lf 6375989319) (lf 6375989319)))) (node (node (node (lf 1597587) (lf 14295916693) (lf 7231844329804901122060) (lf 1597587)) (node (lf 119857237680274) (lf 197919140266056) (lf 765699902952259616) (lf 119857237680274)) (node (lf 103915460059301) (lf 3309863) (lf 103915460059301) (lf 103915460059301)) (node (lf 1026937276696404162) (lf 6493884492663606050824) (lf 1026937276696404162) (lf 1026937276696404162))) (node (node (lf 112161729937549) (lf 1558297154224275530) (lf 675621314945531924) (lf 112161729937549)) (node (lf 8117414157133615890572) (lf 15906480301) (lf 999887084515360800) (lf 8117414157133615890572)) (node (lf 1532083) (lf 3473749) (lf 1532083) (lf 1532083)) (node (lf 57729259970569) (lf 7231844327605877866504) (lf 57729259970569) (lf 57729259970569))) (node (node (lf 10805715085) (lf 995415378645057692) (lf 882786896194338836) (lf 10805715085)) (node (lf 11208532131) (lf 1859763) (lf 11208532131) (lf 11208532131)) (node (lf 1531963) (lf 3252619) (lf 1531963) (lf 1531963)) (node (lf 1062970472097464516) (lf 74773770584072) (lf 1062970472097464516) (lf 1062970472097464516))) (node (node (lf 253975) (lf 8634112179769926238370) (lf 7453367393773962166294) (lf 253975)) (node (lf 1884327) (lf 3326217) (lf 1884327) (lf 1884327)) (node (lf 1564858) (lf 1523770) (lf 1564858) (lf 1564858)) (node (lf 16040845519) (lf 666609717644263436) (lf 16040845519) (lf 16040845519)))) (node (node (node (lf 2483101701) (lf 1761367) (lf 8191075021639542636556) (lf 2483101701)) (node (lf 18143888236557) (lf 1630361895557480490) (lf 8191147090228696973344) (lf 18143888236557)) (node (lf 3288719403) (lf 3408183) (lf 3288719403) (lf 3288719403)) (node (lf 12027736546106405347394) (lf 5682263782215928414216) (lf 12027736546106405347394) (lf 12027736546106405347394))) (node (node (lf 1216014783430770704) (lf 122610245066955) (lf 693635711173345300) (lf 1216014783430770704)) (node (lf 2080595991) (lf 13503516619794991923246) (lf 792726999885283370) (lf 2080595991)) (node (lf 12550824083) (lf 3473755) (lf 12550824083) (lf 12550824083)) (node (lf 58829979623499) (lf 6272631650169745866760) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 11879587985) (lf 14967070935) (lf 7010456384819777716246) (lf 11879587985)) (node (lf 11476983971) (lf 1941725) (lf 11476983971) (lf 11476983971)) (node (lf 105015911276715) (lf 3416479) (lf 105015911276715) (lf 105015911276715)) (node (lf 1062970472097415308) (lf 5682263784414951669772) (lf 1062970472097415308) (lf 1062970472097415308))) (node (node (lf 1753239) (lf 129757741858980) (lf 6125039693076896153626) (lf 1753239)) (node (lf 10994520702001000833058) (lf 3211535) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 13624713411) (lf 1753174) (lf 13624713411) (lf 13624713411)) (node (lf 6107619411) (lf 6272568601973985820684) (lf 6107619411) (lf 6107619411)))) (node (node (node (lf 13422952585) (lf 122060220809366) (lf 765688909446594572) (lf 13422952585)) (node (lf 88521223397517) (lf 131407411765419) (lf 882793493264105504) (lf 88521223397517)) (node (lf 3154468903) (lf 3227975) (lf 3154468903) (lf 3154468903)) (node (lf 44535120453701) (lf 666607518621007880) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 1140957193) (lf 999920078253801626) (lf 7010483405318030360596) (lf 1140957193)) (node (lf 6375596055) (lf 16040943823) (lf 107759119417412) (lf 6375596055)) (node (lf 1548453) (lf 3178857) (lf 1548453) (lf 1548453)) (node (lf 1053962173398221003) (lf 6494019600652427411464) (lf 1053962173398221003) (lf 1053962173398221003))) (node (node (lf 12013723795) (lf 1859683) (lf 720658410730946582) (lf 12013723795)) (node (lf 15235113123) (lf 16040845503) (lf 15235113123) (lf 15235113123)) (node (lf 1548475) (lf 126454307012636) (lf 1548475) (lf 1548475)) (node (lf 6376005711) (lf 6272559594774731063308) (lf 6376005711) (lf 6376005711))) (node (node (lf 2214764553) (lf 61029942616135) (lf 720660608143589402) (lf 2214764553)) (node (lf 128655344107691) (lf 3326223) (lf 128655344107691) (lf 128655344107691)) (node (lf 55531042086981) (lf 112161729380396) (lf 55531042086981) (lf 55531042086981)) (node (lf 14698602707) (lf 675616915288408076) (lf 14698602707) (lf 14698602707))))) (node (node (node (node (lf 286739) (lf 8043744303020015894674) (lf 693631313797922828) (lf 286739)) (node (lf 120409073885339) (lf 15503999142) (lf 7010528447911373914144) (lf 120409073885339)) (node (lf 24741897609229) (lf 3440925) (lf 24741897609229) (lf 24741897609229)) (node (lf 125908377247941) (lf 5903588682303826657288) (lf 125908377247941) (lf 125908377247941))) (node (node (lf 42334217805837) (lf 1794139) (lf 76972793921548) (lf 42334217805837)) (node (lf 8117414157133615939732) (lf 1941677) (lf 909815091028377632) (lf 8117414157133615939732)) (node (lf 11879686289) (lf 3244369) (lf 11879686289) (lf 11879686289)) (node (lf 57729259986953) (lf 6125039683181291503624) (lf 57729259986953) (lf 57729259986953))) (node (node (lf 5436088337) (lf 14832804045) (lf 765693305882492948) (lf 5436088337)) (node (lf 1319056) (lf 1933488) (lf 999910174259544138) (lf 1319056)) (node (lf 4228177943) (lf 3309935) (lf 4228177943) (lf 4228177943)) (node (lf 42336231399437) (lf 882780299124572168) (lf 42336231399437) (lf 42336231399437))) (node (node (lf 14295408787) (lf 15369789603) (lf 765694405394120726) (lf 14295408787)) (node (lf 1324114368627269666) (lf 3318163) (lf 1324114368627269666) (lf 1324114368627269666)) (node (lf 12684992669) (lf 7896125283639350624284) (lf 12684992669) (lf 12684992669)) (node (lf 7449731143) (lf 7453151215494289850380) (lf 7449731143) (lf 7449731143)))) (node (node (node (lf 1597603) (lf 14832804037) (lf 720652910891106316) (lf 1597603)) (node (lf 119859250954395) (lf 197919140249672) (lf 8191120068630932701216) (lf 119859250954395)) (node (lf 97318390243469) (lf 3326247) (lf 97318390243469) (lf 97318390243469)) (node (lf 1026937276964839618) (lf 7231754255613330292744) (lf 1026937276964839618) (lf 1026937276964839618))) (node (node (lf 112161730035853) (lf 1558297154224275482) (lf 6125012668180596998164) (lf 112161730035853)) (node (lf 2214846491) (lf 1957999) (lf 87967910199328) (lf 2214846491)) (node (lf 1466531) (lf 3424599) (lf 1466531) (lf 1466531)) (node (lf 57729796874249) (lf 720650711867850760) (lf 57729796874249) (lf 57729796874249))) (node (node (lf 11879456909) (lf 1826911) (lf 882786897804951572) (lf 11879456909)) (node (lf 11476967587) (lf 1728691) (lf 11476967587) (lf 11476967587)) (node (lf 34638576050203) (lf 3449251) (lf 34638576050203) (lf 34638576050203)) (node (lf 990904631520952460) (lf 909801896888844296) (lf 990904631520952460) (lf 990904631520952460))) (node (node (lf 712727) (lf 1876069) (lf 882787995705966614) (lf 712727)) (node (lf 15436406946) (lf 3260685) (lf 15436406946) (lf 15436406946)) (node (lf 516129) (lf 1638472) (lf 516129) (lf 516129)) (node (lf 12396576851988690042896) (lf 8781316788803793485836) (lf 12396576851988690042896) (lf 12396576851988690042896)))) (node (node (node (lf 4630585349) (lf 52232641372183) (lf 720652913172807692) (lf 4630585349)) (node (lf 15944730714125) (lf 131407546245291) (lf 7231979448788838760480) (lf 15944730714125)) (node (lf 3288719399) (lf 3391803) (lf 3288719399) (lf 3288719399)) (node (lf 12027736550504854519879) (lf 5903624711100845686792) (lf 12027736550504854519879) (lf 12027736550504854519879))) (node (node (lf 1695889) (lf 122610245066907) (lf 693635711844433940) (lf 1695889)) (node (lf 4228112411) (lf 1958123) (lf 93465468338218) (lf 4228112411)) (node (lf 1548467) (lf 3277151) (lf 1548467) (lf 1548467)) (node (lf 12175328519692063694914) (lf 6493992579054663139336) (lf 12175328519692063694914) (lf 12175328519692063694914))) (node (node (lf 1204243) (lf 14967070927) (lf 6272613643467817746454) (lf 1204243)) (node (lf 12013854883) (lf 1941693) (lf 12013854883) (lf 12013854883)) (node (lf 105015911211163) (lf 3383707) (lf 105015911211163) (lf 105015911211163)) (node (lf 1695823) (lf 5903624713299868942348) (lf 1695823) (lf 1695823))) (node (node (lf 2214780949) (lf 125909249589412) (lf 7010483408616565243930) (lf 2214780949)) (node (lf 10994736881380318601250) (lf 3244303) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14161584323) (lf 1785946) (lf 14161584323) (lf 14161584323)) (node (lf 14698586323) (lf 6493929530858903093260) (lf 14698586323) (lf 14698586323)))) (node (node (node (lf 13422952585) (lf 1761493) (lf 7453277316283856453644) (lf 13422952585)) (node (lf 121506572230805) (lf 1941739) (lf 882793494874718240) (lf 121506572230805)) (node (lf 4228243499) (lf 3293511) (lf 4228243499) (lf 4228243499)) (node (lf 57729259987013) (lf 6493929528659879837704) (lf 57729259987013) (lf 57729259987013))) (node (node (lf 3288473613) (lf 990912328639266970) (lf 7231844334202947633172) (lf 3288473613)) (node (lf 6375858207) (lf 16040911055) (lf 107759119499332) (lf 6375858207)) (node (lf 1548437) (lf 3228009) (lf 1548437) (lf 1548437)) (node (lf 1053962173263995074) (lf 765686708141637640) (lf 1053962173263995074) (lf 1053962173263995074))) (node (node (lf 14161207443) (lf 7181475939) (lf 6272631657866327261206) (lf 14161207443)) (node (lf 125905692565667) (lf 1949918) (lf 125905692565667) (lf 125905692565667)) (node (lf 12685107373) (lf 7527046286976412385308) (lf 12685107373) (lf 12685107373)) (node (lf 5302214727) (lf 6493920523659648335884) (lf 5302214727) (lf 5302214727))) (node (node (lf 1269787) (lf 57731273252903) (lf 6125057710773940551712) (lf 1269787)) (node (lf 1053944578930204834) (lf 3195163) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 125907571876035) (lf 112163608428616) (lf 125907571876035) (lf 125907571876035)) (node (lf 14430134467) (lf 6125012663782550487052) (lf 14430134467) (lf 14430134467))))))
set_option maxRecDepth 524288 in
private def p10343 : Prog := (q (q (ReplayFast.packedGroup 6 0x161bd80050432081c043807f06ea0b4c12f806f06ee07d40ac8371049e13340da82df04620cd2002c37b02c204b410c800501530dcc1bb80a906e105660ac822e800b001410cc16103f500160028224841310f41714207849201a427641fb849612820acc32f043103c60078206815306d40be81ad04120cb403f833b01e2056a002c161025a027c0438005098e056c00780a9031e095c16e8039058a014c0d940ab858e13640d9409f83f60ccc04f40a9848a08f423781590151027e0b0812d052a0214055809e852b0a8c14a41ff855e05de12782de826b07fc16840ab82c2132c15180ab073609d40428316813f1004151809f02ee050c168826509a104ce066828681570a8c14a8357026604d40bf40a785760b0a026c2a3072d00b605380ab009a00b214ac29509ba09d2265c26704ca132a23dc25508f50a561668267098d07ee0b081fb030604b4034814301c2132a0fdc24902c207ea0dec1bd03d20a520fdc12d00d2084c0a181f983f207ec26844ed82c20be2265c1610996004404284c6899f00dc12d44cb826604d400840a9818e02a217cc0a705f202aa21ec25b03da0b821abc27306ae09e2199c2a908790cbe1978332898f03ec0ad44bf85460b0a25ec3e5042e0faa14ac1eb05bd03c6078829486af0b3426e423186760abc149417b82f60702104c1f304620d5c10444bb803606ca24ec1850365000608c800085ff02dc17f4309816e0c22158c1e70561067e0d3819e85e302e417840f983ce03e224dc2a5058d0d0e023834288f7091427f42638546098a237c159005910ae0de81bb03ee05d410943638502000a0acc03701f6003c0dd4005825a05740ac4003800600121b0c2550a110d7e0d281508217056c08584dc8053018c014431386be0d8c0be836084d709ac008409d850202720d6c1f3041104360a9810c81eb03d418985128343068425f415182a206ac0d684c4875b09cc1658212874b0eb41d8819d075d067e0d1819e82a30e9425d40f381e60542202c0cb06a50f3e08e84ec87270f3c0e38392874b06bc25e43a18936069424e419f833e0f1a1cbc26104e90e561ca847b012e103a1cac099012610121c2c385072e0e0c04a8394870b0e141c3809707490e1604c80930709000e0048003098d0e6e151827286230e8403b839a860701ec03e842a85df06b4257423782ba0b6a0dcc165099d057e12282da800b001407340d782be056204ec12501cd02060ba81b8805308dc048400781ae03a2000c14f020a00a40408001000e0272014c30306020c4c1778311000600a221ec161099d0bc61148082813b0454178402b809a0274015417b83fe05ec168421d8422063a0fec1fd043910c60988067028505fe0bf801085730ae416143f988620ff40e183f8886307140e3846e88170474179440185460b6a0a5c2d302950c560ef84ca81bb100406e843d012e102a186c30d062910062008476880f02640498406880310c404c840081bb024c04a83e081b7036c06e82d08a27045417d40f98502065a05fc123017e13ba067c10b019e03e227fc1fd09fd14460e281c307c5143e02683e885e3041401482f101e9143603080908a17055c0b641118222013c016450983fa08ea283c0590115141614f82da8a070a8c16340df84ce037c13a450183ee084a0bbc2cb04e605dc0c444ff810e08ea27ec26704ca004227dc0690285098e1318274852b097c14a423183e608c2278c31d09dd132e0b981a7098f065427880188987016c03844c1846e132a158c27d0561077626181dd03ca1302261c4c703b6130a27cc24905b50bfe08f82fe8613047c0a7830889ef0aec16f44f584c609ca250c2a505b50d560bc818c86a3039c0048194869f034c07242f785e60bda1a6c24705b50d260ed84a0868f05c40ca4345829a05b20bcc17902ee0b421a1c1dd03e10d060ed835485930d3c164432f869e0cba19fc34d067d0bce1a882f286770d241a1431986320d0219cc31906750ca618c8328866f0ce41a340a5868a0cda051c0a505b2028a191c31906450c2618480f685f30134063403585f200d2011c19b004513ce00580e889e30c6c17444e9824e00e2272c1d902e60d560d2819485cf0b9c01a42f7864a07ba173c2f705ce006217ec2fd00690bce179803486a71394073431386720c4a190c31906410bd617a803485ff053c01a82ff010104a60278128862f05fc2684311829e03d2186c355062d0bc6189833905e1043e027810f00550c2e02a80c685f70bec01a4309806a13a418842eb869a0c2a173c34d05d50b961a98310800b0c2418682e505ce0ba418f800489df0bdc01a4005800a006218ec34d063913b606580e6800b00140ca4301868a0c02275c35106110c6e1a8831a85ff0bfc274c35305e9012e025801a89cf0b9c18644e5861a00d417382fa89c706c401044e1819a03a206cc0cd01d5035e06b80d905a10d2e0698010829701bc0a542c986960b221abc32b06630d5c198426d85a2002c006826c89bf00340c440d181a2033c0ad44dd82b6136e06780fa821b033c08680f889b3014c00d40d381a2034c16844d783d2070226ac1ed0071134e028801a803b01440d8801c803f014c00f44d181c20042267c24b05b50a5e14b80fc899b06d411844cb80c60232264c2cb01d20a1a0a8c12b02d60542077c0d501dd) (q (ReplayFast.packedGroup 6 0xf4c05a8031006a0bf419c82f505ca13cc1ed814707c2008c1f782dd07d600dc1ee84f307b6032c1f2801d07a6085c05a8031001a094c113822907ce0704148834501ed00de1f2801d07a6008c1f783df09e60f6c0a383e105ba0fac10b8041016a00c401a82fd06720034129822704520f9c14e81c0806b00741e984f307b6051c1f0802307de0f940f2843480470f2400e83d309e60f6c1f281e7016a00c417d833705020aca00ec3e5006a0f9c01b83ef004600e401d84f307b6016c1ea805f0062003414081e7003a0f5c05782fb04360cdc11d8291056900d601b83ef004600e401d84f307b6016c1ea803100ae002c0f183e5050200741eb80af006a0bec10d840506020cdc1f583dd05e203a415a401d8076134c287801d05be0e0a01bc023007200ec04d83e100b60f5402f805d0062003416e82d107d602e401b83e703c2020a01bc2990475008e1f283e909e60f6c1e4803707ba075c02d83d50062008c1f781ed03d60fac1f380b9010708a401a80a504a1008e06581d700b60f54018809d05020c3c20283210172008c1f5817303d20f9a01bc38d03ae026c1f084f307b6016c1ea8031006a0bec27782fd06020cdc18e832301ae0fbc07a83e507d20a04011817107c600dc14882b107d900de02b800d0016040407d814d02a6020c11381bf055a072c16d402383ae00dc0ca8341004503d602d83d50062075c27983db006a0c0417e832301ae0fbc277831d006e0f9c1f283e9050205cc27281950047008c1c140d783ae015c00581ed03d60f941f583e704520bc40b983968137016c1ea805d0062015c0058169016e03e41e484390602026c0eb81ed03d60bf41f283eb07ce0c8c11482f102e6053c1f981b6813710e418080f90792016c1ea80b702d213cc1ed805d00ae003400583ff0866026c1f3843d01ae135c1ee82270851026e07c83c900b60f5405b84f307b6017402f83ff08720c040b48057001603d406b83dd029e0bfc16880830292051412e822b05920c1c0b7809a81eb0a44168829b01e910ce07c83c900b60f5427983db001a017402f83ff08720c040b4805700160fac21f83e705e2053c1ee843301ad10fe1ea843d047707040dd8243047510f6148829d01eb03d41ee44398792016c1ea80b700620ffc01a440385320b4207cc3c901f10fce14880d707b903e61f7805b07aa02dc27983db0062100c277831d00ea08541f280f9033600841f9838281af040406b80fa8793010c1f44397836e03a60a683c88063002c0748030860b06941cb83828063002c1ed8117023a0f7c1ee8031060a13a407d430587b6048c1f0812507de0c1421ac2dd07d50c161ed811d07ba04941f7829d07ce0a4409183e1086a055c1ea814d0066015c11482f1060a0c8c0db817307c910d61ed812302da0f82018c3db024a0fbc0f583e703da0fac08e83dd02460f84019803100ae002c15e8101029a055c1ea822905e20c1419c825088670a6c168427d87ca10cc13e83ec88670f940b881db0336065418e8327068510be0f483bd036510b6029822e808f06bc1f640438086011c216404584fe0f92020c045008210b61eb84d30705100e0f383e4865309f41f242e780860b9a090c0d507ba04841f7832909aa12f2194c11508060f7a0f8c1db002a06bc1cc82ed0652010c0f84429829e020a0fac07300ba07d21ffc3ff07d1100e02a83d700a601ec1c143ff83b60f921fbc07b073f01c41e9438b842a085c1cf431b817a02e41c583d281df0c6c07783e504f6065c1f9c1a707d90f261488100877b014c01c43b782f200421dac27f07d90146028850f0706007400a8398873f01cc1e9439980860062024c04903e100760d2819d070600741f14397833600821cac049024a069416f433f89c20f62146c0490346076c146832703e10a3613e81a3067e0a3210dc21b00e90e36038805b00ea0f5405c821b07d50e2e26183d487130e24083810307ed0e261f9810508c10d8e288844c86af0d5c22881c707d10d5e0e481c307cd07be0e181ee863303041ac428580c2022a119c1a5033a0f22040c1cb0466020201ec2cd0509004e009828f007a0c641764151834e05421a9c09708110a561ca8294866b0cd41a9838902060e321a9c105020e0eda19ac38b076a04241de4317862e126a12cc25909ed0cce14f82b705850cbe0b384f8862f136424e4309855209e2109c2490425026604c809307fd09ce08b827f04e50b7e0f38362807b00f400c42d385a6025c049840c85a7100c04c8478852b0a541f2429385260f6a157c433012a10fa14ac441012a10d2149c42f012a10e2040c1e90101093e03d842c816702cc22a4219849e08641cc4275801a062a139c4f1032a0026004835284d70b5c16341ef83b207ba12fc15d0285093e03e807b0851092e24a8493042e1162106c07900ee0eca0eec2d1041a050a0e8c24f03b9037e15580de839f074416a81ce848b137c035423d895a0714254423182c60b6a117c2bb007100fe132818304e5000601f8000843301f403b839e840f0a8c13a417582ea00420eec1e103b907d602f82d080cb01940084181825e04c4008416182ca060c03481598862050c097801081eb032c18440a984be0a4a04fc26904d5021e0c08212801f003c072407f822a03d2002c09f06f2001410f847b043205841bd812d0151) (ReplayFast.packedGroup 6 0x23a032c165059a099413380648227008408640f185ae0ae206ac12d02ba00dc0ad4045808a03c409c80d481d70384075407b8906118c03d83ba81d713f4075409f813e0772086c08706dd042e10d805080070b4c157800282130c0c188407980060e1c03c83f08143025c15380a10225041e10c843b075601e422c401183060042080c16d05c103a61d283a103560bba02ec0e900ba01e402d40ff80f611aa06cc21101fd01f603e80d9073903fe035818c81f3084412240b9895e0694252407d817201f412740d785a204d406b40f781ee01e40018449020a111a07bc3fd08ce041423440e986ae0d8c22540d9841a0e8a018c031031501ae006806a810f036404340df859603a204ec47b0139010e02c84c6807f0aac01f80df0085036e15280da808b05840784015802a0112042c2cf0276021207ac179031d0216042818081e301a400e81f9042503be14a827f01330a4c04c835308e903ae0bf839a80cb01940a14055825e0152074c1330991039e156834c81b7091c0e940d982a2067c1e181a90795035e10084d081ab09c406a40438022010a06ac20b05a1033e10e81b2819b0d540e6401180ce004202cc05900d5031e06d80fe8187096c028402382da008a04dc42b0135017602e8393038607241c8405580aa050a01bc08d006e00d400b40bb89d20b1a05bc2a5037102a60da817d03e606b4196832b06760cc405481ff0459002e00580f080bb01741c740b583860724212401d80d200741678212816709042804097854e08c2043c08707a206842624007859a0b3c0038286810f0d7c04383cc812b0aa40c382470759024e0498097012a110a049c0030126104a020c041095502c616882050406004202dc3f900b60fec0e48472815f02bc05a80b1017611da057c0b3015e02dc22d40b38166114a05fc4b7084e041425c40b9888a083422e40a5850a09b4045409d84aa014204dc08b047d021e0d18232800302dc0004085848e021a041c2a109e901c6153832e80c305ac030406d84aa0d8426181fc80c7095c27b40618256052a012c02507120fd202fc185061101761e381c50789016e1fc846c804b00941c4845f0212119202ac00b00d5014e0ea82430382073a028c16d05c5012608f81230909011e23f8409020e1212022c12305cd010e0b180e302b1010620b81c7093d00f625381c7082500de02c808c806b002c072403389fa09da018c2470941008e15b82e08013002421084190206107200ec16509f5006e26c82c6803309fc0734009801212d408384b28013042408284b08007008c1e9801b070600dc004800300aa0f7c08c83e1022a0f7408d83ef022e0f6c019802307a6006c1c183e500320ba4077821708690066001805507be0f94004811707b6014419f400987fe00241ed801909c205b400bc12d04bd002601183d3002e01bc00483e48033008c1e983e100b6006c1c1803500460f4c1f080bb00360e0c001803b05e60ba400e83f707ae143c00d8383000600ec02380188013000c01d800880470074038400380060f9200bc01d00da0e7a001c3e9002e008c1ed811700360e0c02081a503b60ed4001402387d2005c1f6803900620f94146802301d500c61f683e504f6006c1c181af002e0a341f781ed03d60fac1f384e5063a0c9c1a180c707ad005e1ef83ed002e09ec02e8045002f010c02482890092010c1f2803d07d2006c1c181a7003a014c1ec80cd076e0f8c018801706420bb41cc4049809201761ed80d907b20f94029c01b070607c41f4404980860fbc00d8383024a0f241f281e7034e000a021c01b07060fa401c804303ae07ac0f683e507ce0fac272831f063a139c15f8315002a0f6406c83db017e0f3c1f083dd057a033c086815702aa042a01ac015067d006e00d805f00ba0fbc01a83db05060fb402983df07d20f940d181db04f601841e98049064e0c740cb821503e9018601a83db07da014c1ef83e907ca068c0ed803b00be09ec26983d7003a02c40248327064a0c740ca8031032e05cc1f182f307ce04840ba403587ca00d41f6405f87ca0fb407683db003600d602983df006a0fa202ec3ed06520fa41f283ed051a0f7c00f83e507da0a341ef81a30086134c1eb81b107c600c413e831d07d60c9c21781ef07cd015e09c82d0806b045c0ed81a304fe0124193831d05d60d42018c1db033a0d1a011c3ef03d60f9c0f683eb060a05cc02181d7003a03541ee8115063613bc18e838b0325007600683e500460f540308063003a075c0f381e503be0fbc1f583e70472100c0e0401d87920f9400e83d309e60f6c01a83eb006202c405d83d707c2134c16e838307de0fa41ca830b07bd00c627983db00ae0f841f283b509e60f6c01183d50062101428583dc80b7051c1ed4035806a13cc1ed403582ee00d41ef801d07a6008c1ea805b028e0f5c1f0805502da0214061405b806a0f7c00e83d300f610b41c14035808200741e980bd07ca085c0188009876a0022011c0230069002617e83210012066202bc4f307b600740a383d2804700741e983c9004600e41de8055070600de03d83d68047008c1f7801d07a602d41f2803103ae07ac0f682fd07ce0fac1f4832100ad00d601183ef003a0f4c05a83e500620f7c020803505fa0c8401b81eb03da0f9c1f583e900af05cc10b8305032500de1ef8041003a))) (q (q (ReplayFast.packedGroup 5 0x4f4199800b01560b541538005005a0144014834e8017002c004c001016e04e409e8179001a0884199805d097e0a8c07182bb02be00140614001827204f400081790012001c018827101ad0026000800f027a128412182a5069a088424d8317014e002427480e4803b00740ec8348803b128c0ef84a6801f04e40bc813d001a088c02e80e104e21004058824c801b019c0c44001818a0004025810f021a126c05582a7005d0006000811301560a9c15180350116000408980ab054e003403183330442066c261814d09c20224030803901d600ec00784db037606cc26c834b01ca13040648359018200f402d8041006e08f401380bd03a20074248807f091100f61c0837d00ca092c082848b091e085c22b4037881a104c0e18410801b0ccc111808f011a003401b8237014e014c126403785460a9c01b4001800204f409c815b01a20ccc07d800380e2025a000c06f02160ccc11082230336050403984e109b202ac25d849b058a140c1538297007605b41a78051015e00fc001800100ee0c4c05f80b5007901de24f847100ee113a000c31901061224248840d08f2000424b40838626007401ec36706ca01141b4401d807a07240e1841f0846007420d40038126000c14a809901ba05c40ed812309de0bdc18e80b501de0652039c1b300df0084037836e80e30b5405380ba80df031418c80e880d3059c0504067843e001a032c415081e085c1f84061854a090c11b405d8316088c0c740318062063202bc3c101fe1262022c061061a03ca01fc235099d00ce0328206805700ac01981a703460ec2019c4a3035e0eba015c0b9076500760ed827280170a8c05540098016034a003c009000e04f400e82cb04c209a411281130316039c1a7401d81be015a003c01d0012001c0788142804b0dac01f8024803b04fc0a0813b00120894218809e8013002409c813d0066044c0bc803106a900261b78225008a05940fd8021003a01a4038824908620b6c282820b002e01cc063802d00120444015807d020e0dac02e8109091a040c240405d835e068c1df810307710026056830b06d6002419a81af01ed011601080c5044a0dbc0198045002e021c107820b012e019c1528085058e0b0c168812900ea036c14c80a500b9019e0438017018a09d401780730666026c047805d822a031403e835b05160d72022c0d9010d00fe03783748067008408b8087044a011401f814100ce00ca01fc03f010601d404a80b3037a00bc02e837e822f01d41128045007e061c108802f018a0c6403c835906d6009c1b84115870a024c0d282948127024c23e8093080e10da04dc24103ee018c04d4037806e) (ReplayFast.packedGroup 4 0x1540018333044200340968043002d00360138333000603f403a80010049002e16a800306660014000800f00aa03ec005800d0442008a006c00f000600240028001002e035400d806b00c2033a005c36f05aa001406282c7003e0032004c503001212fc15d84e880130004151827909c60134076820704ce0b34002826301f6140c25f822f0076013c004810b02da014400580c504de0c6403e807900560a3c009833d07520e9c1d784eb023a032c00c400b854609e410382cd04ce002427180c5027e141c20080af0102002c02f836f001b0c64015400b854609e4271826f01f2066c062831906d60074023800b067a0a3c03d8057095e00541d9400b85e6102c02484868013057400b815b00220162002c00100660034004829f000a003c0058021044200a2007c22300cd002e05b800f01ea002c014c29f0012008a007c13b02620a7c16a800902ca0be40078022804f0b04080402386d60dd41b6804506f5003e04e8090801b003416381650002050c00b815f001214341858129014500360b282db0492057c00480b7027603d4199801b000a05b40058208801300040048069024e0a9c11782c280170884086400980020594153803302be02dc197801700460dc41b9837706f202a41bd400180020084004810c800300240a08001016e)) (q (ReplayFast.packedGroup 1 0x24003836f00da09640bd826b003e021c0668190800300040018005005e04a424d4001801e002400584a100020644089400180160b6c0028001001e) (ReplayFast.packedGroup 0 0x102ba000c00282210666008a002c001026e0ccc16c82d7001e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10343 : (runProg 5 (evenMask 217) (s10343,get4 s10343 0) p10343).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4161 := (m.poolC true [19, 47] [2] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h20 h48 h64 h66 h76 h79 h84 h87 h91 h96 h99 h104 h112 h116 h123
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R (R (R (R Z4161 u20 20) u48 48) u84 84) u112 112)
  have u67 := (R (R (R (R Z4162 u20 20) u48 48) u84 84) u112 112)
  have u5 := (R (R (R (R Z4163 u20 20) u48 48) u84 84) u112 112)
  have u69 := (R (R (R (R Z4164 u20 20) u48 48) u84 84) u112 112)
  have u12 := (R (R (R (R (R Z4761 u20 20) u48 48) u76 76) u84 84) u112 112)
  have u27 := (R (R (R (R (R Z5095 u20 20) u48 48) u84 84) u91 91) u112 112)
  have u32 := (R (R (R (R (R Z5120 u20 20) u48 48) u84 84) u96 96) u112 112)
  have u28 := (R u32 (R u27 (R u12 Z1400 12) 27) 32)
  have u63 := (R u64 (R u62 (R u32 Z3268 32) 62) 64)
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u120 := (R (R (R (R (R Z5175 u20 20) u48 48) u56 56) u84 84) u112 112)
  have u124 := (R (R (R (R (R Z5176 u20 20) u48 48) u60 60) u84 84) u112 112)
  have u127 := (R (R (R (R (R Z5177 u20 20) u48 48) u63 63) u84 84) u112 112)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u108 := (R (R u124 (R (R (R Z3118 u116 116) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3119 u116 116) u122 122) u123 123) 124) u128 128)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u90 := (R (R u92 (R (R (R Z1441 u76 76) u84 84) u91 91) 92) u96 96)
  have u44 := (R u108 Z2242 108)
  have good : Claims4 f s10343 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 Z2125 121),Z6923,(R u1 Z5 1)⟩,⟨(R Z620 u5 5),Z2632,(R Z7406 u104 104),(R Z620 u5 5)⟩,⟨(R (R Z1075 u69 69) u87 87),Z3446,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨Z1743,(R (R Z5718 u48 48) u112 112),Z1743,Z1743⟩⟩,⟨⟨(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84),(R u124 (R u108 Z2276 108) 124),(R Z6990 u116 116),(R (R (R (R Z191 u66 66) u67 67) u76 76) u84 84)⟩,⟨Z696,(R u126 Z2803 126),(R Z7468 u99 99),Z696⟩,⟨(R u7 Z1145 7),Z3651,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1822,(R Z6759 u104 104),Z1822,Z1822⟩⟩,⟨⟨(R u7 Z340 7),(R u126 Z2380 126),(R Z7075 u99 99),(R u7 Z340 7)⟩,⟨(R u32 (R u12 Z770 12) 32),(R u120 Z2908 120),(R (R Z7818 u99 99) u104 104),(R u32 (R u12 Z770 12) 32)⟩,⟨(R u92 (R u90 Z1328 90) 92),Z3800,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R Z1923 u69 69),(R Z6854 u116 116),(R Z1923 u69 69),(R Z1923 u69 69)⟩⟩,⟨⟨(R u65 Z430 65),(R u121 Z2535 121),Z7204,(R u65 Z430 65)⟩,⟨(R u90 Z899 90),(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u126 Z1536 126),Z4927,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u7 Z1992 7),Z6892,(R u7 Z1992 7),(R u7 Z1992 7)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R (R (R Z2157 u44 44) u46 46) u58 58),Z6933,(R u1 Z17 1)⟩,⟨Z644,(R (R (R Z2664 u99 99) u116 116) u123 123),Z7426,Z644⟩,⟨Z1088,Z3498,Z1088,Z1088⟩,⟨(R Z1760 u66 66),Z6717,(R Z1760 u66 66),(R Z1760 u66 66)⟩⟩,⟨⟨(R Z268 u5 5),Z2310,Z7042,(R Z268 u5 5)⟩,⟨Z702,(R u126 Z2815 126),Z7476,Z702⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),Z3696,(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z1830,Z6781,Z1830,Z1830⟩⟩,⟨⟨(R u7 Z344 7),(R u126 Z2393 126),(R Z7123 u104 104),(R u7 Z344 7)⟩,⟨Z811,(R (R (R u57 Z2948 57) u58 58) u61 61),Z811,Z811⟩,⟨(R u27 Z1359 27),Z3830,(R u27 Z1359 27),(R u27 Z1359 27)⟩,⟨Z1937,(R Z6861 u116 116),Z1937,Z1937⟩⟩,⟨⟨(R u90 Z485 90),(R u121 Z2547 121),(R Z7243 u104 104),(R u90 Z485 90)⟩,⟨(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),Z3351,(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z964 u67 67) u84 84) u87 87) u91 91)⟩,⟨Z1553,Z5008,Z1553,Z1553⟩,⟨(R u71 Z2018 71),(R Z6896 u104 104),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R u108 Z2177 108),Z6940,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R (R Z651 u69 69) u79 79),Z2719,Z7436,(R (R Z651 u69 69) u79 79)⟩,⟨Z1118,Z3519,Z1118,Z1118⟩,⟨(R Z1764 u66 66),Z6725,(R Z1764 u66 66),(R Z1764 u66 66)⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z2320 u46 46) u61 61),Z7059,(R u7 Z314 7)⟩,⟨(R u7 Z710 7),(R Z2848 u56 56),(R Z7510 u116 116),(R u7 Z710 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z3733,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u108 Z1859 108),(R Z6788 u104 104),(R u108 Z1859 108),(R u108 Z1859 108)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z2425 u48 48) u63 63),(R Z7158 u104 104),(R u71 Z365 71)⟩,⟨(R u65 Z845 65),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1469 u30 30) u61 61),Z3866,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z1973 u104 104),(R (R Z6876 u104 104) u116 116),(R Z1973 u104 104),(R Z1973 u104 104)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),Z2596,(R Z7270 u116 116),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91)⟩,⟨Z1023,Z3378,Z1023,Z1023⟩,⟨(R u1 Z1663 1),(R (R (R (R Z5141 u20 20) u48 48) u84 84) u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2055 u48 48) u56 56),Z6902,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u20 20),(R Z2212 u44 44),(R Z6957 u116 116),(R (R Z164 u3 3) u20 20)⟩,⟨Z663,Z2757,(R Z7459 u116 116),Z663⟩,⟨(R u7 Z1137 7),Z3613,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1791 u3 3),Z6737,(R Z1791 u3 3),(R Z1791 u3 3)⟩⟩,⟨⟨(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87),Z2336,Z7069,(R (R (R u71 (R (R Z333 u67 67) u69 69) 71) u79 79) u87 87)⟩,⟨(R u7 Z720 7),(R u127 (R u120 Z2856 120) 127),(R (R Z7725 u104 104) u116 116),(R u7 Z720 7)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z3756,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨(R Z1919 u69 69),(R Z6799 u99 99),(R Z1919 u69 69),(R Z1919 u69 69)⟩⟩,⟨⟨(R u65 Z418 65),(R u127 Z2444 127),Z7191,(R u65 Z418 65)⟩,⟨(R u65 Z853 65),(R u126 Z3209 126),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1496 u125 125),(R (R (R (R Z4914 u20 20) u48 48) u84 84) u112 112),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u7 Z1981 7),Z6887,(R u7 Z1981 7),(R u7 Z1981 7)⟩⟩,⟨⟨(R u12 Z548 12),(R (R Z2612 u116 116) u122 122),Z7299,(R u12 Z548 12)⟩,⟨(R (R Z1070 u69 69) u87 87),Z3386,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R u65 Z1695 65),(R (R (R (R Z5172 u20 20) u48 48) u84 84) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2117 121),Z6909,(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u121 Z2126 121),Z6924,(R u1 Z6 1)⟩,⟨(R Z625 u5 5),Z2652,(R Z7409 u116 116),(R Z625 u5 5)⟩,⟨Z1077,Z3447,Z1077,Z1077⟩,⟨Z1746,Z6713,Z1746,Z1746⟩⟩,⟨⟨(R (R (R Z193 u66 66) u76 76) u84 84),(R u124 (R u108 Z2282 108) 124),(R Z7016 u99 99),(R (R (R Z193 u66 66) u76 76) u84 84)⟩,⟨Z699,(R u126 (R u120 Z2809 120) 126),(R (R Z7469 u99 99) u104 104),Z699⟩,⟨(R u7 Z1146 7),Z3670,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1824,(R Z6762 u116 116),Z1824,Z1824⟩⟩,⟨⟨(R u7 Z341 7),(R u126 Z2382 126),(R Z7077 u104 104),(R u7 Z341 7)⟩,⟨(R (R (R Z805 u76 76) u79 79) u96 96),(R (R u120 (R (R Z2925 u104 104) u116 116) 120) u128 128),(R Z7820 u99 99),(R (R (R Z805 u76 76) u79 79) u96 96)⟩,⟨(R (R u90 Z1339 90) u122 122),Z3806,(R (R u90 Z1339 90) u122 122),(R (R u90 Z1339 90) u122 122)⟩,⟨Z1925,(R Z6856 u99 99),Z1925,Z1925⟩⟩,⟨⟨(R u65 Z431 65),(R u121 Z2538 121),(R Z7213 u116 116),(R u65 Z431 65)⟩,⟨(R u90 Z908 90),(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u126 (R u90 Z1544 90) 126),Z4931,(R u126 (R u90 Z1544 90) 126),(R u126 (R u90 Z1544 90) 126)⟩,⟨(R u7 Z1993 7),Z6893,(R u7 Z1993 7),(R u7 Z1993 7)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u108 Z2164 108),Z6937,(R u65 Z31 65)⟩,⟨(R (R Z646 u69 69) u79 79),Z2669,(R Z7427 u99 99),(R (R Z646 u69 69) u79 79)⟩,⟨Z1103,Z3501,Z1103,Z1103⟩,⟨(R Z1761 u66 66),Z6719,(R Z1761 u66 66),(R Z1761 u66 66)⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z2313,(R Z7048 u104 104),(R (R Z294 u66 66) u69 69)⟩,⟨Z703,(R u126 Z2816 126),(R Z7477 u116 116),Z703⟩,⟨(R u57 (R u27 Z1248 27) 57),Z3707,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z1831,Z6782,Z1831,Z1831⟩⟩,⟨⟨(R u71 Z361 71),(R u126 Z2394 126),Z7146,(R u71 Z361 71)⟩,⟨(R u1 Z823 1),(R u121 Z2961 121),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u27 Z1364 27) u28 28),Z3837,(R (R u27 Z1364 27) u28 28),(R (R u27 Z1364 27) u28 28)⟩,⟨Z1955,(R (R Z6864 u99 99) u104 104),Z1955,Z1955⟩⟩,⟨⟨(R (R Z488 u66 66) u76 76),(R u121 Z2548 121),(R Z7263 u116 116),(R (R Z488 u66 66) u76 76)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z3353,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨(R u32 (R u27 Z1554 27) 32),(R (R (R (R Z5066 u20 20) u48 48) u84 84) u112 112),(R u32 (R u27 Z1554 27) 32),(R u32 (R u27 Z1554 27) 32)⟩,⟨(R u71 Z2019 71),Z6898,(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z2187 u122 122),(R Z6941 u104 104),(R u1 Z36 1)⟩,⟨Z653,(R (R Z2740 u54 54) u61 61),(R Z7437 u99 99),Z653⟩,⟨Z1128,Z3524,Z1128,Z1128⟩,⟨(R Z1787 u3 3),(R Z6726 u104 104),(R Z1787 u3 3),(R Z1787 u3 3)⟩⟩,⟨⟨(R u7 Z316 7),Z2323,Z7060,(R u7 Z316 7)⟩,⟨(R u7 Z713 7),(R (R Z2850 u56 56) u63 63),(R Z7520 u116 116),(R u7 Z713 7)⟩,⟨(R u121 Z1279 121),Z3737,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),(R Z6791 u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z366 71),(R Z2427 u63 63),Z7173,(R u71 Z366 71)⟩,⟨(R u65 Z847 65),(R u57 (R u27 Z3034 27) 57),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1475,Z3868,Z1475,Z1475⟩,⟨(R Z1974 u104 104),Z6884,(R Z1974 u104 104),(R Z1974 u104 104)⟩⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u79 79),(R (R Z2607 u116 116) u122 122),(R Z7278 u104 104),(R (R (R Z541 u67 67) u76 76) u79 79)⟩,⟨Z1032,Z3382,Z1032,Z1032⟩,⟨(R u1 Z1672 1),(R (R (R (R Z5150 u20 20) u48 48) u84 84) u112 112),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2089 57),Z6903,(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84),(R u108 Z2222 108),Z6965,(R (R (R (R Z188 u66 66) u67 67) u76 76) u84 84)⟩,⟨(R (R Z678 u30 30) u46 46),Z2758,(R Z7461 u99 99),(R (R Z678 u30 30) u46 46)⟩,⟨(R u7 Z1139 7),Z3642,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1818,(R Z6743 u104 104),Z1818,Z1818⟩⟩,⟨⟨Z334,(R Z2344 u125 125),Z7071,Z334⟩,⟨(R u7 Z722 7),(R u127 (R u120 Z2859 120) 127),(R (R Z7798 u99 99) u104 104),(R u7 Z722 7)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z3757,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R Z1920 u69 69),(R Z6804 u116 116),(R Z1920 u69 69),(R Z1920 u69 69)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z2449 u79 79) u112 112),Z7193,(R u65 Z424 65)⟩,⟨(R u65 Z854 65),(R (R u126 (R (R Z3210 u122 122) u125 125) 126) u128 128),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1498 u125 125),(R (R Z4915 u20 20) u84 84),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u7 Z1984 7),Z6888,(R u7 Z1984 7),(R u7 Z1984 7)⟩⟩,⟨⟨(R u12 Z551 12),Z2613,(R Z7300 u99 99),(R u12 Z551 12)⟩,⟨(R (R Z1072 u69 69) u87 87),Z3388,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R u65 Z1704 65),(R (R (R (R Z5174 u20 20) u48 48) u84 84) u112 112),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2119 121),Z6911,(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u121 Z2128 121),(R Z6925 u99 99),(R u1 Z7 1)⟩,⟨Z631,(R (R (R Z2660 u99 99) u116 116) u123 123),Z7411,Z631⟩,⟨Z1079,Z3449,Z1079,Z1079⟩,⟨Z1750,Z6715,Z1750,Z1750⟩⟩,⟨⟨Z247,(R (R u108 (R Z2290 u76 76) 108) u112 112),(R Z7025 u116 116),Z247⟩,⟨Z700,(R u126 (R u120 Z2812 120) 126),(R (R Z7472 u99 99) u116 116),Z700⟩,⟨(R u7 Z1148 7),Z3689,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1825,Z6764,Z1825,Z1825⟩⟩,⟨⟨(R u7 Z342 7),(R u126 Z2384 126),(R Z7080 u116 116),(R u7 Z342 7)⟩,⟨(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112),(R (R u120 (R (R Z2929 u104 104) u116 116) 120) u128 128),(R (R (R Z7825 u99 99) u104 104) u116 116),(R (R (R (R Z807 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u27 Z1352 27),Z3823,(R u27 Z1352 27),(R u27 Z1352 27)⟩,⟨Z1928,Z6857,Z1928,Z1928⟩⟩,⟨⟨(R u90 Z472 90),(R u121 Z2541 121),Z7227,(R u90 Z472 90)⟩,⟨(R (R Z913 u66 66) u84 84),Z3318,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u126 (R u90 Z1545 90) 126),Z4968,(R u126 (R u90 Z1545 90) 126),(R u126 (R u90 Z1545 90) 126)⟩,⟨(R u7 Z1995 7),(R Z6894 u99 99),(R u7 Z1995 7),(R u7 Z1995 7)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u108 Z2166 108),Z6938,(R u65 Z32 65)⟩,⟨(R (R Z647 u69 69) u79 79),(R (R (R Z2691 u20 20) u56 56) u60 60),(R Z7429 u104 104),(R (R Z647 u69 69) u79 79)⟩,⟨Z1107,Z3505,Z1107,Z1107⟩,⟨(R Z1762 u66 66),Z6720,(R Z1762 u66 66),(R Z1762 u66 66)⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R (R Z2316 u46 46) u61 61),(R Z7051 u116 116),(R (R Z296 u66 66) u69 69)⟩,⟨Z704,(R u126 Z2818 126),(R Z7480 u104 104),Z704⟩,⟨(R u121 (R u90 Z1268 90) 121),Z3712,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨Z1834,Z6785,Z1834,Z1834⟩⟩,⟨⟨(R u71 Z362 71),(R Z2396 u112 112),(R Z7147 u104 104),(R u71 Z362 71)⟩,⟨(R u65 Z840 65),(R u121 Z2962 121),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1447,Z3854,Z1447,Z1447⟩,⟨(R Z1971 u104 104),(R (R Z6867 u99 99) u116 116),(R Z1971 u104 104),(R Z1971 u104 104)⟩⟩,⟨⟨(R u27 (R u12 Z499 12) 27),Z2556,Z7266,(R u27 (R u12 Z499 12) 27)⟩,⟨(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),Z3359,(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91),(R (R (R (R Z968 u67 67) u84 84) u87 87) u91 91)⟩,⟨(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z5108 u20 20) u48 48) u84 84) u112 112),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96),(R (R (R (R Z1600 u79 79) u87 87) u91 91) u96 96)⟩,⟨(R u71 Z2023 71),(R Z6899 u116 116),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2189,Z6943,(R u1 Z38 1)⟩,⟨Z654,(R (R Z2744 u54 54) u61 61),Z7441,Z654⟩,⟨(R u7 Z1132 7),Z3574,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1788 u3 3),Z6732,(R Z1788 u3 3),(R Z1788 u3 3)⟩⟩,⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z2332,(R Z7061 u99 99),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u7 Z716 7),(R Z2851 u63 63),(R Z7641 u116 116),(R u7 Z716 7)⟩,⟨(R u121 Z1280 121),Z3738,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1879,Z6794,Z1879,Z1879⟩⟩,⟨⟨(R u71 Z368 71),(R u127 Z2439 127),Z7179,(R u71 Z368 71)⟩,⟨(R u65 Z849 65),(R u126 Z3207 126),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1484,Z3875,Z1484,Z1484⟩,⟨(R Z1976 u104 104),Z6885,(R Z1976 u104 104),(R Z1976 u104 104)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R (R Z2608 u116 116) u122 122),Z7294,(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91)⟩,⟨(R Z1044 u5 5),Z3384,(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u65 Z1692 65),(R (R (R (R Z5158 u20 20) u48 48) u84 84) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2095 57),Z6905,(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R (R Z2241 u99 99) u123 123),(R Z6980 u116 116),(R (R (R Z189 u66 66) u67 67) u76 76)⟩,⟨Z680,Z2761,(R Z7463 u104 104),Z680⟩,⟨(R u7 Z1141 7),Z3645,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1819,(R Z6746 u116 116),Z1819,Z1819⟩⟩,⟨⟨(R u7 Z335 7),(R Z2345 u125 125),Z7073,(R u7 Z335 7)⟩,⟨(R u7 Z723 7),(R u127 Z2865 127),(R (R Z7801 u99 99) u116 116),(R u7 Z723 7)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z3793,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R Z1921 u69 69),Z6818,(R Z1921 u69 69),(R Z1921 u69 69)⟩⟩,⟨⟨(R u65 Z427 65),Z2507,(R Z7200 u116 116),(R u65 Z427 65)⟩,⟨(R u65 Z856 65),(R u127 Z3257 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u126 (R u90 Z1533 90) 126),(R (R Z4916 u20 20) u84 84),(R u126 (R u90 Z1533 90) 126),(R u126 (R u90 Z1533 90) 126)⟩,⟨(R u7 Z1986 7),Z6889,(R u7 Z1986 7),(R u7 Z1986 7)⟩⟩,⟨⟨(R u12 Z557 12),Z2619,(R Z7302 u104 104),(R u12 Z557 12)⟩,⟨(R (R Z1073 u69 69) u87 87),Z3390,(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨Z1729,(R (R Z5261 u48 48) u112 112),Z1729,Z1729⟩,⟨(R u121 Z2121 121),(R Z6912 u104 104),(R u121 Z2121 121),(R u121 Z2121 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z2131,(R Z6927 u104 104),(R u1 Z15 1)⟩,⟨Z635,(R (R (R Z2663 u99 99) u116 116) u123 123),Z7425,Z635⟩,⟨Z1082,Z3454,Z1082,Z1082⟩,⟨Z1755,Z6716,Z1755,Z1755⟩⟩,⟨⟨Z267,Z2295,(R (R Z7029 u104 104) u116 116),Z267⟩,⟨Z701,(R u126 (R u120 Z2813 120) 126),(R Z7474 u104 104),Z701⟩,⟨(R u120 Z1224 120),Z3691,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z1828,Z6780,Z1828,Z1828⟩⟩,⟨⟨(R u7 Z343 7),(R u126 Z2391 126),(R Z7113 u104 104),(R u7 Z343 7)⟩,⟨(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112),(R (R u120 (R (R Z2930 u104 104) u116 116) 120) u128 128),(R Z7834 u104 104),(R (R (R (R Z809 u76 76) u79 79) u96 96) u112 112)⟩,⟨(R u27 Z1358 27),Z3824,(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z1931,(R Z6858 u104 104),Z1931,Z1931⟩⟩,⟨⟨(R u90 Z476 90),(R u121 Z2542 121),(R Z7233 u104 104),(R u90 Z476 90)⟩,⟨(R (R Z940 u3 3) u20 20),Z3326,(R (R Z940 u3 3) u20 20),(R (R Z940 u3 3) u20 20)⟩,⟨(R u126 Z1546 126),Z5003,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u7 Z1996 7),Z6895,(R u7 Z1996 7),(R u7 Z1996 7)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u108 Z2173 108),(R Z6939 u99 99),(R u65 Z33 65)⟩,⟨(R (R Z649 u69 69) u79 79),(R (R (R Z2692 u20 20) u56 56) u60 60),Z7431,(R (R Z649 u69 69) u79 79)⟩,⟨Z1114,Z3506,Z1114,Z1114⟩,⟨(R Z1763 u66 66),Z6723,(R Z1763 u66 66),(R Z1763 u66 66)⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R (R Z2318 u46 46) u61 61),Z7055,(R (R Z298 u66 66) u69 69)⟩,⟨(R u7 Z707 7),Z2825,(R (R Z7481 u104 104) u116 116),(R u7 Z707 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z3719,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z1837,(R Z6786 u99 99),Z1837,Z1837⟩⟩,⟨⟨(R u71 Z363 71),Z2401,(R Z7150 u116 116),(R u71 Z363 71)⟩,⟨(R u65 Z843 65),(R u121 Z2963 121),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1461,Z3861,Z1461,Z1461⟩,⟨(R Z1972 u104 104),(R Z6869 u104 104),(R Z1972 u104 104),(R Z1972 u104 104)⟩⟩,⟨⟨(R u27 (R u12 Z503 12) 27),Z2560,(R Z7267 u104 104),(R u27 (R u12 Z503 12) 27)⟩,⟨(R (R (R Z969 u67 67) u87 87) u91 91),Z3376,(R (R (R Z969 u67 67) u87 87) u91 91),(R (R (R Z969 u67 67) u87 87) u91 91)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R (R (R (R Z5131 u20 20) u48 48) u84 84) u112 112),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2053 u56 56),Z6900,(R Z2053 u56 56),(R Z2053 u56 56)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2207,(R Z6944 u116 116),(R u1 Z39 1)⟩,⟨Z657,Z2749,Z7453,Z657⟩,⟨(R u7 Z1135 7),Z3591,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1790 u3 3),Z6733,(R Z1790 u3 3),(R Z1790 u3 3)⟩⟩,⟨⟨(R u71 Z322 71),Z2334,(R Z7063 u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z719 7),(R u127 (R u120 Z2853 120) 127),(R (R Z7680 u104 104) u116 116),(R u7 Z719 7)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z3754,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R Z1897 u5 5),Z6795,(R Z1897 u5 5),(R Z1897 u5 5)⟩⟩,⟨⟨Z387,(R u127 Z2441 127),Z7190,Z387⟩,⟨(R u65 Z851 65),(R u126 Z3208 126),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1487,Z3881,Z1487,Z1487⟩,⟨Z1977,Z6886,Z1977,Z1977⟩⟩,⟨⟨(R u12 Z547 12),(R (R Z2610 u116 116) u122 122),Z7298,(R u12 Z547 12)⟩,⟨(R Z1049 u5 5),Z3385,(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u65 Z1694 65),(R (R (R (R Z5165 u20 20) u48 48) u84 84) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2115 121),Z6906,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u84 84),(R u124 (R u108 Z2271 108) 124),Z6986,(R (R (R Z190 u66 66) u67 67) u84 84)⟩,⟨Z685,(R u126 (R u120 Z2800 120) 126),(R Z7466 u116 116),Z685⟩,⟨(R u7 Z1143 7),Z3649,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1821,Z6753,Z1821,Z1821⟩⟩,⟨⟨(R u7 Z337 7),(R Z2346 u125 125),Z7074,(R u7 Z337 7)⟩,⟨(R u7 Z725 7),(R u127 Z2868 127),(R (R Z7810 u104 104) u116 116),(R u7 Z725 7)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z3795,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R Z1922 u69 69),(R Z6822 u99 99),(R Z1922 u69 69),(R Z1922 u69 69)⟩⟩,⟨⟨(R u65 Z428 65),(R u57 Z2512 57),Z7203,(R u65 Z428 65)⟩,⟨Z897,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z897,Z897⟩,⟨(R u126 Z1535 126),Z4926,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u7 Z1990 7),Z6890,(R u7 Z1990 7),(R u7 Z1990 7)⟩⟩,⟨⟨Z599,Z2623,Z7398,Z599⟩,⟨(R Z1074 u69 69),Z3443,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨Z1741,(R (R Z5656 u48 48) u112 112),Z1741,Z1741⟩,⟨(R u121 Z2123 121),Z6919,(R u121 Z2123 121),(R u121 Z2123 121)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10343 ok10343)
