import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def s30594 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139653010145291) (lf 882795694300626980) (lf 57349)) (node (lf 1035923583015338118) (lf 9150485875051465343020) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119860593516682) (lf 1144024264971305032) (lf 119860593516682) (lf 119860593516682)) (node (lf 3244315) (lf 1130522267282505802) (lf 3244315) (lf 3244315))) (node (node (lf 106507) (lf 123157785837626) (lf 7969903271426765963326) (lf 106507)) (node (lf 11215841098488869093392) (lf 123158724673588) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 16711950553) (lf 1117018066544164964) (lf 16711950553) (lf 16711950553)) (node (lf 3408201) (lf 7305649318299359805448) (lf 3408201) (lf 3408201))) (node (node (lf 1220629) (lf 864785690750451752) (lf 1220629) (lf 1220629)) (node (lf 105015911211163) (lf 123159530881078) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711999717) (lf 1130494775867523092) (lf 16711999717) (lf 16711999717)) (node (lf 14228357131) (lf 7231979437793722482700) (lf 14228357131) (lf 14228357131))) (node (node (lf 4228112411) (lf 125351037157416) (lf 4228112411) (lf 4228112411)) (node (lf 13624713411) (lf 1117015865373425722) (lf 13624713411) (lf 13624713411)) (node (lf 206716307161176) (lf 137999716040740) (lf 206716307161176) (lf 206716307161176)) (node (lf 900819990360948790) (lf 738675004505620506) (lf 900819990360948790) (lf 900819990360948790)))) (node (node (node (lf 1335431) (lf 105563585773608) (lf 101166210727974) (lf 1335431)) (node (lf 90068884532267570048622602) (lf 1026940573351444524) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 1827023) (lf 9150620998433449492552) (lf 1827023) (lf 1827023)) (node (lf 3457321) (lf 630578717843881992) (lf 3457321) (lf 3457321))) (node (node (lf 774704907278172292) (lf 116561655595080) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1387137825643986964) (lf 126450683002932) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195679) (lf 1035953265735155812) (lf 123710025195679) (lf 123710025195679)) (node (lf 3506533) (lf 855758700152225800) (lf 3506533) (lf 3506533))) (node (node (lf 12282159251) (lf 125351036878888) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211743) (lf 1035951071812173878) (lf 35738356211743) (lf 35738356211743)) (node (lf 61030076833839) (lf 1103489670912180246) (lf 61030076833839) (lf 61030076833839)) (node (lf 94560953106443) (lf 891813891221798932) (lf 94560953106443) (lf 94560953106443))) (node (node (lf 1297071879269629968) (lf 125351439925288) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 954873085387358340) (lf 9371846814931498893376) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1720444884563640382) (lf 134701315375142) (lf 1720444884563640382) (lf 1720444884563640382)) (node (lf 1026926274868150283) (lf 855775192826560544) (lf 1026926274868150283) (lf 1026926274868150283)))) (node (node (node (lf 4630618117) (lf 1116987276057837612) (lf 104465953177648) (lf 4630618117)) (node (lf 1351104630041640972) (lf 1116987273641803820) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 14295916739) (lf 125359359688804) (lf 14295916739) (lf 14295916739)) (node (lf 3260721) (lf 8191020976244990836744) (lf 3260721) (lf 3260721))) (node (node (lf 1302663) (lf 139652205084798) (lf 1302663) (lf 1302663)) (node (lf 101717107859607) (lf 1144039658134208564) (lf 101717107859607) (lf 101717107859607)) (node (lf 6778806339) (lf 1130493675550572552) (lf 6778806339) (lf 6778806339)) (node (lf 3482023) (lf 7969849198544423469064) (lf 3482023) (lf 3482023))) (node (node (lf 118759605059720) (lf 900822184887795752) (lf 118759605059720) (lf 118759605059720)) (node (lf 140200686117039) (lf 8486367067296275890234) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056439) (lf 1130522264061280282) (lf 2056439) (lf 2056439)) (node (lf 136348770959400) (lf 882787994900365334) (lf 136348770959400) (lf 136348770959400))) (node (node (lf 1351717) (lf 1026915279751774252) (lf 1351717) (lf 1351717)) (node (lf 1035941177416278150) (lf 1026940574693621824) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 3449251) (lf 138001997414448) (lf 3449251) (lf 3449251)) (node (lf 109960491778120) (lf 999917870841004064) (lf 109960491778120) (lf 109960491778120)))) (node (node (node (lf 73735) (lf 864791194482769974) (lf 891817192172601406) (lf 73735)) (node (lf 4228243499) (lf 123157785034804) (lf 4228243499) (lf 4228243499)) (node (lf 47834326425623) (lf 125359358771286) (lf 47834326425623) (lf 47834326425623)) (node (lf 3522875) (lf 738665108095631368) (lf 3522875) (lf 3522875))) (node (node (lf 1187977) (lf 15033663594) (lf 1187977) (lf 1187977)) (node (lf 16711622839) (lf 7379562420672666271798) (lf 16711622839) (lf 16711622839)) (node (lf 15369789637) (lf 1130525561388253192) (lf 15369789637) (lf 15369789637)) (node (lf 3383707) (lf 7231817308207136849932) (lf 3383707) (lf 3383707))) (node (node (lf 8043618172539877081226) (lf 116561654906920) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356162593) (lf 1035944475010842682) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121147495) (lf 138002265882656) (lf 8121147495) (lf 8121147495)) (node (lf 1144008872412823596) (lf 882787994900496406) (lf 1144008872412823596) (lf 1144008872412823596))) (node (node (lf 1026915284114751620) (lf 837764095804915756) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512009) (lf 9371981922920320254016) (lf 13490512009) (lf 13490512009)) (node (lf 3211535) (lf 1130522266477199422) (lf 3211535) (lf 3211535)) (node (lf 126453166162006) (lf 855774093315014692) (lf 126453166162006) (lf 126453166162006))))) (node (node (node (node (lf 548869) (lf 1117018059967332363) (lf 7969903257133114802212) (lf 548869)) (node (lf 26940786663461) (lf 123159530799148) (lf 26940786663461) (lf 26940786663461)) (node (lf 5033730061) (lf 119860190068808) (lf 5033730061) (lf 5033730061)) (node (lf 3244321) (lf 138002266177610) (lf 3244321) (lf 3244321))) (node (node (lf 1155211) (lf 1116994972639232058) (lf 7969885260326791331908) (lf 1155211)) (node (lf 3691421747) (lf 1144024264971190324) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 1144040763820064870) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277139) (lf 747672308155727880) (lf 3277139) (lf 3277139))) (node (node (lf 117108525670547) (lf 123156845396008) (lf 117108525670547) (lf 117108525670547)) (node (lf 9224218816401005428890) (lf 1144030865799495734) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2040037) (lf 1103489670777962516) (lf 2040037) (lf 2040037)) (node (lf 15033663499) (lf 6125057704176870785044) (lf 15033663499) (lf 15033663499))) (node (node (lf 6375858207) (lf 15034171432) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 9371972912422530613306) (lf 14161600707) (lf 14161600707)) (node (lf 16712130745) (lf 134702523793446) (lf 16712130745) (lf 16712130745)) (node (lf 864793387331960843) (lf 828755800259641370) (lf 864793387331960843) (lf 864793387331960843)))) (node (node (node (lf 1597579) (lf 14631010344) (lf 7969876236634862157862) (lf 1597579)) (node (lf 102815948431523) (lf 1144034163663290412) (lf 102815948431523) (lf 102815948431523)) (node (lf 15101190345) (lf 14631469142) (lf 15101190345) (lf 15101190345)) (node (lf 3244331) (lf 7453115184498247565320) (lf 3244331) (lf 3244331))) (node (node (lf 385055) (lf 1026930676673052744) (lf 385055) (lf 385055)) (node (lf 34638307581975) (lf 125358956118068) (lf 34638307581975) (lf 34638307581975)) (node (lf 140202699612319) (lf 1117019159479009382) (lf 140202699612319) (lf 140202699612319)) (node (lf 3424615) (lf 972852292208689160) (lf 3424615) (lf 3424615))) (node (node (lf 12416376981) (lf 139646432870440) (lf 12416376981) (lf 12416376981)) (node (lf 34638576148527) (lf 1026920777712959542) (lf 34638576148527) (lf 34638576148527)) (node (lf 69826438291503) (lf 1130525562327777302) (lf 69826438291503) (lf 69826438291503)) (node (lf 109960491499560) (lf 8191237155624174780436) (lf 109960491499560) (lf 109960491499560))) (node (node (lf 2885984291) (lf 1117019159478976552) (lf 2885984291) (lf 2885984291)) (node (lf 1026937276696404100) (lf 1026937276158738496) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 140204511772862) (lf 138001058709546) (lf 140204511772862) (lf 140204511772862)) (node (lf 1116998268757737483) (lf 101166478606368) (lf 1116998268757737483) (lf 1116998268757737483)))) (node (node (node (lf 9463472261) (lf 105563585773620) (lf 118759604551728) (lf 9463472261)) (node (lf 103915460010125) (lf 864791188308672564) (lf 103915460010125) (lf 103915460010125)) (node (lf 981901281160872082) (lf 1035953272848695396) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3424565) (lf 6124994647185017716744) (lf 3424565) (lf 3424565))) (node (node (lf 1695903) (lf 126454307012694) (lf 1695903) (lf 1695903)) (node (lf 105015642841239) (lf 136347495776308) (lf 105015642841239) (lf 105015642841239)) (node (lf 15369789635) (lf 137997836484616) (lf 15369789635) (lf 15369789635)) (node (lf 3252619) (lf 7969876220142187741192) (lf 3252619) (lf 3252619))) (node (node (lf 1270031589404983306) (lf 1026922976333217832) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 140200551866551) (lf 900822185827434554) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056419) (lf 137999715434528) (lf 2056419) (lf 2056419)) (node (lf 116559775629323) (lf 6125057705276382412822) (lf 116559775629323) (lf 116559775629323))) (node (node (lf 55528894308389) (lf 954863188103839788) (lf 55528894308389) (lf 55528894308389)) (node (lf 40136939708425) (lf 1144034165005467712) (lf 40136939708425) (lf 40136939708425)) (node (lf 3178761) (lf 134705073340464) (lf 3178761) (lf 3178761)) (node (lf 14227783691) (lf 828753601907441700) (lf 14227783691) (lf 14227783691)))) (node (node (node (lf 1122439) (lf 119858982518838) (lf 972885284000301124) (lf 1122439)) (node (lf 7449600047) (lf 116561117970484) (lf 7449600047) (lf 7449600047)) (node (lf 103367511405016791359471638) (lf 1035953265466703958) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3350935) (lf 101164196823048) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 125354795417700) (lf 5570207763) (lf 5570207763)) (node (lf 34638576115755) (lf 1008911881861595190) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892455) (lf 1103472078054785036) (lf 1892455) (lf 1892455)) (node (lf 3539327) (lf 7453223273088327909388) (lf 3539327) (lf 3539327))) (node (node (lf 103914386137229) (lf 1026930672914726952) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421881) (lf 123157785264186) (lf 106115691421881) (lf 106115691421881)) (node (lf 8523800663) (lf 16845226016) (lf 8523800663) (lf 8523800663)) (node (lf 14227505159) (lf 882806692101259286) (lf 14227505159) (lf 14227505159))) (node (node (lf 56627600613411) (lf 864785692227010604) (lf 56627600613411) (lf 56627600613411)) (node (lf 13490495625) (lf 116561655021640) (lf 13490495625) (lf 13490495625)) (node (lf 3326223) (lf 1103492972534120516) (lf 3326223) (lf 3326223)) (node (lf 15034171531) (lf 972867685371478052) (lf 15034171531) (lf 15034171531))))) (node (node (node (node (lf 548883) (lf 1117019160754192486) (lf 891803990382477350) (lf 548883)) (node (lf 1333091880732508196) (lf 1117009267364134956) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 5302214727) (lf 1035951073020133448) (lf 5302214727) (lf 5302214727)) (node (lf 3260709) (lf 138003608354910) (lf 3260709) (lf 3260709))) (node (node (lf 1155085) (lf 105563585953856) (lf 972886378545872966) (lf 1155085)) (node (lf 3959873587) (lf 125358553464884) (lf 3959873587) (lf 3959873587)) (node (lf 1126020317460381850) (lf 1035953273654001764) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3277145) (lf 7305658325498614562824) (lf 3277145) (lf 3277145))) (node (node (lf 117108525670533) (lf 1116987273641295912) (lf 117108525670533) (lf 117108525670533)) (node (lf 12685107357) (lf 1035927976699150390) (lf 12685107357) (lf 12685107357)) (node (lf 61030076801067) (lf 137998775877654) (lf 61030076801067) (lf 61030076801067)) (node (lf 10469851143) (lf 828753600833699860) (lf 10469851143) (lf 10469851143))) (node (node (lf 12819095703) (lf 136354072559656) (lf 12819095703) (lf 12819095703)) (node (lf 8338874188302428700867) (lf 1144016568390074426) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 2056411) (lf 1130511269750145062) (lf 2056411) (lf 2056411)) (node (lf 1026922976333217803) (lf 7969876230037792391194) (lf 1026922976333217803) (lf 1026922976333217803)))) (node (node (node (lf 7158066364012550996100) (lf 139648446742568) (lf 101166478655530) (lf 7158066364012550996100)) (node (lf 837764100167843978) (lf 1144037462198173740) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1646737) (lf 14227947606) (lf 1646737) (lf 1646737)) (node (lf 3375405) (lf 5682263782215928414216) (lf 3375405) (lf 3375405))) (node (node (lf 1187979) (lf 1144024266984898632) (lf 1187979) (lf 1187979)) (node (lf 11437512780695877238806) (lf 139652607492148) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 9371954918371161129118) (lf 1130480481410842632) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3441003) (lf 891813890416492552) (lf 3441003) (lf 3441003))) (node (node (lf 14564139159) (lf 116560446799912) (lf 14564139159) (lf 14564139159)) (node (lf 96114251527134608856825886) (lf 9371981917422762115126) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 974899) (lf 1130494776270176282) (lf 974899) (lf 974899)) (node (lf 15032713227) (lf 693636808134836246) (lf 15032713227) (lf 15032713227))) (node (node (lf 12013838499) (lf 1144050653250650152) (lf 12013838499) (lf 12013838499)) (node (lf 56630687899719) (lf 1144030866470584384) (lf 56630687899719) (lf 56630687899719)) (node (lf 3187075) (lf 1130525563669954602) (lf 3187075) (lf 3187075)) (node (lf 116561654906891) (lf 104465953177632) (lf 116561654906891) (lf 116561654906891)))) (node (node (node (lf 10000375941) (lf 14631010356) (lf 972881979022753840) (lf 10000375941)) (node (lf 846771849111306380) (lf 123157516566580) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098997070630109380) (lf 1144040763417411686) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3408183) (lf 7231799291609604079624) (lf 3408183) (lf 3408183))) (node (node (lf 1140957193) (lf 15034171548) (lf 1140957193) (lf 1140957193)) (node (lf 7010591510958326464662) (lf 954865387798216758) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1035953273856082082) (lf 1103489669972656136) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3449251) (lf 7969885227341442498568) (lf 3449251) (lf 3449251))) (node (node (lf 120407194837147) (lf 900825483422728232) (lf 120407194837147) (lf 120407194837147)) (node (lf 140200551833759) (lf 8486403096093294919738) (lf 140200551833759) (lf 140200551833759)) (node (lf 1859763) (lf 16442064928) (lf 1859763) (lf 1859763)) (node (lf 123156845395979) (lf 7231862349700968775702) (lf 123156845395979) (lf 123156845395979))) (node (node (lf 88255274378863047984037892) (lf 8412535047308448284716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1477220814650114056) (lf 1117015865776078912) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 3293449) (lf 138001461477438) (lf 3293449) (lf 3293449)) (node (lf 125358553464843) (lf 747687705479266340) (lf 125358553464843) (lf 125358553464843)))) (node (node (node (lf 1122313) (lf 100066027978806) (lf 972886383511928902) (lf 1122313)) (node (lf 104465350082726) (lf 1026926274868150324) (lf 104465350082726) (lf 104465350082726)) (node (lf 1549304248486510664) (lf 1144040757645852758) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 3522881) (lf 909801896485847048) (lf 3522881) (lf 3522881))) (node (node (lf 10403094675) (lf 1117019161895043174) (lf 10403094675) (lf 10403094675)) (node (lf 1414164371814629402) (lf 954873084379725878) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219110) (lf 137998104920076) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 10469310475) (lf 7305658327697637818380) (lf 10469310475) (lf 10469310475))) (node (node (lf 846763051944411276) (lf 14227783720) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953567416) (lf 1026940574290968634) (lf 12953567416) (lf 12953567416)) (node (lf 7986667575) (lf 137999715532836) (lf 7986667575) (lf 7986667575)) (node (lf 15033491508) (lf 7969876227838769135638) (lf 15033491508) (lf 15033491508))) (node (node (lf 56628540137507) (lf 8486367059599694495788) (lf 56628540137507) (lf 56628540137507)) (node (lf 14564270217) (lf 1035944475950366792) (lf 14564270217) (lf 14564270217)) (node (lf 3277077) (lf 134703328641092) (lf 3277077) (lf 3277077)) (node (lf 136354072559627) (lf 891813892295540772) (lf 136354072559627) (lf 136354072559627))))) (node (node (node (node (lf 1204357) (lf 94568469332008) (lf 891813892429758502) (lf 1204357)) (node (lf 58827831877675) (lf 1035922479141011500) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449731143) (lf 1026930673317609544) (lf 7449731143) (lf 7449731143)) (node (lf 3260711) (lf 630578716770140168) (lf 3260711) (lf 3260711))) (node (node (lf 6346382602072256233604) (lf 1035933477881299008) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12550824099) (lf 139652204838964) (lf 12550824099) (lf 12550824099)) (node (lf 1576329145188204574) (lf 1117019166458445926) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3375461) (lf 765686706665242632) (lf 3375461) (lf 3375461))) (node (node (lf 10256632915856606773254) (lf 109955995041832) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 864795044787617948) (lf 119858982109238) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1630361895557480490) (lf 1130496975025029142) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 139648446742539) (lf 882786895388868628) (lf 139648446742539) (lf 139648446742539))) (node (node (lf 1297071879269629968) (lf 15033253928) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 125908377182403) (lf 1008916280579260480) (lf 125908377182403) (lf 125908377182403)) (node (lf 16779215036) (lf 1103500667102363686) (lf 16779215036) (lf 16779215036)) (node (lf 900825487650652224) (lf 891802890870751264) (lf 900825487650652224) (lf 900825487650652224)))) (node (node (node (lf 2483101701) (lf 119858311430188) (lf 891813892698193962) (lf 2483101701)) (node (lf 26941055131661) (lf 9371972904725949218860) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 125358957035620) (lf 5839151171) (lf 5839151171)) (node (lf 3522861) (lf 666607514862911496) (lf 3522861) (lf 3522861))) (node (node (lf 1695889) (lf 125358553923684) (lf 1695889) (lf 1695889)) (node (lf 101717107957911) (lf 136354475212852) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101313240) (lf 1130485978969063432) (lf 15101313240) (lf 15101313240)) (node (lf 3244399) (lf 101164197462024) (lf 3244399) (lf 3244399))) (node (node (lf 14564139145) (lf 1035927976698888232) (lf 14564139145) (lf 14564139145)) (node (lf 140200686117051) (lf 864793388808405050) (lf 140200686117051) (lf 140200686117051)) (node (lf 2023669) (lf 1130507970409906202) (lf 2023669) (lf 2023669)) (node (lf 126452897726504) (lf 738672804677025814) (lf 126452897726504) (lf 126452897726504))) (node (node (lf 15235080355) (lf 900814488306352172) (lf 15235080355) (lf 15235080355)) (node (lf 98531217821735768159698950) (lf 105560230510656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 3252619) (lf 16845832240) (lf 3252619) (lf 3252619)) (node (lf 1026930675263766600) (lf 891820483057057824) (lf 1026930675263766600) (lf 1026930675263766600)))) (node (node (node (lf 13221666949) (lf 10469851188) (lf 972886377069330480) (lf 13221666949)) (node (lf 3288719399) (lf 900822184887795764) (lf 3288719399) (lf 3288719399)) (node (lf 52232775721031) (lf 125358956118102) (lf 52232775721031) (lf 52232775721031)) (node (lf 3359035) (lf 6051225685288554807304) (lf 3359035) (lf 3359035))) (node (node (lf 3288473609) (lf 136354072854648) (lf 3288473609) (lf 3288473609)) (node (lf 9076653869361651826838) (lf 8412553067204515938358) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 195719848542244) (lf 1130514566271811592) (lf 195719848542244) (lf 195719848542244)) (node (lf 3187075) (lf 7231790286609372577804) (lf 3187075) (lf 3187075))) (node (node (lf 6862900449933387776138) (lf 1026926274868150312) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 9371810785588751483038) (lf 116560715497530) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 2007269) (lf 134703328296992) (lf 2007269) (lf 2007269)) (node (lf 94565113888779) (lf 828753600967917590) (lf 94565113888779) (lf 94565113888779))) (node (node (lf 94569074278532) (lf 981886984891351084) (lf 94569074278532) (lf 94569074278532)) (node (lf 13490512069) (lf 9150611986836148224064) (lf 13490512069) (lf 13490512069)) (node (lf 3244301) (lf 16845832302) (lf 3244301) (lf 3244301)) (node (lf 14630838358) (lf 7453250307880231714852) (lf 14630838358) (lf 14630838358)))) (node (node (node (lf 79791760605864921497911300) (lf 900822190525055034) (lf 7305793463174249873470) (lf 79791760605864921497911300)) (node (lf 26941055115281) (lf 1144019866924613684) (lf 26941055115281) (lf 26941055115281)) (node (lf 136903762026697) (lf 136354476015736) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227975) (lf 738665108900970504) (lf 3227975) (lf 3227975))) (node (node (lf 12013723795) (lf 1144050655263965304) (lf 12013723795) (lf 12013723795)) (node (lf 105016045559963) (lf 8412616117599299239990) (lf 105016045559963) (lf 105016045559963)) (node (lf 16577781927) (lf 1130488178797658132) (lf 16577781927) (lf 16577781927)) (node (lf 102265051504698) (lf 891789696731316236) (lf 102265051504698) (lf 102265051504698))) (node (node (lf 2214846487) (lf 136353669906472) (lf 2214846487) (lf 2214846487)) (node (lf 5033730115) (lf 1144034164602814522) (lf 5033730115) (lf 5033730115)) (node (lf 17114783927) (lf 1103489671851704356) (lf 17114783927) (lf 17114783927)) (node (lf 136347495333899) (lf 972859990266806294) (lf 136347495333899) (lf 136347495333899))) (node (node (lf 88859811120685952419553286) (lf 900814489246040108) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7181262915) (lf 1026930672914841672) (lf 7181262915) (lf 7181262915)) (node (lf 3277079) (lf 1103503967784779846) (lf 3277079) (lf 3277079)) (node (lf 126458870415371) (lf 7969849213937586257956) (lf 126458870415371) (lf 126458870415371)))))) (node (node (node (node (node (lf 90117) (lf 1035953265466703879) (lf 7969885242734605287460) (lf 90117)) (node (lf 1035927981061849222) (lf 9371846803936382615596) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119860392116362) (lf 123159933681736) (lf 119860392116362) (lf 119860392116362)) (node (lf 3293467) (lf 1103503968053215306) (lf 3293467) (lf 3293467))) (node (node (lf 221195) (lf 1026922980091658298) (lf 8191327250706466537534) (lf 221195)) (node (lf 11215908654132681342992) (lf 1026930672914726964) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1117015867454554312) (lf 1144039664308437092) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3457353) (lf 7453223270889304653832) (lf 3457353) (lf 3457353))) (node (node (lf 151734014066692) (lf 900814488306286632) (lf 151734014066692) (lf 151734014066692)) (node (lf 9224227824150620029098) (lf 1026937275487649846) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15504023753) (lf 1130496974890811412) (lf 15504023753) (lf 15504023753)) (node (lf 14228357259) (lf 7305793435686459179020) (lf 14228357259) (lf 14228357259))) (node (node (lf 6375596059) (lf 126450683002920) (lf 6375596059) (lf 6375596059)) (node (lf 14161584323) (lf 1144037463137697850) (lf 14161584323) (lf 14161584323)) (node (lf 25233924214) (lf 1130496976098770982) (lf 25233924214) (lf 25233924214)) (node (lf 116560446799883) (lf 7231862351899992031258) (lf 116560446799883) (lf 116560446799883)))) (node (node (node (lf 1597575) (lf 109961632350248) (lf 7231979452087373643814) (lf 1597575)) (node (lf 90068884532267569981440010) (lf 1035947772606201900) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13893198023) (lf 9371981927318366765128) (lf 13893198023) (lf 13893198023)) (node (lf 3522857) (lf 828739306377019400) (lf 3522857) (lf 3522857))) (node (node (lf 139275) (lf 109961632464968) (lf 139275) (lf 139275)) (node (lf 169328347742228) (lf 136347495612468) (lf 169328347742228) (lf 169328347742228)) (node (lf 140202833862863) (lf 9150621013826612281444) (lf 140202833862863) (lf 140202833862863)) (node (lf 3539301) (lf 882780298319101960) (lf 3539301) (lf 3539301))) (node (node (lf 12282224791) (lf 126450682724392) (lf 12282224791) (lf 12282224791)) (node (lf 69823350956087) (lf 123157516992566) (lf 69823350956087) (lf 69823350956087)) (node (lf 69826438324303) (lf 1130512368188047382) (lf 69826438324303) (lf 69826438324303)) (node (lf 3489988619) (lf 999900282278887444) (lf 3489988619) (lf 3489988619))) (node (node (lf 158333969637392) (lf 1117018059967332392) (lf 158333969637392) (lf 158333969637392)) (node (lf 1026930679425286276) (lf 116561118150720) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1720444884563509310) (lf 137999850258470) (lf 1720444884563509310) (lf 1720444884563509310)) (node (lf 1035933474257109003) (lf 882796790993436704) (lf 1035933474257109003) (lf 1035933474257109003)))) (node (node (node (lf 2483200005) (lf 1144008873822109740) (lf 107764488110128) (lf 2483200005)) (node (lf 1351106279510409228) (lf 1144008871808679980) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 14295916691) (lf 15034122346) (lf 14295916691) (lf 14295916691)) (node (lf 3309873) (lf 666607519023661064) (lf 3309873) (lf 3309873))) (node (node (lf 1433735) (lf 14631010390) (lf 1433735) (lf 1433735)) (node (lf 135802102669479) (lf 126450951569460) (lf 135802102669479) (lf 135802102669479)) (node (lf 6778806307) (lf 1130494775062216712) (lf 6778806307) (lf 6778806307)) (node (lf 3359091) (lf 8191210127429340741640) (lf 3359091) (lf 3359091))) (node (node (lf 118759605043336) (lf 116560715268136) (lf 118759605043336) (lf 118759605043336)) (node (lf 140200686117023) (lf 864793390150582330) (lf 140200686117023) (lf 140200686117023)) (node (lf 2023651) (lf 1130525562596212762) (lf 2023651) (lf 2023651)) (node (lf 139646432772107) (lf 891795194289324054) (lf 139646432772107) (lf 139646432772107))) (node (node (lf 55528894275619) (lf 1035922479140732972) (lf 55528894275619) (lf 55528894275619)) (node (lf 1035941177349128326) (lf 1035947773948379200) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 3482023) (lf 138002265882672) (lf 3482023) (lf 3482023)) (node (lf 1117002667811340360) (lf 118754638495776) (lf 1117002667811340360) (lf 1117002667811340360)))) (node (node (node (lf 188423) (lf 900819991501799478) (lf 972881985465417790) (lf 188423)) (node (lf 7449468971) (lf 1026922976333217844) (lf 7449468971) (lf 7449468971)) (node (lf 52232641372183) (lf 126458870415446) (lf 52232641372183) (lf 52232641372183)) (node (lf 3244351) (lf 747672307484590088) (lf 3244351) (lf 3244351))) (node (node (lf 1204243) (lf 136354475507832) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 954868686333149238) (lf 16711688377) (lf 16711688377)) (node (lf 125909316706469) (lf 134699302109192) (lf 125909316706469) (lf 125909316706469)) (node (lf 3408255) (lf 828752500785184780) (lf 3408255) (lf 3408255))) (node (node (lf 86322065875085) (lf 109956934729768) (lf 86322065875085) (lf 86322065875085)) (node (lf 175926223028272) (lf 116560715661370) (lf 175926223028272) (lf 175926223028272)) (node (lf 8121147479) (lf 138003205521440) (lf 8121147479) (lf 8121147479)) (node (lf 105557411659787) (lf 891795194289455126) (lf 105557411659787) (lf 105557411659787))) (node (node (lf 125355869642884) (lf 9150422824656682041388) (lf 125355869642884) (lf 125355869642884)) (node (lf 14564270279) (lf 1116998268758081600) (lf 14564270279) (lf 14564270279)) (node (lf 3244303) (lf 1130525565012131902) (lf 3244303) (lf 3244303)) (node (lf 136348770959446) (lf 882795691481890852) (lf 136348770959446) (lf 136348770959446))))) (node (node (node (node (lf 155659) (lf 1144039658134208523) (lf 972867686848200740) (lf 155659)) (node (lf 22542605918217) (lf 1026937274816561196) (lf 22542605918217) (lf 22542605918217)) (node (lf 614413) (lf 1117012567778066504) (lf 614413) (lf 614413)) (node (lf 3277089) (lf 1103503968992739416) (lf 3277089) (lf 3277089))) (node (node (lf 1269899) (lf 1144016570403504186) (lf 891820485741428804) (lf 1269899)) (node (lf 3959857203) (lf 14227783732) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868874) (lf 136354072559722) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3359063) (lf 828753600028393480) (lf 3359063) (lf 3359063))) (node (node (lf 10537312389) (lf 1026915279751708712) (lf 10537312389) (lf 10537312389)) (node (lf 9224227823600260169882) (lf 119858981945398) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876169) (lf 1130514567077117972) (lf 1876169) (lf 1876169)) (node (lf 125354795368459) (lf 738671705970737172) (lf 125354795368459) (lf 125354795368459))) (node (node (lf 10671579287) (lf 125358956118056) (lf 10671579287) (lf 10671579287)) (node (lf 15235342531) (lf 9150620990736868098106) (lf 15235342531) (lf 15235342531)) (node (lf 16711884985) (lf 138001058676774) (lf 16711884985) (lf 16711884985)) (node (lf 900822189115768890) (lf 7453250302382673575962) (lf 900822189115768890) (lf 900822189115768890)))) (node (node (node (lf 1335443) (lf 15033663528) (lf 8191237165519779430438) (lf 1335443)) (node (lf 6862972516324592599178) (lf 1026943871886327852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1695945) (lf 15034122326) (lf 1695945) (lf 1695945)) (node (lf 3260715) (lf 7969624018563054534664) (lf 3260715) (lf 3260715))) (node (node (lf 647199) (lf 1035937875927810120) (lf 647199) (lf 647199)) (node (lf 11437260579116744491030) (lf 126458467762228) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1144037465621479630) (lf 1144040757645885542) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3457383) (lf 74774173057032) (lf 3457383) (lf 3457383))) (node (node (lf 14563860629) (lf 837769590141796392) (lf 14563860629) (lf 14563860629)) (node (lf 69823216705591) (lf 9150611981338590085174) (lf 69823216705591) (lf 69823216705591)) (node (lf 13503516619794991923246) (lf 137998776516630) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 9060401192) (lf 8191246162823429537812) (lf 9060401192) (lf 9060401192))) (node (node (lf 2886000675) (lf 1144040757645852712) (lf 2886000675) (lf 2886000675)) (node (lf 1630279) (lf 1035944475413495872) (lf 1630279) (lf 1630279)) (node (lf 1148555360443547838) (lf 1130507971483648042) (lf 1148555360443547838) (lf 1148555360443547838)) (node (lf 1144019866924613643) (lf 107756703318048) (lf 1144019866924613643) (lf 1144019866924613643)))) (node (node (node (lf 10000343173) (lf 109961632350260) (lf 12348932144) (lf 10000343173)) (node (lf 103365704237220) (lf 116560446799924) (lf 103365704237220) (lf 103365704237220)) (node (lf 119311307530437) (lf 1117018066141511780) (lf 119311307530437) (lf 119311307530437)) (node (lf 3473717) (lf 675614714117668872) (lf 3473717) (lf 3473717))) (node (node (lf 1695919) (lf 10469851222) (lf 1695919) (lf 1695919)) (node (lf 105015642742935) (lf 139646433312820) (lf 105015642742935) (lf 105015642742935)) (node (lf 15369789603) (lf 134702523547656) (lf 15369789603) (lf 15369789603)) (node (lf 3375481) (lf 8191237149027105013768) (lf 3375481) (lf 3375481))) (node (node (lf 1270046982769172490) (lf 1035930175722176552) (lf 1270046982769172490) (lf 1270046982769172490)) (node (lf 140200551866543) (lf 981894682412384314) (lf 140200551866543) (lf 140200551866543)) (node (lf 2056403) (lf 134701314785312) (lf 2056403) (lf 2056403)) (node (lf 94567060389932) (lf 6272631657866327261206) (lf 94567060389932) (lf 94567060389932))) (node (node (lf 29140078338053) (lf 819749695953223724) (lf 29140078338053) (lf 29140078338053)) (node (lf 48933166964745) (lf 1026943873228505152) (lf 48933166964745) (lf 48933166964745)) (node (lf 3211529) (lf 138003608223792) (lf 3211529) (lf 3211529)) (node (lf 14631469067) (lf 7231871364596804927524) (lf 14631469067) (lf 14631469067)))) (node (node (node (lf 1237127) (lf 123157517402166) (lf 999906881764573252) (lf 1237127)) (node (lf 11745452199) (lf 105558888153140) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 1144039658134208598) (lf 1777753) (lf 1777753)) (node (lf 3375425) (lf 855758700152094728) (lf 3375425) (lf 3375425))) (node (node (lf 1812127763) (lf 1117018062383415396) (lf 1812127763) (lf 1812127763)) (node (lf 34638576050203) (lf 8412580088802280210486) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808365607) (lf 1130493675819008012) (lf 61029808365607) (lf 61029808365607)) (node (lf 9060024331) (lf 7969732107153134878732) (lf 9060024331) (lf 9060024331))) (node (node (lf 86321998758028) (lf 109958276907048) (lf 86321998758028) (lf 86321998758028)) (node (lf 106115624304824) (lf 1035930175722405946) (lf 106115624304824) (lf 106115624304824)) (node (lf 8523800631) (lf 1130494776941264932) (lf 8523800631) (lf 8523800631)) (node (lf 14227505163) (lf 972878684648833046) (lf 14227505163) (lf 14227505163))) (node (node (lf 30239724216359) (lf 981890283426283564) (lf 30239724216359) (lf 30239724216359)) (node (lf 14564270277) (lf 119860996145224) (lf 14564270277) (lf 14564270277)) (node (lf 3178773) (lf 1103500669115629636) (lf 3178773) (lf 3178773)) (node (lf 125358956118027) (lf 90167335845924) (lf 125358956118027) (lf 125358956118027))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144040757645852683) (lf 972868784883105830) (lf 77978150488493595035746308)) (node (lf 1333088032240467976) (lf 1144030865128407084) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 6375989323) (lf 123158724952136) (lf 6375989323) (lf 6375989323)) (node (lf 3162407) (lf 5460866824533992112136) (lf 3162407) (lf 3162407))) (node (node (lf 9887652990688889487364) (lf 119859653607488) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 12550856883) (lf 126458065109044) (lf 12550856883) (lf 12550856883)) (node (lf 1826911) (lf 125359358820452) (lf 1826911) (lf 1826911)) (node (lf 3277151) (lf 7453232278088559411208) (lf 3277151) (lf 3277151))) (node (node (lf 954848892909928580) (lf 1144008871808172072) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12953559213) (lf 1144014369366655030) (lf 12953559213) (lf 12953559213)) (node (lf 61030076604459) (lf 1103472078725873686) (lf 61030076604459) (lf 61030076604459)) (node (lf 10469851147) (lf 7231871355800711905300) (lf 10469851147) (lf 10469851147))) (node (node (lf 14966579351) (lf 139652607492136) (lf 14966579351) (lf 14966579351)) (node (lf 1613893) (lf 9372062984415078187066) (lf 1613893) (lf 1613893)) (node (lf 2056379) (lf 1103490771497566246) (lf 2056379) (lf 2056379)) (node (lf 1035930175722176523) (lf 747687700647411744) (lf 1035930175722176523) (lf 1035930175722176523)))) (node (node (node (lf 1089541) (lf 94568469397548) (lf 891806189405732906) (lf 1089541)) (node (lf 837765199679471754) (lf 8486529189186280128556) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843345) (lf 136353669906518) (lf 1843345) (lf 1843345)) (node (lf 3391789) (lf 666607513789169672) (lf 3391789) (lf 3391789))) (node (node (lf 1187975) (lf 14228357206) (lf 1187975) (lf 1187975)) (node (lf 11437512784544503480342) (lf 125359358771252) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1144037465621381278) (lf 1103463281693196296) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3457387) (lf 909828288926007304) (lf 3457387) (lf 3457387))) (node (node (lf 12416360585) (lf 119858981683240) (lf 12416360585) (lf 12416360585)) (node (lf 106115691405495) (lf 1144014369366818870) (lf 106115691405495) (lf 106115691405495)) (node (lf 811059) (lf 1130496975293464602) (lf 811059) (lf 811059)) (node (lf 125351036780551) (lf 7010456384819777716246) (lf 125351036780551) (lf 125351036780551))) (node (node (lf 15235063971) (lf 819749693805723692) (lf 15235063971) (lf 15235063971)) (node (lf 56630687948871) (lf 119859653034048) (lf 56630687948871) (lf 56630687948871)) (node (lf 3195139) (lf 134701583810602) (lf 3195139) (lf 3195139)) (node (lf 109960223178824) (lf 108863999754272) (lf 109960223178824) (lf 109960223178824)))) (node (node (node (lf 11074117765) (lf 15033663540) (lf 891820483057057840) (lf 11074117765)) (node (lf 103365704188044) (lf 1026920777309929524) (lf 103365704188044) (lf 103365704188044)) (node (lf 1098997070630109332) (lf 136353669906538) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3424567) (lf 7305586267904576503816) (lf 3424567) (lf 3424567))) (node (node (lf 2214731789) (lf 125358956576868) (lf 2214731789) (lf 2214731789)) (node (lf 9076653869361651925158) (lf 837769592020877366) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 1130511267736879112) (lf 1876069) (lf 1876069)) (node (lf 3473785) (lf 7969903241739952013320) (lf 3473785) (lf 3473785))) (node (node (lf 120407060603027) (lf 116561117970472) (lf 120407060603027) (lf 120407060603027)) (node (lf 7084410014100092207262) (lf 900822187169611834) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1728691) (lf 16844718112) (lf 1728691) (lf 1728691)) (node (lf 1026915279751708679) (lf 7969732112650693017622) (lf 1026915279751708679) (lf 1026915279751708679))) (node (node (lf 88255274414891845003001860) (lf 9371765739143089799212) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12101460469257547055112) (lf 1144037463540351040) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 3326217) (lf 134703329247300) (lf 3326217) (lf 3326217)) (node (lf 126458065109003) (lf 828755800930730020) (lf 126458065109003) (lf 126458065109003)))) (node (node (node (lf 40134926016521) (lf 1116992773615976502) (lf 999907981276201030) (lf 40134926016521)) (node (lf 35737416622125) (lf 1035933474257109044) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709622493385) (lf 1144050653250650198) (lf 123709622493385) (lf 123709622493385)) (node (lf 3547567) (lf 74774172925960) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 1144040759659315302) (lf 12013707411) (lf 12013707411)) (node (lf 1414164371814563866) (lf 900819986804178998) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 13208400238163494748198) (lf 1130507969470382092) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 94568469331979) (lf 828755799320117260) (lf 94568469331979) (lf 94568469331979))) (node (node (lf 103364630315148) (lf 15034122280) (lf 103364630315148) (lf 103364630315148)) (node (lf 12953551032) (lf 1035947773545726010) (lf 12953551032) (lf 12953551032)) (node (lf 17114800375) (lf 134702523777060) (lf 17114800375) (lf 17114800375)) (node (lf 125351036878859) (lf 8191237156723686408214) (lf 125351036878859) (lf 125351036878859))) (node (node (lf 56628540203047) (lf 864785693569187884) (lf 56628540203047) (lf 56628540203047)) (node (lf 1646729) (lf 116561655185480) (lf 1646729) (lf 1646729)) (node (lf 3162391) (lf 138001863524420) (lf 3162391) (lf 3162391)) (node (lf 136354072715384) (lf 972878685588357156) (lf 136354072715384) (lf 136354072715384))))) (node (node (node (node (lf 1335429) (lf 10469408808) (lf 909828290939273254) (lf 1335429)) (node (lf 58827831894059) (lf 1116987273641639980) (lf 58827831894059) (lf 58827831894059)) (node (lf 7449862223) (lf 9150611991234194735176) (lf 7449862223) (lf 7449862223)) (node (lf 3309863) (lf 6051162634893771505672) (lf 3309863) (lf 3309863))) (node (node (lf 702640716170477700) (lf 105563586117696) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 837769598262853778) (lf 14630436916) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12913288357382309134366) (lf 136354475212906) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3391845) (lf 828755799051681800) (lf 3391845) (lf 3391845))) (node (node (lf 10256777031044682629126) (lf 14227505192) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1564735) (lf 1117012566570106934) (lf 1564735) (lf 1564735)) (node (lf 13355938164155175485482) (lf 137998776008726) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 139648446849150) (lf 891794094777827348) (lf 139648446849150) (lf 139648446849150))) (node (node (lf 158331889238032) (lf 136354475212840) (lf 158331889238032) (lf 158331889238032)) (node (lf 125908377215173) (lf 8412616123096857378880) (lf 125908377215173) (lf 125908377215173)) (node (lf 2089087) (lf 1130522264866586662) (lf 2089087) (lf 2089087)) (node (lf 116561117970439) (lf 972867685371379744) (lf 116561117970439) (lf 116561117970439)))) (node (node (node (lf 4630585349) (lf 123156846313516) (lf 7969849217236121141290) (lf 4630585349)) (node (lf 24741897609229) (lf 1035922479409578028) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 14631469162) (lf 5839151123) (lf 5839151123)) (node (lf 3178801) (lf 828743704423596040) (lf 3178801) (lf 3178801))) (node (node (lf 1302667) (lf 126458065551462) (lf 1302667) (lf 1302667)) (node (lf 105015777091751) (lf 139653010145332) (lf 105015777091751) (lf 105015777091751)) (node (lf 1859683) (lf 1130488177992351752) (lf 1859683) (lf 1859683)) (node (lf 3285391) (lf 7231979435594699227144) (lf 3285391) (lf 3285391))) (node (node (lf 101165137297544) (lf 100062672109608) (lf 101165137297544) (lf 101165137297544)) (node (lf 106115691372719) (lf 981890284365807674) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056437) (lf 1130511268944838682) (lf 2056437) (lf 2056437)) (node (lf 126450682626059) (lf 747680004065984534) (lf 126450682626059) (lf 126450682626059))) (node (node (lf 12013887651) (lf 116559775694892) (lf 12013887651) (lf 12013887651)) (node (lf 927851487757353094) (lf 1116998268757917760) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 3260675) (lf 138001460478000) (lf 3260675) (lf 3260675)) (node (lf 1026930675532202056) (lf 972885277557686304) (lf 1026930675532202056) (lf 1026930675532202056)))) (node (node (node (lf 13221798021) (lf 136349911810100) (lf 108859033698352) (lf 13221798021)) (node (lf 4228259887) (lf 116560715268148) (lf 4228259887) (lf 4228259887)) (node (lf 52232775720983) (lf 126458467762262) (lf 52232775720983) (lf 52232775720983)) (node (lf 3391803) (lf 6125012661583527231496) (lf 3391803) (lf 3391803))) (node (node (lf 3288604689) (lf 139652607737982) (lf 3288604689) (lf 3288604689)) (node (lf 9076653868811560468630) (lf 8486340043499488362550) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603336999258325028) (lf 1103500665089097736) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3219847) (lf 675616912067182604) (lf 3219847) (lf 3219847))) (node (node (lf 8043492070650799079562) (lf 1035933474257109032) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 9371810785588483047582) (lf 119860996030522) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 2007253) (lf 138001863180320) (lf 2007253) (lf 2007253)) (node (lf 1116987274648551468) (lf 7969741119849947774998) (lf 1116987274648551468) (lf 1116987274648551468))) (node (node (lf 125355869642914) (lf 1008908582655574060) (lf 125355869642914) (lf 125355869642914)) (node (lf 110514274869385) (lf 9371972915721065496640) (lf 110514274869385) (lf 110514274869385)) (node (lf 3260685) (lf 1130511271360757822) (lf 3260685) (lf 3260685)) (node (lf 15033491542) (lf 7969759141945038684196) (lf 15033491542) (lf 15033491542)))) (node (node (node (lf 9740205152083120300038) (lf 116560716070970) (lf 7969876249829001691198) (lf 9740205152083120300038)) (node (lf 35737416605713) (lf 116561654906932) (lf 35737416605713) (lf 35737416605713)) (node (lf 14564368585) (lf 139653010899070) (lf 14564368585) (lf 14564368585)) (node (lf 3260743) (lf 828752500516749320) (lf 3260743) (lf 3260743))) (node (node (lf 14161207443) (lf 94561490010152) (lf 14161207443) (lf 14161207443)) (node (lf 103916399648923) (lf 9371846809433940754486) (lf 103916399648923) (lf 103916399648923)) (node (lf 15503777959) (lf 137998641659924) (lf 15503777959) (lf 15503777959)) (node (lf 105563585773579) (lf 972854491231944716) (lf 105563585773579) (lf 105563585773579))) (node (node (lf 4228128799) (lf 139652204838952) (lf 4228128799) (lf 4228128799)) (node (lf 5570601027) (lf 1026943872825851962) (lf 5570601027) (lf 5570601027)) (node (lf 16577781943) (lf 1103490771363348516) (lf 16577781943) (lf 16577781943)) (node (lf 139646432870411) (lf 855768595756744730) (lf 139646432870411) (lf 139646432870411))) (node (node (lf 88859811120685952352403462) (lf 981894681472860204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 12175328513094792527882) (lf 1035937872303800392) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 3293463) (lf 1130525565549002822) (lf 3293463) (lf 3293463)) (node (lf 15033253899) (lf 8191210142822503530532) (lf 15033253899) (lf 15033253899)))))) (node (node (node (node (node (lf 155653) (lf 1035953265466703883) (lf 8191246171619522560036) (lf 155653)) (node (lf 1035927981531652230) (lf 116559775973420) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 981897982089117834) (lf 1026940575230492744) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3178785) (lf 1130525565817438282) (lf 3178785) (lf 3178785))) (node (node (lf 352267) (lf 1035930179346415674) (lf 972881980499361854) (lf 352267)) (node (lf 11215908654132681310224) (lf 1035937872303685684) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 122610245066907) (lf 126458467795046) (lf 122610245066907) (lf 122610245066907)) (node (lf 3490121) (lf 7969732104954111623176) (lf 3490121) (lf 3490121))) (node (node (lf 10537312403) (lf 116559775629352) (lf 10537312403) (lf 10537312403)) (node (lf 9224227824150620029082) (lf 1035944474742407222) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2040039) (lf 137998641790996) (lf 2040039) (lf 2040039)) (node (lf 14631010315) (lf 7231799298206673846292) (lf 14631010315) (lf 14631010315))) (node (node (lf 4228112407) (lf 136347495612456) (lf 4228112407) (lf 4228112407)) (node (lf 15235326147) (lf 8486529196882861523002) (lf 15235326147) (lf 15235326147)) (node (lf 206716307161176) (lf 134701314867238) (lf 206716307161176) (lf 206716307161176)) (node (lf 1026920777309929483) (lf 738675008666370074) (lf 1026920777309929483) (lf 1026920777309929483)))) (node (node (node (lf 1204363) (lf 14228357160) (lf 7969849215037097885734) (lf 1204363)) (node (lf 96218878664867) (lf 119858311020588) (lf 96218878664867) (lf 96218878664867)) (node (lf 14966972619) (lf 1117002666804592712) (lf 14966972619) (lf 14966972619)) (node (lf 3162411) (lf 7231754255613330292744) (lf 3162411) (lf 3162411))) (node (node (lf 253969) (lf 119860190478408) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 139646433148980) (lf 1499191) (lf 1499191)) (node (lf 140202833862815) (lf 1144039658134257764) (lf 140202833862815) (lf 140202833862815)) (node (lf 3359079) (lf 891787497708060680) (lf 3359079) (lf 3359079))) (node (node (lf 819742003734659206) (lf 7113965608) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 69823350956079) (lf 1117015865104990262) (lf 69823350956079) (lf 69823350956079)) (node (lf 69826438324271) (lf 1130514567211335702) (lf 69826438324271) (lf 69826438324271)) (node (lf 105557411561483) (lf 101165002768404) (lf 105557411561483) (lf 105557411561483))) (node (node (lf 1335331) (lf 1144039658134208552) (lf 1335331) (lf 1335331)) (node (lf 8412670170696942895236) (lf 119860996079680) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 140204310257855) (lf 134701583302698) (lf 140204310257855) (lf 140204310257855)) (node (lf 105560230330375) (lf 891803990382395424) (lf 105560230330375) (lf 105560230330375)))) (node (node (node (lf 4630683653) (lf 100066027552820) (lf 108863999754288) (lf 4630683653)) (node (lf 103915460059301) (lf 9372062976718496792620) (lf 103915460059301) (lf 103915460059301)) (node (lf 14698569923) (lf 136354475966584) (lf 14698569923) (lf 14698569923)) (node (lf 3375413) (lf 675614713043927048) (lf 3375413) (lf 3375413))) (node (node (lf 1695879) (lf 15033663574) (lf 1695879) (lf 1695879)) (node (lf 135802102669463) (lf 1117019159478976564) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181492323) (lf 1130496974085505032) (lf 7181492323) (lf 7181492323)) (node (lf 3391859) (lf 7305793433487435923464) (lf 3391859) (lf 3391859))) (node (node (lf 1269787) (lf 119859250151464) (lf 1269787) (lf 1269787)) (node (lf 105015911309487) (lf 9150449853951027707962) (lf 105015911309487) (lf 105015911309487)) (node (lf 2023635) (lf 137999044952090) (lf 2023635) (lf 2023635)) (node (lf 94561490010123) (lf 972859988789952534) (lf 94561490010123) (lf 94561490010123))) (node (node (lf 29140078370853) (lf 1116987273641361452) (lf 29140078370853) (lf 29140078370853)) (node (lf 1646665) (lf 119859653197888) (lf 1646665) (lf 1646665)) (node (lf 3547567) (lf 134704670638128) (lf 3547567) (lf 3547567)) (node (lf 1117002668079775816) (lf 6272640672762163413028) (lf 1117002668079775816) (lf 1117002668079775816)))) (node (node (node (lf 319495) (lf 116560447635510) (lf 104465953570878) (lf 319495)) (node (lf 4228243495) (lf 1144016568389681204) (lf 4228243495) (lf 4228243495)) (node (lf 65426780905495) (lf 15033253974) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277119) (lf 765686706262507528) (lf 3277119) (lf 3277119))) (node (node (lf 1543675923) (lf 139653010391166) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 864791189785149494) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369543845) (lf 137997836992520) (lf 15369543845) (lf 15369543845)) (node (lf 3441023) (lf 7231862344203410636812) (lf 3441023) (lf 3441023))) (node (node (lf 103914386186389) (lf 119860189790248) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028256) (lf 1117009268303659066) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121147447) (lf 134705073340448) (lf 8121147447) (lf 8121147447)) (node (lf 109960223064116) (lf 972859988790083606) (lf 109960223064116) (lf 109960223064116))) (node (node (lf 1368103) (lf 9371783753541599313964) (lf 1368103) (lf 1368103)) (node (lf 14564270277) (lf 1144019866924957760) (lf 14564270277) (lf 14564270277)) (node (lf 3260687) (lf 138001460871230) (lf 3260687) (lf 3260687)) (node (lf 15034171399) (lf 891802890870849572) (lf 15034171399) (lf 15034171399))))) (node (node (node (node (lf 286731) (lf 126450951569419) (lf 828755801064947750) (lf 286731)) (node (lf 26940786663433) (lf 1035944474071318572) (lf 26940786663433) (lf 26940786663433)) (node (lf 565261) (lf 1144034165542338632) (lf 565261) (lf 565261)) (node (lf 3293473) (lf 138003205701720) (lf 3293473) (lf 3293473))) (node (node (lf 1400971) (lf 900825489059938368) (lf 972885279034245188) (lf 1400971)) (node (lf 3557187619) (lf 14631469108) (lf 3557187619) (lf 3557187619)) (node (lf 1126021967331868826) (lf 139652607492202) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3178841) (lf 7010510420318724866056) (lf 3178841) (lf 3178841))) (node (node (lf 14295474325) (lf 1035922479140667432) (lf 14295474325) (lf 14295474325)) (node (lf 12953559227) (lf 123157516828726) (lf 12953559227) (lf 12953559227)) (node (lf 2040009) (lf 137998642298900) (lf 2040009) (lf 2040009)) (node (lf 125354795688036) (lf 7231862348601457147924) (lf 125354795688036) (lf 125354795688036))) (node (node (lf 12819095707) (lf 126458467762216) (lf 12819095707) (lf 12819095707)) (node (lf 14161633475) (lf 9371981919621785370682) (lf 14161633475) (lf 14161633475)) (node (lf 1121531563521802424) (lf 1130507971215212582) (lf 1121531563521802424) (lf 1121531563521802424)) (node (lf 116560715268107) (lf 855785094605422618) (lf 116560715268107) (lf 116560715268107)))) (node (node (node (lf 1597587) (lf 125354795368488) (lf 7969885243834116915238) (lf 1597587)) (node (lf 783720904639398026) (lf 123156845903916) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1843407) (lf 125358553464918) (lf 1843407) (lf 1843407)) (node (lf 3309867) (lf 630578722004631560) (lf 3309867) (lf 3309867))) (node (node (lf 647215) (lf 109961632628808) (lf 647215) (lf 647215)) (node (lf 11437512784544503578662) (lf 14630600756) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008928926708908190) (lf 9372063008604333998182) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3359083) (lf 855785093397463048) (lf 3359083) (lf 3359083))) (node (node (lf 12416376969) (lf 864791188308672552) (lf 12416376969) (lf 12416376969)) (node (lf 69823216672799) (lf 9371972910223507357750) (lf 69823216672799) (lf 69823216672799)) (node (lf 13503584176538181550126) (lf 137999044313114) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 14630060043) (lf 8191327227616722354196) (lf 14630060043) (lf 14630060043))) (node (node (lf 11208532131) (lf 136347495776296) (lf 11208532131) (lf 11208532131)) (node (lf 47834058006599) (lf 116561118314560) (lf 47834058006599) (lf 47834058006599)) (node (lf 140204511576254) (lf 1130512369530224682) (lf 140204511576254) (lf 140204511576254)) (node (lf 116561654906887) (lf 108856349163552) (lf 116561654906887) (lf 116561654906887)))) (node (node (node (lf 11074084997) (lf 14228357172) (lf 882809985133166640) (lf 11074084997)) (node (lf 95119165653132) (lf 100061329932340) (lf 95119165653132) (lf 95119165653132)) (node (lf 117112149942421) (lf 1144039663905783908) (lf 117112149942421) (lf 117112149942421)) (node (lf 3522869) (lf 828744803935240200) (lf 3522869) (lf 3522869))) (node (node (lf 7600842271574581133446) (lf 136349911810134) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505322647) (lf 1144050653250650164) (lf 135802505322647) (lf 135802505322647)) (node (lf 15504007363) (lf 138001058430984) (lf 15504007363) (lf 15504007363)) (node (lf 3408249) (lf 882780301137838088) (lf 3408249) (lf 3408249))) (node (node (lf 10404224882845061103626) (lf 102261695397928) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 140200551866527) (lf 1008916280176607290) (lf 140200551866527) (lf 140200551866527)) (node (lf 2056371) (lf 137999849668640) (lf 2056371) (lf 2056371)) (node (lf 119858310512651) (lf 738672805482364950) (lf 119858310512651) (lf 119858310512651))) (node (node (lf 55528894341157) (lf 981884785868062764) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933166948361) (lf 1035951072483262528) (lf 48933166948361) (lf 48933166948361)) (node (lf 3227913) (lf 16442572848) (lf 3227913) (lf 3227913)) (node (lf 14631469195) (lf 7305658340891777351716) (lf 14631469195) (lf 14631469195)))) (node (node (node (lf 1368199) (lf 1026920781068402742) (lf 107764488454212) (lf 1368199)) (node (lf 12819226795) (lf 119859652853812) (lf 12819226795) (lf 12819226795)) (node (lf 66526426882121) (lf 126450951569494) (lf 66526426882121) (lf 66526426882121)) (node (lf 3408193) (lf 882780298318970888) (lf 3408193) (lf 3408193))) (node (node (lf 5570224147) (lf 1144039660147687524) (lf 5570224147) (lf 5570224147)) (node (lf 32439015923739) (lf 8486367065097252634678) (lf 32439015923739) (lf 32439015923739)) (node (lf 61029808136231) (lf 1130494775330652172) (lf 61029808136231) (lf 61029808136231)) (node (lf 14228185099) (lf 828753600296828940) (lf 14228185099) (lf 14228185099))) (node (node (lf 103364630364308) (lf 1117002666804314152) (lf 103364630364308) (lf 103364630364308)) (node (lf 106115624304824) (lf 1144016568389910586) (lf 106115624304824) (lf 106115624304824)) (node (lf 7986798679) (lf 1130496975964553252) (lf 7986798679) (lf 7986798679)) (node (lf 14630158343) (lf 8191210135125922136086) (lf 14630158343) (lf 14630158343))) (node (node (lf 56628003282983) (lf 1008911881190506540) (lf 56628003282983) (lf 56628003282983)) (node (lf 13490495625) (lf 123159531028552) (lf 13490495625) (lf 13490495625)) (node (lf 3195157) (lf 1103503967650562116) (lf 3195157) (lf 3195157)) (node (lf 126458467762187) (lf 855785095276511268) (lf 126458467762187) (lf 126458467762187))))) (node (node (node (node (lf 1106053) (lf 136347495776267) (lf 855785095410728998) (lf 1106053)) (node (lf 1333091880732491784) (lf 123156845740076) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7449731147) (lf 1117015866312949832) (lf 7449731147) (lf 7449731147)) (node (lf 3211559) (lf 5534653800828964536328) (lf 3211559) (lf 3211559))) (node (node (lf 95118293082253) (lf 123158188490816) (lf 95118293082253) (lf 95118293082253)) (node (lf 12282388643) (lf 14227947572) (lf 12282388643) (lf 12282388643)) (node (lf 69825364418639) (lf 1117018066946818148) (lf 69825364418639) (lf 69825364418639)) (node (lf 3318163) (lf 7969741112153366380552) (lf 3318163) (lf 3318163))) (node (node (lf 1237015) (lf 100059182432296) (lf 1237015) (lf 1237015)) (node (lf 12953559197) (lf 123159933534262) (lf 12953559197) (lf 12953559197)) (node (lf 1630363545429098570) (lf 1130493676490096662) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 136349911810059) (lf 7305658332095684329492) (lf 136349911810059) (lf 136349911810059))) (node (node (lf 14966841503) (lf 125359358771240) (lf 14966841503) (lf 14966841503)) (node (lf 6778593349) (lf 954873085050814528) (lf 6778593349) (lf 6778593349)) (node (lf 2056381) (lf 1130512369261789222) (lf 2056381) (lf 2056381)) (node (lf 102261695397899) (lf 90163174998048) (lf 102261695397899) (lf 102261695397899)))) (node (node (node (lf 872488965) (lf 900814493943660588) (lf 972870983906361386) (lf 872488965)) (node (lf 1417261) (lf 1026915280154820652) (lf 1417261) (lf 1417261)) (node (lf 123159128375440) (lf 139652204838998) (lf 123159128375440) (lf 123159128375440)) (node (lf 3440941) (lf 6051198663690790535176) (lf 3440941) (lf 3440941))) (node (node (lf 1302673) (lf 14631469212) (lf 1302673) (lf 1302673)) (node (lf 105015777091763) (lf 126458870415412) (lf 105015777091763) (lf 105015777091763)) (node (lf 1144036915530023070) (lf 1130484879457419272) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3539307) (lf 972878683709308936) (lf 3539307) (lf 3539307))) (node (node (lf 14563844233) (lf 123157516566568) (lf 14563844233) (lf 14563844233)) (node (lf 106115691405487) (lf 7379562422871689527354) (lf 106115691405487) (lf 106115691405487)) (node (lf 679987) (lf 137999044444186) (lf 679987) (lf 679987)) (node (lf 125351036780555) (lf 7969687076654419230742) (lf 125351036780555) (lf 125351036780555))) (node (node (lf 11476983971) (lf 837764092583641132) (lf 11476983971) (lf 11476983971)) (node (lf 98530627489893313900199942) (lf 123158187917376) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 3219847) (lf 138000118693930) (lf 3219847) (lf 3219847)) (node (lf 119860189790219) (lf 12348932128) (lf 119860189790219) (lf 119860189790219)))) (node (node (node (lf 13221601413) (lf 125354795368500) (lf 972885277557686320) (lf 13221601413)) (node (lf 1433647) (lf 1144014369366392884) (lf 1433647) (lf 1433647)) (node (lf 1098995421161226388) (lf 1144050659022061688) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3473719) (lf 8191029983444245594120) (lf 3473719) (lf 3473719))) (node (node (lf 3288473613) (lf 126458468204646) (lf 3288473613) (lf 3288473613)) (node (lf 9076653869361651925142) (lf 981886985562439734) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 55531981545509) (lf 1103490769484300296) (lf 55531981545509) (lf 55531981545509)) (node (lf 3506553) (lf 909801898902110216) (lf 3506553) (lf 3506553))) (node (node (lf 120409073885339) (lf 105558888153128) (lf 120409073885339) (lf 120409073885339)) (node (lf 9371810785588751548590) (lf 9150485882748046737466) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 9224480056518695862450) (lf 16845832224) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 1026915279751708683) (lf 8191093041535610290198) (lf 1026915279751708683) (lf 1026915279751708683))) (node (node (lf 125905692565667) (lf 7379535393577343860780) (lf 125905692565667) (lf 125905692565667)) (node (lf 1477229061188665352) (lf 8486529200181396406336) (lf 1477229061188665352) (lf 1477229061188665352)) (node (lf 3178765) (lf 134703463465030) (lf 3178765) (lf 3178765)) (node (lf 14227947531) (lf 7010528450110397169700) (lf 14227947531) (lf 14227947531)))) (node (node (node (lf 9740061023700435124228) (lf 1144014371380248630) (lf 108864000081990) (lf 9740061023700435124228)) (node (lf 35737416622121) (lf 105560230330420) (lf 35737416622121) (lf 35737416622121)) (node (lf 136904298930389) (lf 125359359737956) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162439) (lf 6125057697579801018376) (lf 3162439) (lf 3162439))) (node (node (lf 14161191059) (lf 136349911810154) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 981894682143948854) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 108203214782563297027211302) (lf 137998105427980) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 10469408779) (lf 7969759128750899150860) (lf 10469408779) (lf 10469408779))) (node (node (lf 1302559) (lf 125358553464872) (lf 1302559) (lf 1302559)) (node (lf 1597507) (lf 119859250544698) (lf 1597507) (lf 1597507)) (node (lf 16712130743) (lf 138001058660388) (lf 16712130743) (lf 16712130743)) (node (lf 125353654517812) (lf 7969885235038023893014) (lf 125353654517812) (lf 125353654517812))) (node (node (lf 88858040197222780681601030) (lf 9150449846254446313516) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 1117009269243183176) (lf 1663051) (lf 1663051)) (node (lf 3211543) (lf 1130514570432561222) (lf 3211543) (lf 3211543)) (node (lf 125359359058020) (lf 7231979450987862016036) (lf 125359359058020) (lf 125359359058020))))) (node (node (node (node (lf 1597573) (lf 100066027552808) (lf 972878685722574886) (lf 1597573)) (node (lf 90067113590792198824411146) (lf 1144008871808516140) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1695947) (lf 9371972920119112007752) (lf 1695947) (lf 1695947)) (node (lf 3326247) (lf 6124949611188743929864) (lf 3326247) (lf 3326247))) (node (node (lf 774698310208405636) (lf 1116998271174115392) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 169328347856932) (lf 15033090100) (lf 169328347856932) (lf 169328347856932)) (node (lf 123710025195727) (lf 139653010145386) (lf 123710025195727) (lf 123710025195727)) (node (lf 3424613) (lf 7453250292487068925960) (lf 3424613) (lf 3424613))) (node (node (lf 10256777044239291965446) (lf 14630158376) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 35738356244535) (lf 1144034164334379062) (lf 35738356244535) (lf 35738356244535)) (node (lf 69826438324327) (lf 138001058545686) (lf 69826438324327) (lf 69826438324327)) (node (lf 94560953106439) (lf 855785094202769428) (lf 94560953106439) (lf 94560953106439))) (node (node (lf 158333969637406) (lf 139653010145320) (lf 158333969637406) (lf 158333969637406)) (node (lf 125908377182341) (lf 8486403099391829803072) (lf 125908377182341) (lf 125908377182341)) (node (lf 69826438225983) (lf 1103503965637296166) (lf 69826438225983) (lf 69826438225983)) (node (lf 116561117970443) (lf 91262686642208) (lf 116561117970443) (lf 116561117970443)))) (node (node (node (lf 1409392645) (lf 1026915283510263852) (lf 7305793452179133595690) (lf 1409392645)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 1522263958621798418) (lf 136354073313400) (lf 1522263958621798418) (lf 1522263958621798418)) (node (lf 3211569) (lf 7010429355525432049672) (lf 3211569) (lf 3211569))) (node (node (lf 1433739) (lf 14228357226) (lf 1433739) (lf 1433739)) (node (lf 105015777091735) (lf 1035953265466703924) (lf 105015777091735) (lf 105015777091735)) (node (lf 6913040483) (lf 134699301470216) (lf 6913040483) (lf 6913040483)) (node (lf 3309935) (lf 7305766411889671651336) (lf 3309935) (lf 3309935))) (node (node (lf 118757323341960) (lf 1144014369366392872) (lf 118757323341960) (lf 118757323341960)) (node (lf 106115691372703) (lf 1008911882130030650) (lf 106115691372703) (lf 106115691372703)) (node (lf 2007251) (lf 1130512368456482842) (lf 2007251) (lf 2007251)) (node (lf 136348502523944) (lf 82466593570838) (lf 136348502523944) (lf 136348502523944))) (node (node (lf 15235113123) (lf 119858310578220) (lf 15235113123) (lf 15235113123)) (node (lf 8486430125394151096454) (lf 1144019866924793920) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 3285391) (lf 134703328297008) (lf 3285391) (lf 3285391)) (node (lf 1035937874518523976) (lf 107759522054176) (lf 1035937874518523976) (lf 1035937874518523976)))) (node (node (node (lf 7231862348606289805445) (lf 139648446742580) (lf 999917870841004080) (lf 7231862348606289805445)) (node (lf 7449485359) (lf 102260353220660) (lf 7449485359) (lf 7449485359)) (node (lf 48934106488855) (lf 136354072559702) (lf 48934106488855) (lf 48934106488855)) (node (lf 3440955) (lf 693629112627183624) (lf 3440955) (lf 3440955))) (node (node (lf 9731940489) (lf 125359359230052) (lf 9731940489) (lf 9731940489)) (node (lf 12953526455) (lf 9150422830154240180278) (lf 12953526455) (lf 12953526455)) (node (lf 1603336999258325028) (lf 1130522262853320712) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3416479) (lf 7231799293808627335180) (lf 3416479) (lf 3416479))) (node (node (lf 8043618172539944263818) (lf 105560230330408) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 9371806279240076607646) (lf 123159530913850) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 2023543) (lf 134703462531104) (lf 2023543) (lf 2023543)) (node (lf 1116987273641295883) (lf 8191102048734865047574) (lf 1116987273641295883) (lf 1116987273641295883))) (node (node (lf 1026915284114751620) (lf 8412553061706957799468) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14564270279) (lf 1035933474525855808) (lf 14564270279) (lf 14564270279)) (node (lf 3293453) (lf 1130512370872401982) (lf 3293453) (lf 3293453)) (node (lf 126452897726550) (lf 765702103988781092) (lf 126452897726550) (lf 126452897726550)))) (node (node (node (lf 900799099506311300) (lf 102265051070522) (lf 882809987951788094) (lf 900799099506311300)) (node (lf 35737416572945) (lf 109956934729780) (lf 35737416572945) (lf 35737416572945)) (node (lf 16711885013) (lf 1035953273251348580) (lf 16711885013) (lf 16711885013)) (node (lf 3293511) (lf 7010501413119470108680) (lf 3293511) (lf 3293511))) (node (node (lf 12013756563) (lf 819749693805658152) (lf 12013756563) (lf 12013756563)) (node (lf 103916399583387) (lf 116560447062070) (lf 103916399583387) (lf 103916399583387)) (node (lf 1108012517094375590) (lf 1103472078591655956) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 14228357127) (lf 882806691430170636) (lf 14228357127) (lf 14228357127))) (node (node (lf 6375612447) (lf 14630436904) (lf 6375612447) (lf 6375612447)) (node (lf 5033746499) (lf 1035951072080609338) (lf 5033746499) (lf 5033746499)) (node (lf 1144050661371723958) (lf 1103500666968145956) (lf 1144050661371723958) (lf 1144050661371723958)) (node (lf 864791188308672523) (lf 6125057707475405668378) (lf 864791188308672523) (lf 864791188308672523))) (node (node (lf 100617059360931) (lf 8412616112101741101100) (lf 100617059360931) (lf 100617059360931)) (node (lf 981897982089117834) (lf 109958277021768) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3162395) (lf 134703462858822) (lf 3162395) (lf 3162395)) (node (lf 136354475335800) (lf 7305793448880598712356) (lf 136354475335800) (lf 136354475335800)))))) (node (node (node (node (node (lf 286725) (lf 125351439925259) (lf 891802893555384356) (lf 286725)) (node (lf 8486322024707295297670) (lf 119860995915820) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 614469) (lf 1035947774485250120) (lf 614469) (lf 614469)) (node (lf 3211553) (lf 134703731294282) (lf 3211553) (lf 3211553))) (node (node (lf 614411) (lf 102265051234362) (lf 7453376426261984362564) (lf 614411)) (node (lf 1466419) (lf 1117002666804314164) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 1117019166055792742) (lf 122610245001371) (lf 122610245001371)) (node (lf 3195211) (lf 738665113061720072) (lf 3195211) (lf 3195211))) (node (node (lf 14295408787) (lf 119858310512680) (lf 14295408787) (lf 14295408787)) (node (lf 9224227824150619963546) (lf 116560447225910) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892553) (lf 1130507970007253012) (lf 1892553) (lf 1892553)) (node (lf 14631010443) (lf 891794094777696276) (lf 14631010443) (lf 14631010443))) (node (node (lf 6375596055) (lf 139646433148968) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 9150611983537613340730) (lf 13624729795) (lf 13624729795)) (node (lf 25233924184) (lf 137999849750566) (lf 25233924184) (lf 25233924184)) (node (lf 1035927976698888203) (lf 828753601236353050) (lf 1035927976698888203) (lf 1035927976698888203)))) (node (node (node (lf 1335435) (lf 10469687336) (lf 7305793449980110340134) (lf 1335435)) (node (lf 102816082665643) (lf 1117012565899018284) (lf 102816082665643) (lf 102816082665643)) (node (lf 14966972615) (lf 9372062992111659581512) (lf 14966972615) (lf 14966972615)) (node (lf 3195179) (lf 7305541231908302716936) (lf 3195179) (lf 3195179))) (node (node (lf 647185) (lf 123158725361736) (lf 647185) (lf 647185)) (node (lf 30239992635415) (lf 15034171444) (lf 30239992635415) (lf 30239992635415)) (node (lf 140202699612367) (lf 9372063007504822370404) (lf 140202699612367) (lf 140202699612367)) (node (lf 3408231) (lf 909801896485978120) (lf 3408231) (lf 3408231))) (node (node (lf 10134659209) (lf 136347495333928) (lf 10134659209) (lf 10134659209)) (node (lf 69823350956063) (lf 1144037462869262390) (lf 69823350956063) (lf 69823350956063)) (node (lf 69826438291535) (lf 1103503964563554326) (lf 69826438291535) (lf 69826438291535)) (node (lf 109960223064104) (lf 7305793440084505690132) (lf 109960223064104) (lf 109960223064104))) (node (node (lf 2617548835) (lf 126450951569448) (lf 2617548835) (lf 2617548835)) (node (lf 1026937276495052932) (lf 123159530963008) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 140204511772894) (lf 138000118186026) (lf 140204511772894) (lf 140204511772894)) (node (lf 105560230330379) (lf 972868784883023904) (lf 105560230330379) (lf 105560230330379)))) (node (node (node (lf 4630814725) (lf 102265050841140) (lf 111063023042608) (lf 4630814725)) (node (lf 95119232770189) (lf 837769590141796404) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569875) (lf 139653010849918) (lf 14698569875) (lf 14698569875)) (node (lf 3391797) (lf 6051207670890045292552) (lf 3391797) (lf 3391797))) (node (node (lf 1433759) (lf 125354795368534) (lf 1433759) (lf 1433759)) (node (lf 105015642841255) (lf 1144040757645852724) (lf 105015642841255) (lf 105015642841255)) (node (lf 15504023779) (lf 134699301601288) (lf 15504023779) (lf 15504023779)) (node (lf 3424627) (lf 7453367386077380771848) (lf 3424627) (lf 3424627))) (node (node (lf 10404224882845061103626) (lf 123157785034792) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 105015911309471) (lf 954873084648161338) (lf 105015911309471) (lf 105015911309471)) (node (lf 2023603) (lf 134701180551200) (lf 2023603) (lf 2023603)) (node (lf 900814492534374444) (lf 999881586956828694) (lf 900814492534374444) (lf 900814492534374444))) (node (node (lf 55528357437477) (lf 1144008871808237612) (lf 55528357437477) (lf 55528357437477)) (node (lf 48933166964805) (lf 1117012567241195584) (lf 48933166964805) (lf 48933166964805)) (node (lf 3383707) (lf 138003205521456) (lf 3383707) (lf 3383707)) (node (lf 1144024265575612488) (lf 747687701318516772) (lf 1144024265575612488) (lf 1144024265575612488)))) (node (node (node (lf 581639) (lf 100066027814966) (lf 891820490707484740) (lf 581639)) (node (lf 7449468967) (lf 900825483422728244) (lf 7449468967) (lf 7449468967)) (node (lf 103367511432038939215151174) (lf 139653010145366) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3309887) (lf 74770012176392) (lf 3309887) (lf 3309887))) (node (node (lf 1812111379) (lf 1035953269090599012) (lf 1812111379) (lf 1812111379)) (node (lf 1531963) (lf 981890284097372214) (lf 1531963) (lf 1531963)) (node (lf 1099004218327990436) (lf 137998104789004) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3473791) (lf 7305649320498383061004) (lf 3473791) (lf 3473791))) (node (node (lf 103914386186381) (lf 123158724673576) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926222913568) (lf 1144030866067931194) (lf 175926222913568) (lf 175926222913568)) (node (lf 8523800679) (lf 138003608223776) (lf 8523800679) (lf 8523800679)) (node (lf 109960491499572) (lf 999881586956959766) (lf 109960491499572) (lf 109960491499572))) (node (node (lf 30239321546787) (lf 954868685662060588) (lf 30239321546787) (lf 30239321546787)) (node (lf 1646789) (lf 9372062987713613070400) (lf 1646789) (lf 1646789)) (node (lf 3293455) (lf 1103490773510832196) (lf 3293455) (lf 3293455)) (node (lf 15034171403) (lf 909817289648767012) (lf 15034171403) (lf 15034171403))))) (node (node (node (node (lf 286739) (lf 1117019159478976523) (lf 101166210220070) (lf 286739)) (node (lf 26940786647049) (lf 116559776137260) (lf 26940786647049) (lf 26940786647049)) (node (lf 1695823) (lf 1026943873765376072) (lf 1695823) (lf 1695823)) (node (lf 3195173) (lf 134705073471582) (lf 3195173) (lf 3195173))) (node (node (lf 1663115) (lf 116561118724160) (lf 7969903275824812474438) (lf 1663115)) (node (lf 3557187603) (lf 15034122292) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331803290) (lf 1144050659424714872) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227993) (lf 7231871349203642138632) (lf 3227993) (lf 3227993))) (node (node (lf 14295408773) (lf 94565113888808) (lf 14295408773) (lf 14295408773)) (node (lf 12685107373) (lf 1026920777310191670) (lf 12685107373) (lf 12685107373)) (node (lf 136354878750920) (lf 1130488178931875862) (lf 136354878750920) (lf 136354878750920)) (node (lf 126454307012619) (lf 747678905225494548) (lf 126454307012619) (lf 126454307012619))) (node (node (lf 14966579355) (lf 14630600744) (lf 14966579355) (lf 14966579355)) (node (lf 15235375299) (lf 1116994970223198266) (lf 15235375299) (lf 15235375299)) (node (lf 2089211) (lf 1103489671985922086) (lf 2089211) (lf 2089211)) (node (lf 123157785034763) (lf 101165405421594) (lf 123157785034763) (lf 123157785034763)))) (node (node (node (lf 1597603) (lf 136349911810088) (lf 972868786359828518) (lf 1597603)) (node (lf 837765199746654346) (lf 1117015864433901612) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 1843401) (lf 126458065109078) (lf 1843401) (lf 1843401)) (node (lf 3326251) (lf 5534689829625983565832) (lf 3326251) (lf 3326251))) (node (node (lf 81605370723245044590002182) (lf 1117002669220626504) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11437512784544503578646) (lf 136354072559668) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1144037465621479582) (lf 1144050653250650218) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3391851) (lf 882806691161735176) (lf 3391851) (lf 3391851))) (node (node (lf 14563860617) (lf 900819985864507432) (lf 14563860617) (lf 14563860617)) (node (lf 96111964126363120197550110) (lf 9150620988537844842550) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 974947) (lf 1130493676758532122) (lf 974947) (lf 974947)) (node (lf 15033491496) (lf 972858890755178516) (lf 15033491496) (lf 15033491496))) (node (node (lf 11476967587) (lf 139646433312808) (lf 11476967587) (lf 11476967587)) (node (lf 56630151028807) (lf 1117009268706312256) (lf 56630151028807) (lf 56630151028807)) (node (lf 3162371) (lf 1130514568553513002) (lf 3162371) (lf 3162371)) (node (lf 116561655423048) (lf 118753161773088) (lf 116561655423048) (lf 116561655423048)))) (node (node (node (lf 13221568645) (lf 10469687348) (lf 891817184522125360) (lf 13221568645)) (node (lf 103365704237196) (lf 119858981683252) (lf 103365704237196) (lf 103365704237196)) (node (lf 119311307415701) (lf 1117019165653139558) (lf 119311307415701) (lf 119311307415701)) (node (lf 3359031) (lf 7010438362724686807048) (lf 3359031) (lf 3359031))) (node (node (lf 1187857) (lf 139648446742614) (lf 1187857) (lf 1187857)) (node (lf 135801968320663) (lf 7379535399074901999670) (lf 135801968320663) (lf 135801968320663)) (node (lf 15504007331) (lf 1130507969201946632) (lf 15504007331) (lf 15504007331)) (node (lf 3424633) (lf 7453376393276635529224) (lf 3424633) (lf 3424633))) (node (node (lf 102815008792731) (lf 1144016568389681192) (lf 102815008792731) (lf 102815008792731)) (node (lf 140200551833775) (lf 8412616119798322495546) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859795) (lf 138000118136864) (lf 1859795) (lf 1859795)) (node (lf 119858311290924) (lf 7010501420816051503126) (lf 119858311290924) (lf 119858311290924))) (node (node (lf 55528894275589) (lf 1008906383632285740) (lf 55528894275589) (lf 55528894275589)) (node (lf 1477229061188665412) (lf 123158188081216) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 3260681) (lf 16845226032) (lf 3260681) (lf 3260681)) (node (lf 125358553751652) (lf 7969741127546529169444) (lf 125358553751652) (lf 125358553751652)))) (node (node (node (lf 1630343) (lf 1035927980323160118) (lf 909835988728627270) (lf 1630343)) (node (lf 12819226791) (lf 123158187737140) (lf 12819226791) (lf 12819226791)) (node (lf 189121973370952) (lf 1117019159478976598) (lf 189121973370952) (lf 189121973370952)) (node (lf 3440961) (lf 891787497707929608) (lf 3440961) (lf 3440961))) (node (node (lf 10134659219) (lf 126454307045478) (lf 10134659219) (lf 10134659219)) (node (lf 1414164371814629418) (lf 864791191127326774) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400242012121219142) (lf 1130496974353940492) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 10470088744) (lf 7010510422517748121612) (lf 10470088744) (lf 10470088744))) (node (node (lf 103364630364300) (lf 1144024264971190312) (lf 103364630364300) (lf 103364630364300)) (node (lf 12953567420) (lf 123159933567034) (lf 12953567420) (lf 12953567420)) (node (lf 7986798647) (lf 134701180649508) (lf 7986798647) (lf 7986798647)) (node (lf 14630871092) (lf 7305793441184017317910) (lf 14630871092) (lf 14630871092))) (node (node (lf 56628540153895) (lf 8412580083304722071596) (lf 56628540153895) (lf 56628540153895)) (node (lf 1777865) (lf 1026937276695609416) (lf 1777865) (lf 1777865)) (node (lf 3227925) (lf 1130525565414785092) (lf 3227925) (lf 3227925)) (node (lf 14630600715) (lf 882806693040783396) (lf 14630600715) (lf 14630600715))))) (node (node (node (node (lf 1138821) (lf 139646433312779) (lf 882806693175001126) (lf 1138821)) (node (lf 1400875) (lf 1026915279752052780) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 1144037464077221960) (lf 6375989319) (lf 6375989319)) (node (lf 3227943) (lf 5682227753418909384712) (lf 3227943) (lf 3227943))) (node (node (lf 95118293049477) (lf 1026926278626541632) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 136353669906484) (lf 12282388627) (lf 12282388627)) (node (lf 1576312102153994270) (lf 1144039664711090276) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3514795) (lf 747672312316477448) (lf 3514795) (lf 3514795))) (node (node (lf 47832447049751) (lf 105557411659816) (lf 47832447049751) (lf 47832447049751)) (node (lf 12684992669) (lf 1026940574022533174) (lf 12684992669) (lf 12684992669)) (node (lf 1630363545429098538) (lf 1130494776001740822) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 136349911965816) (lf 828755799856988180) (lf 136349911965816) (lf 136349911965816))) (node (node (lf 999903581552459926) (lf 126458870415400) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 117111478853827) (lf 900825484362317888) (lf 117111478853827) (lf 117111478853827)) (node (lf 2007229) (lf 1130514568285077542) (lf 2007229) (lf 2007229)) (node (lf 1116994970222805003) (lf 882795691481792544) (lf 1116994970222805003) (lf 1116994970222805003)))) (node (node (node (lf 1409359877) (lf 116559776546860) (lf 882806693443436586) (lf 1409359877)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 1728595) (lf 15034171604) (lf 1728595) (lf 1728595)) (node (lf 3457325) (lf 6124985639985762959368) (lf 3457325) (lf 3457325))) (node (node (lf 1433745) (lf 15034122396) (lf 1433745) (lf 1433745)) (node (lf 101717107957927) (lf 15033253940) (lf 101717107957927) (lf 101717107957927)) (node (lf 15101321433) (lf 1103464381204840456) (lf 15101321433) (lf 15101321433)) (node (lf 3162479) (lf 999900281473581064) (lf 3162479) (lf 3162479))) (node (node (lf 14564139157) (lf 1026920777309929512) (lf 14564139157) (lf 14564139157)) (node (lf 106115691405471) (lf 954868686601584698) (lf 106115691405471) (lf 106115691405471)) (node (lf 1666396739890462770) (lf 138001058578458) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 126450682626055) (lf 8191048005539336503318) (lf 126450682626055) (lf 126450682626055))) (node (node (lf 12013854883) (lf 864785690750517292) (lf 12013854883) (lf 12013854883)) (node (lf 98531217785703672605851654) (lf 1026926274868330560) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 3227907) (lf 16443179056) (lf 3227907) (lf 3227907)) (node (lf 123158725189704) (lf 972881979022753824) (lf 123158725189704) (lf 123158725189704)))) (node (node (node (lf 11074183301) (lf 126454307012660) (lf 999906875724562480) (lf 11074183301)) (node (lf 3288719403) (lf 864793387331960884) (lf 3288719403) (lf 3288719403)) (node (lf 1098997070629994644) (lf 15034171478) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3522871) (lf 675614718278418440) (lf 3522871) (lf 3522871))) (node (node (lf 2214731785) (lf 14631010410) (lf 2214731785) (lf 2214731785)) (node (lf 9076626847213796245654) (lf 1008908583326662710) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 195719848542276) (lf 1130512367248523272) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539321) (lf 972852293685411848) (lf 3539321) (lf 3539321))) (node (node (lf 120409073868947) (lf 119859652853800) (lf 120409073868947) (lf 120409073868947)) (node (lf 9371810785588751548574) (lf 9371846811632964010042) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2040053) (lf 138001460477984) (lf 2040053) (lf 2040053)) (node (lf 1035922479140667403) (lf 747680004737122326) (lf 1035922479140667403) (lf 1035922479140667403))) (node (node (lf 125905692565637) (lf 954865387127128108) (lf 125905692565637) (lf 125905692565637)) (node (lf 1477229061188648968) (lf 1026926275271098432) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 3195149) (lf 138003608961118) (lf 3195149) (lf 3195149)) (node (lf 136353669906443) (lf 7305676355290286866468) (lf 136353669906443) (lf 136353669906443)))) (node (node (node (lf 9740205138888510980100) (lf 864793393506025530) (lf 118759604731992) (lf 9740205138888510980100)) (node (lf 35737416605737) (lf 1116998268757737524) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101272277) (lf 15034171498) (lf 15101272277) (lf 15101272277)) (node (lf 3211591) (lf 6272631650169745866760) (lf 3211591) (lf 3211591))) (node (node (lf 10403111059) (lf 139648446742634) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 1008916279908171830) (lf 105016045559979) (lf 105016045559979)) (node (lf 15504007335) (lf 1130485979774369812) (lf 15504007335) (lf 15504007335)) (node (lf 102265050841099) (lf 101164465389580) (lf 102265050841099) (lf 102265050841099))) (node (node (lf 2214846491) (lf 126458065109032) (lf 2214846491) (lf 2214846491)) (node (lf 4765294659) (lf 1117012566838542394) (lf 4765294659) (lf 4765294659)) (node (lf 17114783975) (lf 1130507971080994852) (lf 17114783975) (lf 17114783975)) (node (lf 126450682724363) (lf 8191246163922941165590) (lf 126450682724363) (lf 126450682724363))) (node (node (lf 88859811084653856798556166) (lf 954873083708637228) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7181295691) (lf 1144030867007455304) (lf 7181295691) (lf 7181295691)) (node (lf 3227927) (lf 1103500669249847366) (lf 3227927) (lf 3227927)) (node (lf 126458870685798) (lf 7305766427282834440228) (lf 126458870685798) (lf 126458870685798))))) (node (node (node (node (lf 1204359) (lf 102265050841128) (lf 999900283486847014) (lf 1204359)) (node (lf 90068884478223274941366282) (lf 123159933452332) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695943) (lf 1035937872572366920) (lf 1695943) (lf 1695943)) (node (lf 3408169) (lf 6272523563778688778248) (lf 3408169) (lf 3408169))) (node (node (lf 774704907479523466) (lf 1144019868938387520) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 169328347856916) (lf 125351037157428) (lf 169328347856916) (lf 169328347856916)) (node (lf 140202833862875) (lf 1144050659827368056) (lf 140202833862875) (lf 140202833862875)) (node (lf 3457381) (lf 101164196954120) (lf 3457381) (lf 3457381))) (node (node (lf 84023517546408279781031942) (lf 15032811560) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 69823350956091) (lf 1026943872557416502) (lf 69823350956091) (lf 69823350956091)) (node (lf 61030076833871) (lf 1130507970141470742) (lf 61030076833871) (lf 61030076833871)) (node (lf 94567060045864) (lf 882806691967041556) (lf 94567060045864) (lf 94567060045864))) (node (node (lf 1297071879269629968) (lf 1035953265466703912) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 1026937276696404162) (lf 9150485886046581620800) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 1720444884563640414) (lf 1130525563401519142) (lf 1720444884563640414) (lf 1720444884563640414)) (node (lf 123158187737099) (lf 101166210138144) (lf 123158187737099) (lf 123158187737099)))) (node (node (node (lf 2483134469) (lf 94568469839916) (lf 7969876238833885413418) (lf 2483134469)) (node (lf 1351106279510458404) (lf 9371981911925203976236) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 14698586323) (lf 139652608196734) (lf 14698586323) (lf 14698586323)) (node (lf 3244337) (lf 7305577260705321746440) (lf 3244337) (lf 3244337))) (node (node (lf 1695883) (lf 136353670201464) (lf 1695883) (lf 1695883)) (node (lf 135802505339063) (lf 1117018059967332404) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181475939) (lf 137997836353544) (lf 7181475939) (lf 7181475939)) (node (lf 3342703) (lf 7453340364479616499720) (lf 3342703) (lf 3342703))) (node (node (lf 118759605059732) (lf 864793387331960872) (lf 118759605059732) (lf 118759605059732)) (node (lf 140200686117047) (lf 8412580091001303466042) (lf 140200686117047) (lf 140200686117047)) (node (lf 2007219) (lf 1130514567479771162) (lf 2007219) (lf 2007219)) (node (lf 136347495235595) (lf 855766396733489174) (lf 136347495235595) (lf 136347495235595))) (node (node (lf 8338730055520019054755) (lf 123156845461548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1035937878814244998) (lf 123159933616192) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 3318163) (lf 134703462531120) (lf 3318163) (lf 3318163)) (node (lf 109960223342664) (lf 972886377069330464) (lf 109960223342664) (lf 109960223342664)))) (node (node (node (lf 1105927) (lf 837769596718497846) (lf 118754638495792) (lf 1105927)) (node (lf 3154468903) (lf 119859250151476) (lf 3154468903) (lf 3154468903)) (node (lf 52232641470487) (lf 139652607492182) (lf 52232641470487) (lf 52232641470487)) (node (lf 3473723) (lf 7453178234893030866952) (lf 3473723) (lf 3473723))) (node (node (lf 1187981) (lf 126458870857830) (lf 1187981) (lf 1187981)) (node (lf 136902151184567) (lf 9371783759039157452854) (lf 136902151184567) (lf 136902151184567)) (node (lf 195719848296484) (lf 1103503963624030216) (lf 195719848296484) (lf 195719848296484)) (node (lf 3359103) (lf 7969669056758351577100) (lf 3359103) (lf 3359103))) (node (node (lf 8043618171440365453450) (lf 1144019866924613672) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1581121) (lf 1026937275756085306) (lf 1581121) (lf 1581121)) (node (lf 8523817079) (lf 138001997414432) (lf 8523817079) (lf 8523817079)) (node (lf 1116987274916986924) (lf 101165136478230) (lf 1116987274916986924) (lf 1116987274916986924))) (node (node (lf 125355399856260) (lf 8486340038001930223660) (lf 125355399856260) (lf 125355399856260)) (node (lf 1646791) (lf 9150620994035402981440) (lf 1646791) (lf 1646791)) (node (lf 3162383) (lf 1130514569895690302) (lf 3162383) (lf 3162383)) (node (lf 126450683002891) (lf 101166076002340) (lf 126450683002891) (lf 126450683002891)))) (node (node (node (lf 1138699) (lf 119859250954298) (lf 7969885257028256448574) (lf 1138699)) (node (lf 91880723694654925561987088) (lf 119860189790260) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15101272265) (lf 125358956167268) (lf 15101272265) (lf 15101272265)) (node (lf 3342663) (lf 7231862342004387381256) (lf 3342663) (lf 3342663))) (node (node (lf 14161240211) (lf 837764092583575592) (lf 14161240211) (lf 14161240211)) (node (lf 105015911276699) (lf 119860995997750) (lf 105015911276699) (lf 105015911276699)) (node (lf 1892581) (lf 1130493676355878932) (lf 1892581) (lf 1892581)) (node (lf 14228357255) (lf 891813890684928012) (lf 14228357255) (lf 14228357255))) (node (node (lf 2080595991) (lf 15033090088) (lf 2080595991) (lf 2080595991)) (node (lf 13356277955) (lf 123157785428026) (lf 13356277955) (lf 13356277955)) (node (lf 2039929) (lf 1130525563267301412) (lf 2039929) (lf 2039929)) (node (lf 900819990092513334) (lf 6272631660065350516762) (lf 900819990092513334) (lf 900819990092513334))) (node (node (lf 819750800901554310) (lf 8486403088396713525292) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113263322349706) (lf 1117002666804428872) (lf 113263322349706) (lf 113263322349706)) (node (lf 3195163) (lf 138001997742150) (lf 3195163) (lf 3195163)) (node (lf 136354475212811) (lf 7969876235535350530084) (lf 136354475212811) (lf 136354475212811)))))))
set_option maxRecDepth 524288 in
private def p30594 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x82c6728069009242da896d155225a35a28acc2a506be43328aad1551b9d16f62de85f90231455632b8d811b46069c8a9808906ae08d42ca8593049609b4119802b2276351404191552282036c6b451558b2609b48a98089046600848a6840f223603340ca8e10a283096403285930b1e02bc89385e306be16e41aa8617054a07d232bd15306ae091c6da8dcf010a095c32b8175032a06447088d2b1ad2446c03180db015e036c8a0409b8112026a3a7c74f0c2537660bf81188caf35a46e7912d01b645641378da300ca45741528dd9057a34ac32b9154a2bb45641378da300ca032c8a983571b9e036c89682471b6a095c04285930b22163c1aa835f033218142d885df015e446c28150cd84fe43340fa515b8db2184a8acc5950b26163c1ae835922af0b741b95155823244fe89f85f2a2a7453c1ab51518db617fa8a7c5950b26093c129808d04da45228a6c3570b2a164c05880b701be093c8a5c253229306bc1195147884a12d233ac6d90ce9451636d85e086af0d5c6ec511d8b2a164c2c7911ca273066405791230c0944d62c9859119eb022c0ae43579b9e44c46da8357046e360411c8cf5226a35a489e8ce500c2036c8968257010a44e40ca8e112236450e05791418bbe44fe2d88605033544e612b85930b1e0d741ac82bb06be44e46d1513d80a602242ca80dd03b20264015813302da44ee0c69112a26b0d5c8988db50b2a164c2c780b7017a031c12a826f1b46373c11b82391b0233d40298099226a0d541af8d69227233940ec81330056444c0b65139841a036c89681990c1616f43208284a26b02dc05e91311b6a0d5c6e782371b0208e467a8053013209bc6d181ab04aa031c15282bd1a56014c0ec802b222635140bf80eb226a44e40998ce4a2730194106811903ea44de2fc86bb0c3144d62ca816ca243046403a911f8be61d3e36c85c88bdb1b6c2f643579bb2373c3a7911f06ae164c2c781db1b0208246d1912105760d72890d11f06ae09bc6d18dcf0412076c6c0474f8b221d3c05a818d224144ce37086c2a263164c0f1c08d03c5195e07180eb0cad1abe36e86aea25f186c05785bf0bcd44a62c985912251078e136822e83b7076c00d81e2a25b05d42c9859102ee05e46a28d2b2257022c89445c7835607d2281c4b51c210d5e28185c706ad44a607b8160a24f09fc892c0af0c76448e36c85dea24316542c8883902de05b4028809ca237164420b84131bfe434470445c78b26163c06080c306b90d5e1ab8503143a163c18d911b04de368c6e785c71222428c48945c7841a33942e3850b00f9446e28185930b1e0d740ca818d2236339488f8dcf041a083c6d185c31b01447e2c88906a23737642ca8139026612e40b6883a943b164c2c7875b816a02dc1ae45c3835a07fa1abc50306ad17060348a1c8a071704281858b1bb1170628585c30b1e2914520850306361d6c672891109fe28f4262856722361aa42e086e50b41446e88d84f08eb71d6c2e38a1d8b2a164c2c7911e8b87140c235858f063644642e185631439447e03e8139016a447605b876186e60d622e3c5490a76013402784e68b870c6c281846b2232163c2858a0314861d842c086cb0da6171c2e186a50d0613fc4898a3f098a13c488d8ce50a9214ec1eb80e1072601f402684e6a23708346e751198abe16846f9d0a10b01140e28185091be6290288ac06f06fe0efa706c01d005e07626f9c5030a1638342c78a01148a13fc51e8567098a445437285c10d5213bc1e583c719ca37cc88bc04f216144562c78a450636168232bd1131a89140e32b8502a227164c2c8911181160582281c31b0a05443e21384b48a0734ac706858f2146290c8878a030a0628fc26285610b061b2c2e386a509de117450e510f8b1e38342368a1ca147157c8514657857a37621abc5930b1e0d541718dd886ab0d5c06383548b8b171432b510d85e219642e386cb0b0543968728658837306dc0dc8554a21715cc884c47d220f155c171858ca20b040409e51038abe168a86fd0df0cb1440636690ff8dba191a87ec5c10d9e160287dc6cf0b8219bc1b144678ada0ec423350f98aea155c16f858ca1ef42f401850f58b8e19aa879c05303b943c62b585a2a1df171c3358364a1db19ac327c6e10c9d43ae086816ca1d319241b285c10cdd439e36f90e58dc21912871c28903de0ab2363c6c70a6d43862c785730b51437e37086ca8d171b8434543078b260c141838299045913462688554a1bb1b4432444d1805600b426850db862a166286cc26d0455435e135822ca1ab15ac19182aca1a7006401683a0836306c40d790caa1a3023c21183870809433e14090cd8c261b6431d43098b260c3c18450cb8b260c22864c0b5017212b2863c58f218b0c4c2cc50c380de0eea860c6bb0bf142fe05f80c5006142f60d881b30aa942ee0378423077542e603490b787e601f285ac5570ae61632857c069215d42ce047838107f912be20f806f07b20dfc1de44ab895e032425550b180d20384857c3e900f942b6034841f07c20ef21fec41d07f942ae20f83e1077542a60da822aa14f160c26c90a58d9a1a6e36e869aa147160c2d090a18d96427e37086de8b0b15942c2509d8882110c018509b85220c741774207836a09ac1035099976a11b45cc5097961a11b457b509583de0842849c3b1079d) (ReplayFast.packedGroup 6 0x2bc29381fa9a93033c8df80db22ca35228dcc9d306ae09640f280650b2215242a09153121e1c8427e852321a244948dc80db23cd1c764e9835704b207942c885490a82163c2c982a506aa0d7c8ec9153121e1c8438e84fd2372036c86891e78a2635828ecc5930b1e0a941aa835f143a44c4104820d03ce47648f38cc522ca35b28f5c21f23d302bc8a28626a3cf021412c806522f60a0c291863b043e189636c8624a3b303548df80db19ce44f46a449d38b1e164c48989e5041247644e9835505220b8c52289c723cb15948de51d98b1e164c4f282e1148a271c145829d0c9a19cc35186d70b0614bc2b08a3f09b213fc51c4ceba3b233ac67751b5832a12d22dcc415083246d22dac06506ae097404280af0bc616e430b85e10b6a189c0d585930b1e087c28991b509da07ec152917b06be0d528e9c5911b5e43446d645b180ca097405785e30b72185c2ef85b10c76474a8a0c08d04da164c1178233046a06948a051d38b26163c8e985c6a3c706ac27681faa3c301942e381f909da36b28efc6c90c2d477608c8d18a3b708241068cc0a3b308f411c8d6ca38f164c2c78191057a0d541ae835f04da471c09691bea38f34748bc91c71a9e04b40948cc51a0606648c691d78c12475636485cca38f04b409491c70b6217243028199197e463467d51c780ca09742c785df0c2602bc20a8419236a08348cc851f0a4e26ba8dac59119b2434466b518d80ca08348da407f86ae097432b85930b1e47448e3807f231a064468e82bd1a620d546a6835f02ee04b466180612271463632b914d80fe471c68b914d02f2353203fc59300fe020c0428d311b0606348c651c781b635328a6c6571a2e018c1ab91d104ba02bc2ef85e30b6216e430285f71a9a471c03185930b1e0464152914d06a9474e152835506be0a128e8c591082a10648e7cd9721a2365208fc063015e460408f51c781c603ac8e351cd8b22163c23184b51b3d472e14e90e505e147263708658a38f44ec69851c581920d728e1c5912383023c20051bf81b6036465f51bd853a46ee8808582a37344c406780d901aa33146778049013b022404e51b782f205fc69651638c4e458c1404ceb846e33aa8dac03700e946ce323829ca363365c2768df4a35f1b6c2eb5125a24a0a028d6c5911a6234fc27690d11a7944ce29b91330d31465e04391ad00ca06448d28db10b26163c0c19197015e449c2f1835f0b720d5430b82a503f146b606d8d4ea32f06448d28db10306021c0328d1d046a46ac05780cf01b203546628cef232e46828d5c08700ca17842f185b50b7217fc30b81f7001e052230ac61523531b6c313517fa2fe185a8d3c065233146962139190a347365c66c919901b2433a8d0c089009202628cbc595024e05b20b8c5950092012c0b8467d883a465a2dfc415083237d2004c6130c3616c42df85c90cfa00228cfc5e3015d00260048078a33b1b2433c519b834a08ca8ccc1ab03ed465e04491958b2210028c9c37d08c60ee28c8c5910b1e12d28c7c5930106021469a8da7231b444c136918b805608ca8c4c26d046544a60bb81791a6a44a468d51878b22105420c91859b8643446e051838a260df41fd4d1d811644a23b0d0d11bf5195e32b914f22620d5c3b08d1d1b51458607180eb227634ca68ec3570cae1d8413785950b26163c042916106e60d541ac82a5059605d40ca818d1a3945de0758dd6a2d701d40028118a2cb013485c471d8b1e243c489871d0a46449a8b1c6db0c7945861ab86570ec236e2678c08f083a03323b0d14f226209bc03685950b2616442c782bb06ba07fc05d80c902ea06540c6802f035a05bc202876122c233c46b88da7047620e28b0d17922c245948b18237047233aa8b2c25d1ac245dc70251618b2a05bc2c88cef1ada08f441c4761832202ec89891651a31195e137806d22c206b48b5826f06ae16542c9858f0ec205d40ca8191031a0dcc1aa82a50cad45f68c080ae9baf45f40574d558d9217da32bc0890cae45e46dc8d1d84ba34746aa8d3700c603ac06d81191bae46062fb917f8d92178a8bec5bd0bc91d8613785950b26163c3b0517b815e179c14186438b7e190a004c009076d45e604180851a65458613785950b26163c8b0835906ba0aec1b9516f8a3a270a8b4cd3302fe34628b3c6d90be545868b0826f0112195c0368357016a05d40ca819122d20214131917922de07fc10082bb22ce0124283807ca2f335c468a8d491afe45de06d841b22ed45be1ab826f0112195c8b0916904c602140c8819502ea02d42ca824b22de354c68d8dcb083645d46648049013945de0319142a2eb018c01c80d722e701d4891c0af224617228b7c35704de022432b916122d206440ca817501921654125806d046e45ac8b780890b22036c8b184011ac145c6231811ea2df098c042916f0c7616c42ef8dd79a3a375c031841b015d45be1318280a2db09bc036916b857607fa8b4c26f00da07fc15d8da8a2c716448b151679b72083c6665165805e16440648191080a346c68a8d25046e458e2898a24a2c3165413780890cae092c00d915f8112037c04e515d8b26163c10c894f0a3a252a8a9c58f121e244c28e890c8caf164c8ae43578b2a164c1ab91530112195c896826f049645760da8232a2ab0f641d1514d86be0662896c6571b02454c8a68da3225a)) (q (ReplayFast.packedGroup 6 0x1dc8ea85d8844303ac08c421d810a08720aec88714862b245618b9103be34742a6854102ba0304063818d05b613fc100415d910e290c56191f100e219241748d410d9e08d468e808b00c216542c8854d0a82164c0ae911301e205cc123809504420b6c18d853b2146095403f820d231e369c0d5912884430ba452191f11586221c32c86490b2a022c2c8859302ba444c0788173048e038c0388d4105ba1b3c8ed86cd0dba191c5f286d30d82188411a8d1d054a01840f282bb0422036413a86df1a22353c6ab8085030a0c7c08c862904411b7e8ed86cb0dc21b7c1b091f71b56428c88181790232021420d917c97cb164c5a191d914e9290e4438d1d05d2022c56180710b2a15342a08d4114860b6c565824a948716540c6853b04da092a174c6490cb2221c56191f100e22f943678d4105ba0ba415d8d6b041a35c2174d1c71ada164c6bb8a431ae209dc8ed8b4314ea1b3417491b38dba46ca8fed11301e205ca5f2c88715862b240ec8b919a3a15342a0802b035a44ec16d4b8f84ee0d9a564c08b0b2a16442c9801900ae014c8fe46598cb21b3a38ec31f06c51b3e4438ac300e21b3c6a082e115911b3e3248ac3110e01c46a082e105ba47c42c98be3171e0c7c38e4659a3e22b0c44380711a8219248ed86cf0da219bc10782dd0b22164c32c8363063e2dd2565c593241d19662c88bc48c932b0c44380711a820b8416e8d1d23e2163c2c98b9117ca2b2c657828b241a192414f829d0202083c09e836708d619c42c386730dad192690691f11586221c0388d410b1e164c5c882dd17ca2b2c1708caf0e3a0a2c68e85950c9a191432486730dc21b4436b86590cde0bd41b3821704ee161c521846b049e46dc09e520da3e22b0c44380711a82163c2c98b9105ba2f94565871d1a3a15342a0921705b607941458361241a47c4561888700e235042c7859317220b745f28acb05c232bc38e8d1d051616540e081c514864864370865905ea486e10b824aa4331914365829f0b0e0404235813c8e3b0a2c38e82f1041e43d290bc31b05761c74107820b1b0d350668e854d0a8204ec4e982d48cb71b7432d4d3780c2035c0bc8199023233e66aa8608910f221c67c8d37242e32ea69bd1f11586221c67c8d2d1a6a083469b8d3105ba04dc09482bb1a1e34e46a083611771485e0998d36885316442c784ab085212d290ac06f083e484e1bf83ba8c5b18b42eec6950bb935060368d4108b611746a18d3d084e479e27d83df0781221e9098595020205b469b8ac305ba163c2c98859113623dc443828b063e479a909c595020205b46968ac31a6e0b748f8859310b2226c44383610e3a34e410482bb1a6148468fd866ea41f06d41358232a41b0a7432586c10c420842905c64b24131b043105207803201248fec17302bd2b0e56191e90b22163c8fe832b191948161459201053d480e8dd829ea403193433986d723b52b0e56191e98b22164c5ba4ac3958647f28edc55f0b05463e6a9820d22ca32fa894d18f2252369c8c38cc9043e035c8f4510d88b6124c25c8c6480ff01fc6c34ac3958615ac14891f1221a476c17886590cba1b8436886450ca60a7415681c903de480490185010b223212901c59118fd476e2c88aaca21b15ac2c186cd0dba196c8b84ac38522163c5618caf0aca4432561c2911586163c5f291f10b260bc432c86e10c8a0b8c6e88d37031a0d741378acb1b1636e4104829c958747c42c791fd05220bc432c86e10c8a1b2c8ff920115862b2c14e81c90a123292561c29105e2197436886530cb21b8432291f123b6435410481ef053a141456152018b22322a8ffc5650b0547f62c88b188c53355431450efa1de19628fdc6d10d9d47e62f380aea3ef34e468e8d1ea3eb0b741b651f3884212d28f8c591131d47be145829ea3db08cc6d54aef8b262bba521c58f0b262784521831f13e52bbe5a1858f15de0c741958be495df163c599831f15dd479e87a82f0a3b745c487ac36321ea19628ecc28b0539473e6ef84151bc9471e0458593238d472e0c6835ca38f08c4117802b018e444a68ec18b1a3946de04585910b2646da8dcc08b0b22164c01a803719e6341c8dbc0f102c6057a8b8c29106560bc288ec6e10dbe440a1fec59107fa241a6bacd330a2634fa1fec65707fa362c104820d1aea33348b280b52239458612b82591b05454e0318db11b5a45840c39170a27b105c20991ce857b163c2c98191057a0d7267fc20f1ad5274e078913a87fb0ff403f453b8b1e164c29d45b98b1e164c17182e106a914ee1ae82dd06b10ff629d85b913a605d4889802d0116164468e8cff06ae44c42de851307fa35266b081791a4933fe2c88a2493a704b44e9471d8516472a2dcc591144a14ec0ba835704b2079403291310b2215242a085bd0a261c744e99113005600640ec91db0b71274e8db8d0f02ee344238ec357226214ec2de851302ea16442c78593057a34741ae80cb0e3a060c0bb84b51acd1c760f285910a92150465d8d3f041a434427e91528b7b05d46a7817702f234cc68e8d188b73454c27485b589fa43448d1453ba372083410483572262352429d8cc50b7216d229dd1b90412352438e89d306ae471c12c8065226204cc29d8d6d1a2a33fc04281ab01ca16f48ec453b827214ec2a5813308a6165489e8173106d476603285e50c32) (ReplayFast.packedGroup 6 0x1ec6a643298b22163c2c9920d063a0c8c5bc41158b22163c2c98ae717920cac59d407b8652175c03d8115229a361a320c37f089e0e8203dc19501ae07ec0ba80c9017601842c88d71230e463c304860b0d921aec2db85cd0bee185c2f2864100f601d410681eb03ce34d46e5808301d602bc009841306ea2b0a03dc0d702ea03240308003000a046c03d820d03d6372c05784132386370a03dc0d70192031c060806100f60f148db8b911b96097c8cc846309d20f046e051b781ae46da8c7c0d7231d46de12c8284a30f035c0ba86211b2135c60fd817519de35c26c8c061041600e403a43299b2205d41948cef0bae07ec6b8cd711a69364619481fb0bae34c46b8c0eb1a6d0ca66b88d8d03f634c42eb80d702ea031c05d85930332051c305832905d61aec6c18641046608bc0d782351b0e35ac107827e828f03ac0418d91028d35c62ca836f230d175e1af85d7230e35c28cac0c70176164c0d281ab23d9461e0fd85930b1e0a941aa82a91a7203ac08a819701ae05d406480c100c216440cd86090d9217342fb918702360f1425584b71bc211741e68ddd2426376a8c3c5930b1e0a941aa811501ae018403d820d1a8136462ff86db0c0e066a6b8c35f0b26163c2eb82a506aa07ec2ca8d8d063a0c8c6b8816d021a2d9a6b8c58f0b26222a677c0d7041a09640074649a30e373a2ebc64919de020c03081750bae33be06b81fb02ea33bc0078d0184b234d2677c1fb041a34d23bec6bb0c16066a32cc0c901764652324c1fb02ea018469880830baf03ac11085f70d9218040a441fb82ea032406380bb0b2215342a085931a3a06340c781fb0efa35c42eb82db1b1a367c6a68d911b06471c1198235005e10146cb8087241a452432c81991a6e182c32486bb1a02176c8db809319d9175e314921d19ce48642eb4ce7810a02040438cef0cfa36ba2ebc629031a05d403085d71b56353c06b91b919ce02ba8dcc629242d339e3148d4f01ae06346d585df0db218148c783611b4d175e2fd8d710efa06340ba80610bae00148dc811904c245f22fdc0710bf5175e03885fb031a466c0ba8061015e177c67386d90bae181411c819b1aa5339e6b8877d02ea01842ef85e30db21b2430285f7023203940cd8ce7236e33ea2ebc0d1031a05d403080930bae1b6c2f080af233709848cd521d8c52063c0c6817500c2378c6b38db101ae0214130921d015e177c36c8605231e0d846e5521d831e164489e8e0521a237ec20c8e10a27b10547084d719ae2063c15281fb1b3e18a46d8814502ba032406380c1017616440ff802f080a38442898e049ae307ec0c681750192031c05d80610b22164c6b886591b1a353489e8d911b06471c1198235005e06bc2028d6b1b2e021c6c3836104b6083c8934d9183f644f40c68d8d0cb205140ae817500c2021413080af0bc61b2433c8d9122d7365c2898da2a29300d401b8ced236e34026c8c1fb227a1df406480bb00c2164486884051b2a0dd41c08463076a0f246c8513d8b2244f26b8d2190c521df40c691490cf219ec36486bb0bc617e48b58dab1ae2466e1318de4a2d7452433c86c90bc618a40ba80612336353c06b916b010e02bc90bc2691b69466e8a486790d92178c0ba806100e2021413085fb015d464e1b08284a29345248b5c629054a1df40c681750192031c06080bb00c216442c7859303fe081401784051ac2377c6d780d7010a098405785df0db2181427d81991bea0c8c18e846316d9452631482a50efa05140ae80c7018201848a48513040a13a427d91931b59170e06380c10b854526152877d018e0304030820509d2464c27d8dfea2430f241db477d9a3a07ec68b86291a3205140ae80c9017616446958513080234922f9c0c70176164c2e381f5233634620fdcd1d031a07ec68f82651a22035c2f9854d0a82079416d80610b2a0dbc68d820d06c21df48a441fb80e207ec2fdc0d7237e354a0fdc5f31a3a06342a6854103ca0b6c0a2815d031e05d406380610bf608341058dbb1aa62e440fd86bb0c1648348c745fb8be605d490b8265001d174606380bb0b26171c0fa919b1a9d003e03085d10d2a186c0fa800f000e44822e8c0610ba217ec8b552198836446a8bfd17f03f1485e0c6817500c246e46ab80d700ea483e2e686c90c12066a906c5910b1e164c58e831f15a947c66b090d11abd463e0ba81988be706348c782a90be608346dd518f831a347403085950b1e164c6888d1f01ae09941b78d41041a0d848a4878906561eaa8a4cd1d1a22063468f8361031e34a48948175228b02bc2ef86d90c760a12894c5910826105c69290d11a4517ce0c68061055246e46ab80d700ea172436c85df0be635c412c8dba9ae306346ab80d7031e378c0ba80610b2235c468380e50236118c6ee90d11bbe021c20980ae9ae306346ab80d7031e378c0ba80c9017601848db8cf3010202bc20991951bbd35066dd82a91a3507ee12f81ab010a179430c80af03f6147c88d8e1097cb004c05791450b652e462c98d711b4e2b260469148958710146e146038302020c301467f835e093a333c6690cfd180e19781470cce1a543014a4380a6091c36fc1af03b11b3e2f080ae8cb3035c6a6464981ce03946988d1d1a2d191e6d382eb1b7518a60468aca86cf48441b34621a3ae06622ecc1ad22d90ba603080d10126))) (q (q (ReplayFast.packedGroup 6 0x458412f8d86a37346946cd4dfb884237ec8dc91e90be617428f4c41f1bb946e620f8dfe9bf7107c6d645d18b22164c6fd8db11c22434417585d11c0935fe0418e111b6235fc8c18e04a36f118c08d461b8c3636c28bfd17f015d366e2c8840f238216fa24dc59d0936322422c83b11b360fbc6064d759aea0532003c061015e177c36c85c900f2001c309449b8b3a126a8cac02d0805463e05791810235461e2c89153811e10128a6c25d04ce361a8a2c07b232135ae03d85910b1e443c6ca43b7811a177c36c85c900c2164c11981af076e35aa897c07b225316442c791f28963108425b84b0801f0aa4007512184b609946c34d7f8b22100604784008c37020c03d80610b1e164c0468acb04da367c119835d04ce06940d782a51afe082c0fa861b0d2a179c05781771acd100620e8400a23701fc6c54de586ae379215ec5f700f6163c2c9835d054a454c68c82bd1b5137be276852c9b0302bc2f386950d7a14b22d8c20d0b6135de10686129aa7164c0468233004216542c9808d045e08cc06681af1aa535d600280769adb08dc1fe4d5381be094a6a6ce1108c634aa68fc5910b1e36ac68c8db11b6a118c2ce8c5e80f717ec03d4d158bd202ba561cd2b082a3492332c1471b55170e8e984151b6912662ce849887f7018408d41fb82ba065e6ba8d4482eb144c1fd414784c2485a03dc07b032e051c32b8dba828f07ec0cb8d3500f618a46d382eb02ea373c6a985c31b96064c0a38d1a8b8718a42f98da6876f00e41078074832f065c6b4806103f601ec0cb86570c5235c46ab917902ea170c6a78513230e02bc2f186c90cf20edc3328d2c876f461c06480bb00c2164428e8d6121a210146af837507020edc1e48d5a8ccb163c17585930b222de22e1c8871a9e0bac8f4419783f601ec314917902ea031c06080610b2a065c32b8d710b8608d4125824f035a19f410081ff09f60a942df80af22f6178c1b086c91a722b0c33245bf8b7e37fc2088e088ccb378c0c98d1e8b8701ec31485c300c200e410780750b9a1b2431f8281232608dc6d545c380f618a40fd81750b86064c3328d151aee34bc6b682eb028d199603d80c7018237ba2e1c0c7018237bc6bf43318bbe02ba0cbd219092607ec03d862922f205d406380c100c2195c0cb8d71015e179435d86651a9a083c2e1836122f608d46f78d811a5e35b42ce82eb066137be0d6820109fe076a2e1c5c31aed353605785df0db218ec3148d4d232606b40ff82c11ba1170e6e882c10b8535c68cd825b1b55353605791250bbe1b6431d91931b5608dc6bb47aba2f234cc0d58612865f164420984171bbe43446ee407b80f6064419783c38786099c1348d8c8787368c1328de4865f17ec03d8191065e07ec0ba80c7017601842c983c31b4635146f28e112236020c05785df0db217243d58db5046606bc6c88d808f5707ec6a2808302ea018488d8663815e178436d85ff0cb30bac0a543c38bf601ec0c8832f03f616441e18d9f1bc6350c32c8db105d6198c20a84190ec31d8470246638cb236c40d581fb1a86020c0ba80c9017601842c880af0bc2178c36d86c90c4e19e411185131c0a43442028dfb06ea0e0427691211bdd19660fd8d43010605d406480c7018202ec03085910b2608cc01781a5035e10146bf8e05041600e420a8613015e13a427685df1bf61b6433143c38bf601ec0c885950b22163c1b786590f560f0c6a68d8d1b0e2bbe2ce8aee8787031c6b883c3041a082c5c84d718b2a06441b780c7017616442c78593034a069c8ca8233172216745e4cd4f15df0d845e443c3883605d40308083015e178c36486170b2a06441b7861303ea13b41528aef09d2032406380c10176164c6ee8dab046600bc1e14aef8b3a0ca42c8858f17911eae2ca807b03220dbc20d81fb02ea163c6988d391a5a34d42ce820d06c21eac8a2465980f6064420d81fb02ea021432c8d311a7234b469a820d06c24512331c5c92299196620d85fb02ea018404180af0bc21b6c34385ff00f6064406480bb0b221004041841b02ea17cc2ebcddf0a26175a2f9c5910b1e164c2ce82eb16f117462898b7480f70cbc03d81fb02ea031c05d80610b26343c68b8d290106174489485f31a3208cc01781af1a2a082c69582670cb2184c06c8d1a8cb3032406084e909da0f0c6914613a25e07da2f9c07b1a5601ec68b825f065e34a489481fb1a1e020c0ba80610cb234942898d1101ae02bc2f086db0bfe1a1c2ebc3fb00220522197c07b0326345c197820d1a350cbe03d8193032a347c2a6854105b60ca403d81931a2e17440ca8d1f04ca15342a082db00c20cbc0fb8d1b03f6343c0418d1f02ea16541b78aef1a56147c8a245d1818e02ec2c981a5035608cc68c432f80c201ec0c981951a3e07ec6878d171a22035c19782650c261b6431d82851a810cbe1328175018e02ec2c985f30c26185c36c86c90c76198c19782eb1a3208bc11a827f1a3501ee03d85d70ba235c28c3c591082a10648f845d18ba207ec6964d7180f635c46ab514584ce018406c91449ae301ec8c38d670bae35c40fd8d2d010605d46a980d91ad2354c20d91410b62353a8c3c1951aad45361de83c500f11b1636e86c50a6d177604985dd0c35186618f892a8ba30aa4132817500c208842fc86bb0c3217446b8c20d1aa52b0e2fb82208baf) (ReplayFast.packedGroup 6 0x184892411f9b86350468d91ed010e047a24dc761011634742fd85910b2601ec0b0802b01c60af41d585bf00c2185c24d85d71b8602140d591b11aed0af62c980cb04660af23b0c3ab0a82152427e80791a8a34c427680791a6a08342c7912f1a8616744d546658cca348a343cd971a4a1996106800e8cb301e403d85910b1e12d4056461786fa104404391210b22164c045807b02c2038c68e8061015e177c2f085e30db21b6c36485c90b6617dc30b86470cb2198e68b91cd023519662c88593011601ec0b080f101c6347403081ab002600dc6828cf7041a0aa42e346478b22164c045807b02c203c46d38d03231a360a30dd19b0cc917fe68e84998a9a150416d8595093117ce2c88593011601ec0b080e31a3a01e40ae8061010e10542898d831a320aa408c85f90d76179405780d71a9d175e03c80ad0b22164c045807b02c2038c68e80611b6a38442eb8085243217e435d85e5015e035c6b441fb80f207ea296cd191a6e353a24dc5410a920eac27e8db10a5a126a2f3c2a91bad0af6207807902ba018415e8085015e178c36485f70bae144c6cb85b51a49175e0308d2b0b6a368a15ec40f019602fc03082bd1b06346404382a9015e46048ee45d1830a34ac69285c38a2634622dac2a9023114b66da84ed1b05126e2c78db51b0634642ce82a916610ede33a85c8857b01e403d85910b2634fc6d7918b02c102b60c281891a5234746a140798bf601ec03c840f015a0edc1ab86570c9210648e886470b86083415e43b780f216542c8858f0b260edc324849b05d62dd45bc852306de35a4258c3611675126e03c8591239e43446cd4329896a378a08ac32902290ede03c807b243219240ba8419082a46e42c8876082eb16542c88de51b6a02345658da306de35a4106836112ad01e6258807906ae195c896817522360af603080710b2215242a0858f0b2625144c9898f0a3a086428985b5131905d603c8657225a0d5c2588083028a01ec03085910a9215042c781750c8e360c1068993131e14744c684fd0756474c8cb9169235602ba0bac0790cae44b41ab808300c210840ba80af0306186a0bac07b0b1e01e42c980cb06ba0a941ac835f0962107c2108657225a178c36482bd076e052e030820d219901e6258808300c216445c880790c5235c405785e10db617fc34381750936052c6f28ddd21a2175a0a5cb910295126e0ba8b910106018425880790c5235c405785e10db61a1c2c8849b1bca460c2008dde893705d45c8808300c212c403c86291ae2198a0bac0790c5236a40ba8dfb1b5a09fe03691e682eb05d403c86291b5601ec2ca827f09330ca41b7811484ff18a42c8858f058212d468f417580f218a46d58db51722020c03084b11ae202bc2f286bb0d26178436d8687084212646bf414b8106196203ccb910962020c0308591078602bc2ef85e10bc61b6436d86c90b9217fc3438617029601e413f8ddd1b1a3794868820d1bbe46640ba84e906f212bc6ed427f842e37ec2c8859305d62dd48e1916b1722020c175814d000a0184106807480f3052c5c8808300c20f0c05785df0db21724258827f1bba47a46c68dab00de083424d84af1bb600ec03c449b811a164c2748c8c84ff052c5c8808300c20f0c05785e70d2a1af413f8da31b2a35ac037841f0a5a367a13fc14b1722020c03083c3015e177c36c863b096216442c7820d0ba2126c13f80c3019613a42f989930b22164c28e8b75063e0a122f9c4b1041a020c03080af0bbe1b642e48dff23e201e603c83c5078117460a584b10b2a16442c78db5225e17442ce836f179109fe04680af0bbe1b6431d859322fe184c15281a5065208c411a827e8937023425885930be5052e5c8808300c20f0c05785e30d92185c2f086db0bfe12c424d814b05d636346f2820d09da46620a5c0830295126e1e18b910962020c0308593093636346d58de5041a02342768c8d8c26069411882352249126e2a08549075613f45c8808300c20f0c05785e50d761a4c25885910b1e32346d18d83076e451424d8d9e876f032c1db4c8d8a8215241d584fd1722020c03083c3015e178c36486170bbe1b6431d84b10b260834646808d224a0a1411a832904620a940d281f4991b0eac2c8858f0b2636d48f084ed16e60cac64445f3846617cc1174b91830205dc6ab45f3834a08d489344b180f616442c785930962373c32b8d870be637048c2841f0c8e369c2898b75191a263c176820b1b7216e45568c8b24020a72323c26d1aa517ce32b8d871b9e16542c885490a82164c1d584ed09fa32145b9898d041617cc10b85130432370c511867d049d17ce6d3826d172112c604180611b7606046e78269015e179c34a86bd0962370420f806f1b76373c13491451b9614b62ce852d07be13a41e044b19b76060404180611b9e09a405785e10db61a1c03d85910b1e35d43148da70c8e17cc1e58d7f0962371a6bad12f1ae946162c89184a237083488d51f18106018405785e10db617fc0028148a24f020c03080af0bc61b2430b820d224e07d415283289aeb0eac2a0854909fa16442c78dbb1b0e373c6e5859d09da3222323c08300c2466c05785e10db617fc2ef86d90b92085c3238d74a3db372c2318d1aa29b199c1da45f39b7617cc6e7512d8786453489650cd819602fc2c98233045e069411a90cca2c3)) (q (ReplayFast.packedGroup 6 0x473c6e88dbb1aae036c6c6806504b202bc2f086db0c4e37940038ccf00d203841f9811f00fa36ac00b8356823f09640038ccf0b2a06ac289821f046a08e4679811f23410d5e07080690b2a164c1f9916500fa006c024825304610576034815c8653031c25a415d809a01f20a3c329028e064c24c41478b2a0dbc003815d028d065e175819686530ca4894815d8b2a0dbc0ae80070b22163c6728cbf15de3382194c59506de001c0a3c14719910af604685950b26452c11741978b22164c59d41758bca02ba0aec59506de051e2a68541028e045409682da8297001c2c88593198a332465f82eb0961051e2ca854d0a820b4c1b58114823f04cc0b640ad8842033203dc85f064621da03cc04900f900260cb8886800f001c08f800700f616442c78593015a023c0048161005a1014065842506b20d741af82a5028d0026056808f00120294054800700f201ec2c8858f0b2634c469a815d1a6609b41ac835d04660d7c152802f029610120aec0791a6a34c41068591015a43441fa800702ba15242a0835709fa46b48ae890d0cfa453a056c00700f616442c980ad011605840159189015a3474003817506ad07ee35d85f082eb002403c815d0b7a144c6a441478b22164c045807b02c2038c68e8009028e34dc0c38d66828f34440be8d28815b002405280a9000e01e403d80610b1e164c6988d35041a07ec046913104da08cc11a835906ba06948ac4009800e17ec32b8009011e01ec2c88593028e058401684050196103c89680ac828f00242c890d1000e01e403085490a8234c469e8d35041a09641ab84fd083213b43d5873b228100260038009023f01ec2c7859304de0d7415d83590b2a0dca004c5fb000e01ec2c8858f0b26002412a835906ba0d7c152811f011634740b0802b01c608cc8b0852c823f01e46808d308013001c03d85910b26002404581610056462408f800700f2057403080710b1e164c1ab849b083210548e8851f0a46474c106894f0432468a08fc009000e02b4136811f010a021c6d7411f80f205740038009015a09b424d835700c202bc2ef86d90b92191c28985b11b2d02b62c88593011601ec0b080e30056347400380610b1e0d641ae823306be0a942968085015e177c2f186d90d9218142fb819902323442004c007063601e469a8d3f1a62002420a8de48013083403c8d3f010e001c8a081fa800f01e403d85910b26001c69c808b02c200b400484031bbd002603c800702ba00246c686291b56144c6f2400980f2001c8fb800902f2355a004c0071b7601e469c85910b26022c03d816101e2341c2fd918d0b921b642ef8259010e01842c780af081e104c194400780f201ec2c8858f023e001c314861b015a1644868808f00f201ec2c98147001234f20a3c591011e01ec2c98147001201e403d80610b22163c69a8d0f22f2351406c8419015e178c3648679083a461c1ba83811a760f241da8463096a350a0a3c07900c2347469a91791a8a036420c80af0bbe1b642e4841d230e0e0469d803b079201da003c591023e01e403d858f000e02b68a380ac800f44842c8811f21a20fd403c8007230a34f46ca80d91a3a1992003c11f0b22023c03d8593000e00268ca8160800f44841fa807900c2351469a8d31235a106406c820d083a461c1c08d3b0792001c004800d03ed047e03c815d02ea18a40fd8d1d0ba205d431481fb0b22164c045807b02c203c4071802d005617ec68e8147023e01842c782bd1bea34946858daf006e02141dd80af081e486425a8e04877701b403085df0bc61b6436485c90bee01dc08c83c5054a0eea15ec1750c5207ec2c88593011601ec0b080f101c600b401585fb1a3a051c08f80610b1e021c15e80af081e104c20a8502857b01e40ae862900da01842ef85e30db21b242e485f7057a144c6d68d0323ba00dc1528077078a0eee0ff80cb07750af62ef86d90b9201b40308d0d1bfe00dc03b83c509f60efa0bac11f00f201ec2c8858f0786196468e8175030a02b48878d2282eb047c1e186590bf634740ba8687230905d61e1811f0cb2022c68e85fb0b22164c03d81610056038c15e85d7042e16d4324841502e916d68e38235010e16442c9808b00f6058407185fb1a3a018405785df0bc61b6436485d50b9217dc2da85f32292024c6768075048e33fa2f9c0870c2d16d60308d1b0b6a361a2ebc5f3228a175a32cc07900f635140fd8d351a7e34f46988087082a19648d280ac8cb3036403080af0bbe1b642e4863b041a036404685930cb200ac118823505011966037808d00f201846c880751a5e00cc01d81af00620dfc69d411f80f2057408f862903f634742fd85d1028e44bc32c466386c2066232cc1fb0b22164c045807b02c2038c68e83ab0b7e01e40ae80610cb2021c05785e30d9217dc2e186630a26353408d466380c246dc6d845c38b8634aa32cc0611b5e3494702808508c6463a24dcdc31b4e144c6e7411f80f2047c05684210cb1047e1e187610b22164c045807b02c2038c0158d1d0bf6163c15e84b507861d840458d1d0bf616442c9807b02c200ac07182bd075616fc03087df015e178c36485f70cc60f0c3b08d1d0fbe16442c9808b00f60584071854d0a820b6c2fd83ab0b7e126c08f91c70c2f08d430b47df8a820eac2a484fd010e38246928e052362118c3ef4617841a) (ReplayFast.packedGroup 6 0x762312c1ab22b618940fa8223054a0b9c1a946ad80a6026a355d0bd03c11a5611080370d291aa6024809a8d4b00f4049469f82d21662344c6890c111a761af82e48d2f01dc34ac5cb0bda040a349c0530d23037c04d468f89ca076a08ac5c9022a05222edc0930efa176a316c0930c5a087a344c5ef02050e161c283830aa91a1e327864485b3095c11b81a922c6087a168c2d10a8e0b6203cc08100f1184e03286128d0b05e48ba468380ce478a174c08105d119e684c8bd0878705e41e143fb82f20fea339c17919dd19c602b81d880ff195c03f407580c201d203bc06100ed07d603281f4843f021410f4149810605220a6c0830299024e0408092876b019c1da43b980ce0ee20fbc06503ed07e603281f88237018c08d411d80c6047208cc0630231088e04282228cd31b4436346658da21aa2329c6d10ca5198e368869c8c671b7431945b78d9216da330c6c90d1d17be36485ee86631b6419845af8db216ba32cc6d90d6d193633986708c9319cc33046478ce6193231cc6730c71188e33986228c7f1a5c342463b8d821aca31bc6c10d55189e36086828c431b0434f45378dc214da30dc6e10d59185e37086a48c1f19a435f460b8d2a1af221ec6bb087917fe35d86928bfb1aec34845fb8d76182a2d9c6db0b6516ee36d860e8a6f1b0c29b443d8d1210f2009c5bb002516de2db80128b6716cc00945af8b5e004a24cc0d700c212622fcc0eb00c6376213fc41f04fd17de04690d68be7023486c45f180de42aa050c089014107fe03681fe87ff023c1ff4403811e100a101c06d040508060368200840b01b41024233811a08ca115c08d045508b6046822c845f023411745e9811a42a2118c08d046116b62c785ac8b53163c2d443058b260c122d3c58f0b4d16ae2c785aa88a7156c229448d8b221232247c591091d12462c884908917164424543bd80de0ef2092c06b024902660448098813f022404f44e78ab2139a22bc55b08ad11462ad845088ab156c22a407d80d201f22c6c5570b190c2e2c9830a8607164c181415b8116056a0acc08b02b1057e045815e877f01bc1df43c180de0f022f2c3872175178e0709164840f01b410345e1800e33922efc00719c117760038cdc8baf001c66c45d5800e335a2e8c00719a517360038cc88b8f001c66245c3800e330a2dfc007198116f60038cbe8b6b001c65c45b1800e32d2296c0071961140e0038cba8963001c667449b89920e4224cc62100e910a6120840f8c9610163608636865f083406c825b231a1734364863f2325088606c918c82e30c4c12541478302051c67c819882c3036c3314147830201941548220822b1b642fe407984b203542e382390bb9002600480790a9a150468e82d50b2a0dac08a8dd0815f020406a823d007e024a03cc009028a001c03c86290c36051c8fb8ccf1bbe355c6dd806302f204cc04380db1a0e039409c8de1015e063c6f184b10a0502be004814523ee355c6dd80db1bbe021c0038ccf02e205e403186290c3601b42ca913502e6037403e90b107c20f142078ddb1bba02bc1bc845d229a17a20a3c07900da16541b780091a3a001c0a38cd91b863584692813301b60d8409c8e0102c2063c70284b908b62ed20b0ce011a3a349468580e5000e336403181711ac235242ca913502e6066406e860900fa1b242fb811b08b610a4702414780f218a430d806d0b2a0dbc004832f02e204cc09c840500c606140a380b5031e01f41e284b102c233ec6b18d6701ca116c24d4161897206140b080db06c21262258c413227912660318087227105862c785931b8e372c22d8bb516d20c7c633414780121654314861b065e10140c2806302e201b404585910b2644d40b0817301c6037403e83c5081e051c24c849b823617e435d867b21620f846ad8d5f06f20ed224ccd6308b610a46b3440f87c216fa0a3c0090c52186c1978405030a018c043814700da00240b88595226a05cc06e807d0c52371c24d910d0852372a202c0870c52186c2ca836f001234746888d1b06c2103c5618404881f18a42e187a4865f021c68e8007199246fc65c8cbf00c606141b0832f031e33842099138865f001c68e8cb900c6021c2c8858f0332182c35d85e5015e103c20984b519c101e60048d1d028a001c03c849923ee333c6ef8d8d1aae36ec0bc81710266021c06d82591a0e039409c8de1096244d40c78de3065e140e22d918e8963001c66780690b2a05cc06e90b6893317fc00444059a3a344468d817b028d0f0e07281188777001c666419781e200c20b8c04b011616542c88593240d052e0e490a6823f1434172407980c6019468b4009823e18a403c8008828f036c05785df0db218143314079823e18a403680070b2a01e46678ddf1b7636ac6f2851301c2051c03e804d009205c41258ceb107d051e00383f3199d01e62ca836f023e18a403c8dc31ac236bc1b0819680f3047c2ca836f028e01e40a382eb0296038403690b680f303842ca836f0c52186c0368da71b6a353c1b083bb07c201e42ca859102de224a1ddc6291b4e353c1b080db082a06048bc8dad00ce44e21abc0b5017212d20a5c5910b2605c443f41478c52052a08fc11f1a62019469f80871a72448469a8d2d02f6036c6a28415015e177c36c863b2326001c65d80e104124594697411f828e377c0418d5702ee)))) (q (q (q (ReplayFast.packedGroup 6 0x39041e483cb23423ca28d1d20f1b21468603580691e5b12dc09e4f299e5a3ca48cdc023002a466623b83a09c8701a40368e3704ce390a8cbc5810a6e1b2a720c0691c8201ac8cac13d096e464e1e290cc801719ec8ce90c1233e002c08d46d58c7e1b52153c3af03ed074e0d382590072035c3398075054e17242e5829f22b616ec0e981f7231f12f426b518d89ca33128c5c20d1fd1462687f82a2a30b008c00a855b0ab20e94684409982d2026286cc4e521b1460e2ac8598a303157c2cf5103863e440a8bfc0c500460ffa8bec17f1aad45d606180c122e945e61b482e4a2eb0da41ad516ba3661b328b4c1c923b136ee6dd8586a2cb073426f516384ce3ae2894c3112251458618983728db70a2436d515d88ba3d228acc06f00da01a4748914d9f9a083c808514b818a02cc2868434a29308241058ea8a28f36ac14e514580de01a476b84ed1da1395e037806b00d2394c7238e571c964506276913d84121ce289cc5730b4d3b0e03580691caa0aa47615135864643c4897c363225b1934374512982aa05b2893c31b21c1448619c911d861a0dba88dc06d00d60d2414982daa21f08341058fdea21b01bc0348eb104163fc286cc0150042077a86bc50903bd433606280b3086942ee2368727085e1cba85cc2590c2542de1bb83c7076942c62bc85a8a15f097406a919ea157121488850a980c6061c8fc5075871e1552836c48721a1368e07d81248c3b037403e427980ce13b40438513035609e40fb8da30c3909e613c862f843e18bc6d1c60f0a5509e613c8da30a5541560b287569fab0c5c0b7817301e244427e2c61b0c89348e1868d229ebf008c00a842f07453bce366869b09ad38662c9830d0b3138462bb85a69c13115c22083a29c0b36ac14f4e01897e135a6ffc39509ad37ee0e38277048537d619183649bcb11dc40640a180aa02826f1d06d1d720f2483a4de19d16405c1e490189bbf1a8c31182109bbb403480d85132041376e23e858c9bb33d7c80782a9208137462bb85a89b9f08f47794dcb838e137a6e3c4810b19370e6bf87068fd335fc3f44dc1895a16b26ddc6cd21fe47ba6dcc6cd0b0536d614f8db18c8e1b5c2c042518112005c046802703be09426d7c47308a136b626c8dab8c42192a6d4c313011202341274da785120a7a6d1c60b23f1367e3668d9ba1fe47626cbc4bf09b136566ba87071b1b35fc3814d87811e022c24f848e9b073f547a582a91f8935fe047808b1aef10fc2484d75862a0224045816e9ae3005c01381de9ad335a42c14d6b8cb619426b4c5c50dad359e13581b50401358e4ba839512c106ee0dd81bd0aa935862aa81bd2195357e0d682009ab7457c18b809a8b5f01940d385ae9aaf03ac69c4d5381aa036c70c4d4f8ace1682176c2ed0d89353688e86ca9a9342942c14d43897e1372159cd3b019a022c86542ab855614c4159414d82fe03ac0a64d41808a040a69dc08d04da033234bc3cd0d2d34e6031918e9a6f016c0184d35899a15ec2aa4d2f831603dc0924d1f8846347a696c17922fa04722f9c3010be534ae28b831b042e0c0a694d0dd0cdd348e19982930605203e25e84d8900b185c34c47ed890212e23abc0f102b11c3e38787570fd91e4e136835a8f0f12741ff4777887e11423abc7570b22348a3abc787101e020c0408085062e0c443ab87770f260a2c17a865f080a09040e688049a4b11d44064d238f0e1b044074d1f870e0ef268ec6630d61346e2c885989a33155c1d4c3170b310e7e1cf801d075133b602a8381074120162848804901b10fc2294787901a1b343c3480d99da20143578ce11019345e21f84549a230c7c1794ced8f0e1b3432d85590fda1c3c2c88cec90270e6c22b47878f0e476c4094d0f85120c8c1574d0d8926440a679d1fb0b0533b66798083010a33b2685c39308a1341e0aa848c9a0b157c2c04d0384da0d6267dc6cd0b0133be26584c900611fe621f848a8fa70c3c2cc47878ff233ec3c385450b4d1e1e3c387d28f4748441b247878ff233ec2d38573101e15e43c3858f0e1e156c6818599062a0c4467787a3063a1e4a681c65d23f61614680c46b19ff04342294cfb893e1fb267cc639048133de09b816c99e71664188879299df020c042831105e61e4a676c77719d70a2c17a4ce5835e08b2670c087010a335a66ec42119b310cc0664cd7897e1462669c26d0602472a006d19f001a07da667c087082a0cc2666c01903b1332602a809a998b015c0ef4cc38ab2077a660ccbf20b20f348294cbf87920f2c82a4cbb831603dc0ac4cb9809e42ba24cc36102f612621f5c185055204621d3c4e507460e9c1f58452996b056467a80ff091532c621084b2991b15e42d34c6787160e242aa4bc9870a0e823a7c1a71b221d3c0fa4b91881e08fa577c06b03220332565c0cb08692b0e028809a931f0c5c1284893866e0332443c37707691f7e07781248f570b3416485548f4b109c1e0477d86fe109c8614115822a01da316c0db007a18b23b0d20f00e91cee14582ee8c571df431546e181c242e2316c2390c59190602c86408dbb107c86146db853a43fc33683628db3046c86080128da3107c21a46c984921662363c37f07411b0e01783a28d83155c2cc45eb8206046c8b385ea8d7f012406e90b88d131a240cd46bd82ee066a35dc1030d6f07ec00946b38042) (ReplayFast.packedGroup 6 0x2140d585b2849320341d041a1a32601a40378cd50baa001408083c5018a008c00a809908ee0e848d08ec51c4e0ffc2048ece813301a4035813c8017160436a83d2800b0f1406280b3086a001404c800b034201a409b8e328343002c00280691cd1002e0d080050c4a002c037806902fa09241dd8ccb1d623abc20b83770e561d848d08e228ec301a402f808101a6458c68a472b80d201bc758806b1c9a118c20b8667077213b475c4249800a02640378069049204dc71f4249800a0264395800b0e96068412485988e9701ac03485910b6a118c3ec472b80d204dc659424980d601a412481371c5d0926231841702fa1cac12485970b2a01a402f80150042162c09b8e131c86076404080d3218a05d417290c1054a0472124c015004209240ec472b88c6105c0be80b3002a356c3958069026e38e2395c0db04b21cac0608069003e1d2c18b830f197e05647098e310102355a395c06923560c4465f8e35047a384a0d0c005013201b40348e8b026e38da002c09900de01b400281a1203204dc78a41a1834200ec00280070132002c03791930e5605f43ee8f211baa16643b08cbf803e005423b81128ec3035c00a8021062e1d840ec910c8fbb035c03781371e3608343b0472b80de3c1c09b8fb28ce70aa433941a1800a189404c806f20ce04dc7934005878a002c04c86250792001409b81a0800b01ac7828463000906861e48625001601b40358f69202e06848214005882e001c036806b00be46147828f13030e468478c8ed90102001238fc06b00d205f40c38e448ddf069c0fa46818432426a312c0990c270f148cd919285ef030400f91110622056a153c06b00d204ea002c0d9041a09641988d390b92001403a41a188c608343954099a326002c007c4930971002e75b800b034218941e583c901860304036806b01323eec8348f71205232fc06b81790ce6083412c800f054a41ec1b4835305f20bdc8468f91207e106427680830356184a04cce411d6e002c0d083cb0c4a01b403580210d023d147b28f5b231a083412c8f53054e026476f823d0e3d0a9e03583cb00da3d6c0d380d70182017c18790551e6a020c0bb8d910b92456c15383308d03390475b800b03420f2c03680210d02404c7d7918d01ae05e48d18fe88d03390475b800b03420f2c036802101b21a047d3918d02f23f3c01c820f0ec11a0675b800b0342083412c86808dd7073415186859b56137a340c3cb078a008c00a83a309fe139439c86eb075e13b47e18685201518961e283c9079618947958dea8c4b001c2cc41d384be469a0d0c00b1d6e01bc312919309723efc06b806d205a074c844803b034201d41068cc0834301ac0378f751f7e05e406b806d205a031406180c100be008c2e485cf0bf606841af905904b219cc1b082a520fe0d6c24f9091199e454c84741d39d6e01ac03786251eea39040058fbf00da40b40108393231a0f3c801868104161a6c87f81d320b1189675b806b00d2050400583cd2326390475b84b9078a00843ee86ef0c4a46347af869d0a121cf485d872a8c4b036400380c501860304037806d00d6008c7dc8f6f204e379c84586730552083412c91a10b320a9483c8f0322ea0d4c01a849f05ee01d48a9903d0b92421c28986248ddf001c037806d00d61bbc7dc8f6f204e379c33982a90b320da483c46ef800e0084795918d0b321a7418a86ee8fbb001c037806d00d600846df8cc120223d8c7d6905b0b3246347af80d702f2099c7f2850904161d3c00782a522f2413a34ec20d22b116ee6a691da80173adc03580690282464c7208eb7097238ac1e2919100de01a400585bb235a468471383c71c4916ee037806d00d2008c00a80211e560e8c8d08e271c3a463427f8e211c5a450470d400b9c560f14037806d00d601a402f8023002a0084040800b1d22392473183c708ba05e40698e8f1d123a5c1d1918d04ba10642848e751a5a08f4152869d22f5002e71583c500de01a401180150042002c1d184d30fba39bc069918d1d023a940d3803f041208f412c81d1050216ec31e47dd878a005401183a30042463427f8e5708ba1f74040806900be0ebc2768e731d563a1c0bc80d304b2082411e9124801701bc034800b1ca23b142768ecc9ca301bc03483c71ca63a92005c06f00d2002c75183c71d49002e048808100de01ac034805f04b2354c7298ec51ca239b4766845d02f2106469c800b00220ee2729c0690122354c037806b00420f1c0208e531cde05e42ed8235047a19c47404e2b818a4644034802319b646847158ea91d920ffc2048ed29d5301a41e2806d1d2a008c00a80210746463427f8e851d52451489e51a1816600548d040998166005404c51ad80de01a466d8cd5078e334285cc2092171464606280c1232146ae0618069004208d4115911b1c3608dc70f51a5a376369a88dc239047a39da839c23b1d313cae01180150ab615641d24eb7a32639040348f2b096e04dc75b4f29878a3ca26b6cd6d0b8d41ae0aa829306091f3e1ca87ce9e5b15e488d4f2ba326390479583c900de12dc7964f2ba326390425b8f2a9b6336c48f74f2d826e41ca795c3c508ee3ca409b906a9e53008c00a83a09c8301a40378e411e5601ac7968f28a343356c2cc4f299c8201a40378e3f00da3c547948f1a9c830f1472090cc9e5308343974e41878a)) (q (ReplayFast.packedGroup 6 0xec4277451b898a147428d4e33863e2e1a718c1af09cd38be2b18aa49c5b030c0184e2b891a14f42c887d29c53191c14f47a38f461612713cf1d1e4a16747914e17a3f6476a3b2c0050ec9356e2af90a69a8b00143d74d3f836a09ac1194d3d8ae616aa699cb7d0a3a2e0a698c55f0aca295213cc25704f10e9e02d83a68bb7034c2ed4cf58326049203cc06500f11a0e04090ae8c5b095c316462580ca1892174c2630d050ade01a82e8836f06dc15b401f831e007a3edc32321e11d2e06f8d5a8787018c1e145df810616440438d3f21a234f40428d330c5234c46a285490a821f6a062c5910b26057c0168cf50192454c0c6800881830304034806f0baa1644062858f0e9612d42ef40ff831e03fa30ec0490c3917a613585e88de7020404287130de61c7c3854819903237cc04e41b1836243ca70ad1c107fe10fc1c084549be7006c00e8def845a032c1ff4d9382aa123a6a9c155091a154c8654cf9810602146754819816e02e4116802f07fd1f7610784988fb713b427e870e8fb310fc3e7c10d08a91d3e0e682408e7305541d6471f99c2073467c86b48d670a4c16946a988e61dda34ec1c70e451a5619f90b08cb3071c4074613805600640ef42b7856e080a2fbc1ad0405126601b84988beb1f7c0a145f381be027a2f3c057022516ce2b685630ad232b207fc0ff2155047689b811c8a77037435443eb835e07721d6c43f09190a9e0c787568343133c01840b38abe0eb2054c1b50bed02968a6820d0fb1026604c80a51066072441e40a5838a071c42a4099903220b40e6881a80bf06441ad400d8ac212f47798582800b02648c9800d054e068400283c507d60f2402f80a500d601a42da8598814b01ac7958d2080bf0f2425b80c3018201b4035805f01520294059817702f605f47b98f371eda3d7486c82f906d20d4c7b38f55054a08343a740b3814a02a403580c3018201b47a08f3b1e8e43640c181891e7a3ce47988f3f041a0be41b48353054a1d3a02fc3c9006e12dc03580690b6a0f14036805f01663d0479d8f470d3a105c76d8f3d010203441fdc20d04b245ca059c3c9078a0fec059806b002a356c8cd8edc87f7035c01b806b00da066c2ed8609046a475403a86b307f608341078f4887f70f241e2806b23363d821f5c06b00d200342da8cb70b320fec3098e1500d601a400681a1096e395438f84171c8a001401e80d300d201ac0368e4900be392c12c86cf235e1a540498e47046a1aca1d6cdf30b3d05360d390b8801b026400683c5004600548cc814c844343ec2c3414d834200341e28023002a1f6c1d887f709fe0e8a00fc48702b500368bf81a10132003432c800501ca01b4034805f003e0534208837d04423a3c7368ea31d7609640bc80db0bcd0886072806d00d2017c02282211cc6399c7358259030a0fac1548dd70bea354c2d98625034e39945218e6084430114072806d00d2017c0bc82211d423a241f582a904ca17d46eb85b30c4a034c0d38e991c42290c73c422182f20114072806d00d2017c06d82211d1a0d8412d83ac8443036c0bc80e5018a030402f8259233e375c37f87dd0b6e07c42318ec3096e12cc6e88738829b01b4034805f1ce23a4c7538ebf02f2036c12c82a91bae106476a401f834202640068659000a0394061806d00d2017c010801f1ce23a4c7638ea702f20ddc02280db04b208848a891af0b6618940d38e9d1d0614ec2f9822b1cbe0b9c0a6453b846a091c0498e28803f068404c800d000a02cc00a84110a76356c32c80e5078a0314059806d00d210d425b8477003e3a3c7518ecb04b2118c73686ff82f2036c69c401f8182007c00a80210f9e1bfc17b82f9091605642a783170e7b076427346ff820205ac37f453b854e026400683c5018a02cc21a853b08ee166403485590f9e3342376c55b0aae120a29dc0c3018214ec0044659878a0314059843508ee1bb2309c0830102021406180c100d2007c01083fb1c2e387c17e822b062e05621fdc0b3002a356a1d6c3ad033108862fa82210d9d0eb630486051aaa0cc4110c3ad0235003600681a1079202641e2806d04420fec7d142218132184c11043fb818a02cc01180151b25088600681a10792001404c82a701ca3eac2c58221041a09642e491670cb21cf46bd83eb0b763ef420c8dee801b06841e4800501320f1406280b300be0fec006843501ae008c00a84b708ee0e840bc80e5227e35ec82b43fb81ae06841e48099078a433423b8099096e05e400280e5034201b4794902b227e35ea006c17901ae0394110820d04b217248ea916722b60fec1d883ad0019387622485548133001408080989c2715142a982da9b27466421a4d7b830e118c08d4d57862216626a6c24921651a7679591a08d2b08f40494119830e04620d0c06f0d3a3eb4002869d034201bc0358f4301ca01b434a8fa49a5b03940bc8688997f0c7c2dd42a7800a0404153469d8d3a05e4035806f02fa3ddc0028069020246523eecd5501ca0f0c0f385b68fb3082c7f2469d83421f64304869d23aa01bc03485d500da1f746c991a08fbb035c03780690baa36448d0806f002a00846618d7a8d3b068400280d7006e18248ea80750c0e46bc03787dd012608d4359869d22b236447f246b3802a1aca3eec06f00da3bc41108ef88fb306843b0c0d703351cae0bc819a8c4b) (ReplayFast.packedGroup 6 0x11e42284fbd860e45bc7de831b154e2efc50f81cd0a1a262479382771a863d541b1516f860e287c183850d154e2c540e68f150c9618846a18f27872a300a183d1b3060e46dc8b78b01225e3c9a8dbca8f236710fc8d34f41839a3d027d6c1c91f5946c60a2816c9e833d044e351ad872613728d5c7db21cf439c78a51a7821a11f42294429839a10a24f8c51d13e1468625f851690330724793430782aa0c448cd8553045a432c00d8819060e12cc05c809d02dd35862c98d61045920660aa8819091d466e0aa83111a0e124418390baa33318e43515197839a3c8a8cac1ef09e1464e21284ac9c2b12440868e149aef05546bb5191a1ba3c548c6c1c512d146168af816ea2ff032421a4dc1819637028bcc425238117b62f68676a2ef42ec2484793a1961e4c18251758ace2fea224c02b005e11228b7c3491f7945ae13d827302e9458e05c84b2a2b710941ff5153838a39928a6c01b005e0e828a2c4931ea510a6214829ca28315942b08b04a27b0a242b282aca25f25cc886c1c5141143f62b08ac6a1f709dc1b150f38c3a04ea183c0bb060d43966158c4508da2fb286cc08b004e08b239ec02f003a132439e50cd86724382526c5650ac6293285dc425096542e60b980dd027942be19c85a8a157158c2b28b0ca1230a4c1a485791f5e0b6a847c38107fd42362ac85930532132c2aa508b80c645da695c4c50a3a34ac6a75089862215640de5087821a11ec22b5075821a05ca74bc4370a6a3a5a82dd12f0b413d761998f5ca0b3071414e5057886e1142183c0c7032a0c1a74bce9708a9413e85e81d89f7b15d414983111f7940fe1498349060540f60e28f149f7b0c0c0548fbca057003451d5027a3b6404685386cd0a6646ca7dfc531228d008e01184009d5704042358e550b0d06f62c98598832f043422b4023837a065c21f80230919065e0de81970e7223821c6cdab101d065e7df81bd032e100c1c68eaa9ff707345114fbf837a065c284850d08fa3e427dec2e10d653eee0e681c91211133e2bd84cf0aa93ee60e681c912213ebe0548302845b432c182826d0459065e0cb84009f5b07344834fa7897e3e9a7d5c5610ac631c27d3c55f029626227d2d0a50b013e8e1ca8d489f2310fc228880d1eef0e047b4c0590745065e0de8f69032d3dce51881c513393da67618f1c832f06f421f848d0e72065c01188e2832f3da40de87391ee6065a7bac1c513293dce21f848d0046237421f8f7308a220341c9810101323cd679a8d429ee7237425f846b10763dc60e690a70a6239920cbc1bd087e123439c81969edf11b454e4f6d838e247a0cbc853004710741ff802f0046007423b81969ed33b0c0de4f6788f6114a7b0c0db02993d7e21f805b00ae1152718ce3104593d7616e86b29eb743ec2c141bd837a100272fc55f1cbe37ba185c29306151b6e19186da9a9335247004901839a07244804e31899638c27aac6630cdd3d4e28e85670b3d3d3e14491969e8f071c8534f45838a25d27a1c2931a460ccc2ba82df01520b4a7a0c1c912253cf625e8561214d3cee144856f0a6d3ce60f783b1202138fe262851d1c7d3cde0e489049e6b36ac1514f2b839a3b1e76385849e33164c78c4edf8aae3862722cedf14f138ae8b789c6837b38ac0de8e111da6391478e8837117a22ec43288b9109a07342628f299b5a3c52793c2891e473c8c325829c9e4712fc31084d89c8b164c1888e4485f715842c141bd9c563c740de8d531c5623044268837117a164c45c84bf039a0bec691830d0d82219445f856b214d0bee71581bd1aa620dc42688b9039a230445e84230b26223c79288bf0aae1b0420e83ff005e00741c6838f03c2123445982f905f615542ba8f2310c93c9625f8d5a9e4734bc1918f4f1ff6118c7fb4f1d9e0e3b5278dc1cd1e2b0a2414e4d538622354a789c38d20e93c1e017801d1e0d37be262851d0a2906f671583f5042e37bc0de8f1510323c6c45e481990323c4a78dc8371172073466b86b10d6a198c31c8d43081a090278cc31102aa123429e85989e2b38ac40c884d1e270c440aa816e9be70c341498333060937be015802d1bdd06f66f981bd005e3c1e1c783810e7906f61ff90bf037a06bc782c4e70a160e82715ce2b1e0a0c3c45b824b049e10cc3564f059c560fd410b88bd116e1f4c2ac88b9097e335c35886631bfe10bc45042a19b560a82349c693049d3bce10483629de3157c2b188ce9dbf14745394edd870242fc1ff4edb8392203a76cc33323e93b5620e83fe9da70d24767c5790b553b362c982931a69108e1c3842307fd24964918929124a14746a74e2b82aa38aa765c5590fa53b26172813a9d8f0a248b54ec59caa1602761c55b0fa7164c3e94197811e11442298381032d3aae1c08eaa9d7f19742af90fc9d6f0c4c3604d0b88d6342a755c47d08a131962368c649d5300143e14799800a1e623d1c3230f453a8e00287be9d3b038403e4e9782020a7a749c28905410d9e1b385809d1f15ac19185a09ce70e4c7004e71898a15843628db89cdf439439d4e6d863e476c86f873a9c2f385c3724e6ba1ce1682734c18b01ee056a732d16b0b0d397e67986b09caf191414e4e55a3121b32722ce450b4d394e28e90a29ca30c6c2dd4e4d803a077a722c5390b31390e2fa81408187008406182329c8333ac87291d89c7f))) (q (q (ReplayFast.packedGroup 6 0xe4412384ff035a2d1213cc2eb0c05089687d8924835b014c0ec81ad1486070430e809d016a02e41ac83ff077a120c5a184b3091e05140b182e9044a09e4842905f205e3f0c797832f1dad0896112919885d30ba413c8fa9210909e62ce841b1f6e414483f903b204a09e48404b45818630dc1c8855909ce153c5a28ed509152d162c8915b1f6908961128a7717c608645a24fb5a38e12427d4c31f170239be8ed86cd21fe44ba657ccaf1489257e8ed895f2145343e2b58d0e8e7b118c8be4657863e0d9230ad0fb1a5247622eac92904ee271a1c8c24701861cf2174cfc121060d8482e4247818613fc30e8559046a0c5c1c885990a9216442738403048e175c00485c70b9a17841aa865704ae0efc28982a50b8617540d582e90c2a087a0a9c44702a639bc681d15b09212d0e5a18d029cdf122c24683ff02a642fa1c8c317018613fc2ac84c91cde16642a5842d0cfa0f041c84f178a8233dc098913b22260b6c0638d5e8d0f3c543438d0e9cdf156418b8d1b186d2d0e5c1828b153102ce2c380b312bf1b3453a90ff23b22d0a061d0890185126682590651d7212647da494f843239ba49fc57b052e155249ec31f159d1f767e990311d363ea43ee8f16925b24f44a7831d12bd186649f8619125939967328e7b221e3f228e7cb372372254a8e6c1c5042146e60e291d8a25f2a3c89791d916b903ee07d855486b302dc05a835894ef385c8dc8a76995f32bc10c8b92a38f059c2cc4cbf997e02ca14bc295052d030e06182c580aa457a15cc2c50572155265fc9f1197e471a8e5c1930281471e4ef851d13c14666518919913e246e4520851d147927c64f889f2a33302cc5174e65a3964662061c4e501850a5e14b80309c8b108421a427982fa09e249fc323065624fa681ce651575030e18b855901860e0468d8402979b10fc24881631019030e18b80c3049529de5e7851d1799030e18b85590186032468142259c8a089470b8a7705162d12112ca7505162d0a061c0c3012a015430e8089238e0434112845308ee025421a51b9816616ec18f8d32844b043484e844b044a46e406651c780aa0c5c2ac83a1005e08cc13691c69c8b2f448ed80b30d9a196c17a8b43968614745a04a759c8a29d2699cd3316fd472e10782091d15340e68191c7801216628e1d09d0062042422951b982860b948dbc123027946ce5b391d915312b4e18f832315a5466e18f82eea333403c8878e9ea30b0a6c1c25181966e0cac571516f8ca61b92079c0f301ea1552883c2e105a539be8ec831f1cdd43f66cf91daa1cf439c74750d983de4352732ce65193d43364cd81ef193142ae04a816e9fab033404a8fd49f57160c8ed8faa98e3158463850918b06476c87e5057863e428a524ca490656295a70bce172301224e19a8892a07f0c5c04a824ea04f10bc6185009888a0ffa7dfca0508da27da618cbf308da30c25d1cb9508da2e8a614cc2908da2faa7decd2f02793e9e342829c9ee312fc6ff4f2b839a409a769c0050e8d35860aa84909aaf10b425a4c6f8ace31ba3c3c7870921342e51e81cd1589053e0a78a0f8b26156c6ab45159fb64024289900a856710b421982b289bb12fc28a422d86220ce41b7414f9f7a053a0dec3110379053e0a7822d1875053e25f814f1a1608b426e8a131ac226ea26ecd0b097e3dc4546414f829e342c26e8a95141e3cac583414f829e0c1c18890d90af23cb4769834b19b9137668584dd097e2a347b88a069a170c442c98fa71a153ef618885931f4f14fc2cc4f37839a3cda7b6c49f1a0d385613b8fe89a17340461e822d86220554116801b2309340618885930d8128568cc8242869b1204883414f86220d340a783048d670e546e5434b869616a226ec3070853127c78c4307860e422463a8f6d062205548754307860e10a4143829309ba2adc64d8a2d164607348f244dd8852154c7b68d010d662854214829309ba287c0e68ec71629137626e8e148d67137450a89bf0d662aea26ecfa71a1628547b684bf08520a4c2a98a1f09ba2c527d3caa71a1710a40aa8f6d0aa6342a50ac307157228bc50a8f6c9c2b3ef421442a1839a0a846a14d618abe052c482460381ce180a685cd07094e385250ac4290aa60a1c0e6829d0c9618846a183930f9d10a62148f6d1ac231da266cfbf09b110a681f8d0b08523db46b08fa6885340fc68584bf085228542b1814b121110a67b68d6118f6342c0e6903f097e3db421490ab214d068626681a0a07f0c1c7b68d6118f13d760aa83048d67157c3594f478726415a685cf6d1ac22a9a23cc4bf1e8d10a60e68311069240fc8488579021a085c23c81730262024422b874f08520e4c31a85331eb913760e6856505120a7432586470c421b5c26e8d0b0b0142968a38d42a12b198c86e82a3053a040429991ad08a935860aa8311060a156c21f8739233616946b04f5d8cc61372054c0a91eb93ef62a9919a9f5f18cc3364f6d9eda42246204f279e4e161a359c6b31e853d3e2b28f4e9edb0c1c6218c4514122a3c61584bf039a158c8534f438b023c9e8528d9698af1a8c3119094860f0c1c8448c75060e42248d98c40860f0c1c63b83072366310a359c1cd1ed911e61498faf0d650c1e1838fbd1e86433463d84bf154e287c62b8b15039a15a41448c37053a192c32286210a6e350c21b83931e4e) (ReplayFast.packedGroup 6 0x88e1e1819f044615640de828f13c6253c193432f843246e47e28516864f2f1c5bb831f13221854557428f8786067c78e82230ab206f4059832f129e341436b864d0d96427c36690ff0b6a0d6468286d70c9a1b3487f86330abe251413b90fb171e0c9c52f81c51d8a0a74121828f01a600f434445b59a0a1b3487f8b3b12ae46e4536432f9a0a1b3432d8cbf09261fe44f5832f13b1088e1e18559037a088c2a6c9e3175e2d9454b831f0c2a25e2296c5cd07fa14b21acc31f21f619c4492432f863e44643ee8e2b155908962ac81bd0786166439e854d0012100c197835902b9088e1e180b31e3a157c2c086d70c9a1b2c84f8559037a261c1118a5b137616d418f82248447157c2c086d70c9a1b3435790ff0c6626ac2da8671128609dc0e282430446102c6f78b609357157c2c086cd0cb632fc4f38493091e05144eb85bf851616fa4c3c559037a261a39ec5590b32152439e84e6930f2a342af85810dae193436690ff130e16d43388b5a930f157c2c086cd0cb6279c4eb87dda40a0a2c3ee85be8e7b06f439e8598929f04346f247d98b0e1b4c31387d9158e2a248498aa48fb31f642c386d30c4e1b3487f894f23b207144d5896f2126261a4a7c5870da6189c5c68b5721262db23ecc9c713ca28fc1458561064a36d2315cb670b0e1b3487f8a99237225ea192c1011bc9088e8ed86d70c9a1b3487f863323b20a744a1828d04ee2e3c87d8243047e05ec19282228c2b071430a422381a618ac1114671863e47647368625846e0d8a2dacd050d9a43fc8e78a68833f067c64f83070b0e1b3487f8b830ce22aea130c399088211520cfc4ff060e0f0c0cf8625060e16d41e187d904c1189618383c30c4a067e4f18bd1033e253a312c5b5078627d431287f909260c1c53b4625860e09865df862504c129068ec82370e75189668286d70c9a1b2c84f86cd21fe2dbc18f862521f64764492426193b60c7c130911893eb107484749f18116023486549e393c627d44e28911147a290418f8567098a14742d086e30dca1ba487f86650c9a476477984f0929f2e0455c894f193516d62da8c4493a70c7c87d495f9dd23f9c11c8fd88fbb0514080816a8f0f40c46e78fd28e7b445c0d546c9832a0c1233ec67d206a3bec11d8fe88cfb19f411b823d1de919f677582391fb5189688c8b451a6516fe18f82f08357173400481ab0b7d16d61e183070cfa2f4c51884830c4a26742da8a988cfb0c1c73746719ee6476231ec31d14a918960e08b428bc316648fe816e8bb33c1c1ff45d784320bba2e3c0b522fd16d60e28e1487fb44c41fe82390b8d0f0e18a80b30ab20f0c70c85990b6a453c1b745bd835e08c22dac31502de05cc06186708b6305ac09e818b2221140e05b8aca893306348884403805633321e1c3150166156470c85990a92139c1c8c0c102de05cc04580c301e2274c02c8009070200c21bccb750a3a2dca175c4930b750a0e20184c90702139a0cec01b005e3c12071c0e5023502ce05985591c3202cc18a861d0ab206742cc859101c6100400485bf062a17340d58281018643aa0cec0b301c60672140c24b06de097e1368232833f28bc4cd81c51571067618a835f0c3a15642cc85490776139c2e685bd237e06740b68503025205dc2da80eb033e087e3039151029106ae0f18d6c833b33b400490d32275038e05983150c3a1564521859909ca16f41dd85c709fe038c0b1850302ee16f4029835f05ba06742fb86070b86457c33e91a904be06ac2f082350bae144c10f40e39486014c18a835f0ab216642c885d10776171c2d880450502076411a84010b9a00242eb82570bb20de42e1816d237e44ec14180e30c4a18f2140c31502da030e017802b0b22444489d80c9230e0022059c0b30186043422a82810a9e139a140c0530ab202cc06184550a961b248af4247a06e3a6c1e49038835b43a414e40b3a11202ca0b3ceb52092083480e40b38186091c0d680b308d618748af84b902ce0144216846b096a064c09e41678ab2164424e859902ce457c00e805307fe139c2a78490816706b412380c309fe15641c884e70a921324265859902ce05a43c380b3187d0986512851d144502ce1df87870a86154425d8261016630f2130c493097210b4219915f002a098213cc5b318dd02ce2dd8e17197e2d6c18f80b30c0629d2130cc3d046218742af91db0da618dc175828114da1cf418d859d04c20b941018e271cca1262130c59d06360a941e181310fba389c7c7826104f11cf685189f10c0707144a943c38636167416d81e509e22f0a140c61d05020d5417282030e7a180a140d1db0dae193430e8089078604ec09180cd04aa1cf41b1836516b605f406d819b168a183432182811cca083c1378eac8e7b167418f8de316950f0e15291db0dae1934098895f21460d8c1b2841b16b609740be80db033618243068d550c862d14140820f0786082415d8e5b1d223924041873c878738f41e18e4e968b476c36b864d06c61b2c84f90fb046e39b4492495f863e2d6a175c95f0b3a40047c28e87200e3f741e482eb1695257e4af91db0dae1934365909f0d9a43fc851836316b647644928aad04ee38aa3c3c54f0f0e1232301cf8d1d5a40547d880d702ee468a169c2d302620b6a1c8c24705d10cbe2cc83bb0bba3c5c17242e980a6457a0d6d0e5186e)) (q (ReplayFast.packedGroup 6 0x44b46fa41a58dba068e00e807c828f268c49381cd122104a60e281c7157d00fe01f8a53038a274201fc1c9038e26ca000d117012227d400080090b9a453c1fe4001828e156c86280d3222e327c094835f0346182430391af13ea366c6da8dcf089e12e430291d51c320a9c01f81a504aa1a3c1618093006a00040bb8e588587024433e82c31cf20f2c7f242c38472446c1e58fd6834b051c2ad8599218a034c88b8c9f02520d7c0d186091aaa181c8d789f51b3636d46e7844f097218148ea8e19054e00fc226849105860694347883906e2113c17180910cfa257c8ce88d710fe236410c83f907ee11b41dc8fd685870da40a041a589d20d7c1b882850d1e0692142c20504020b0c0dc41a581a636440d28239107106967bf8f4b1b0617e20a3c55b218a16640699117193e04a41af81a30c12181c8d789f51b3636d46e7844f097218148ea8e19054e00fc306864323be016410b85e902820da416e86df1b2208c40d28147045e09541be83af03de207c142881a875f2114142885e86fb034c0408f7d1f9a05dc1be428584aa034c0408e4102ee0a141be80a51d010df603383af066100060408001006a0cc474084111d0500fe70c803f012608d405780811bc633b46998e5d1d4e3a942f480eb06fa16bc7444ced847608d40e0809119da17a433e83cb2065378e7b28e4b07963d8a6ebc0350125373e64f844f089a33fa6dac42f2429046e075811a9b3710bc0948c9f089e445c6cd8141021a0b8c4574d9b889e04042ad814105ba0434431884b0aca386443c8d6da37647ba0a3c0d30bd21b7c6b68d91028e39d47e78fcd079632ba0a3c25903ee083473e8e47028e39626c8cf4d1fc23e040a38fc69adb034c0578ced1d42397472581471d1133b601f8caf00ea364405283cb202504a664f9117025227d422784b903261134676849106e60c3482a4ced86e2113c25c81931b2a33b419d87de9a6700fc0579073012533b625c819300d610840668e43067e0d5a115c1bb045533ae0bd8f32999b11742374cbf87b24852657c03500ed327e88b8c7188ee050c25c813d08a60b740c98da298df0fd42454be380322f8a178c29105e130fe0c7815897cf0b2c160837083c3138c0f04be3805a0e8a5e9c02f005a4612135c86b105607bc46f41b5836a09ac0ff4b938702456a158c06300ca0ac25c8cd550b6e10e40714b8f893e1232297c49d083a122a266cb8f0a5e13325c7d0110b05078602d81e09707158428e859e871f153c2468491071e456a5bcc33d06e11b9e31b86e696eb191c8ec4b618396476239ec4bf0c4218ec39e84d8968b0c4c1b746878ad61a1a5a1c1b90405045601b80e701ae045259dc417216d02b60708069032a02b2566c41106fa0ed2565c3d90ef91d860be8760954b03dc00f4697806e1a5a1f8c3f101c2290e25b8e4489eb13d452182b094ef11f485a4a75a03a0aa48314a458ac636c2521c4610a6d28a608091a483e707cc27849eb82aa0c16188830493cb00143d949e38cb624924d5c7d3060d261e0868f66924b0a2c17847fd85220ab23fbc47b20391fd622e8fce8fbb196c17747d99d1e45bc86a47b7851614da397d0ff05163a5c29b46898e5e1a248a587fc8ee30a4418e82ac8e7b1cf48d04689800a1edc28586890fe91cf60e0921a8d131cf43fb84bd0ac21a2239ec0050a0e1eda352c1c104124562344c14b0ee119c62c791828bc3034c35240c38b26030a2eac57505c2371a2dac0631bad16ce0bc80e28b6316cc2d884b88b6711dc58343a180b20e822d8c49f1631153623b84528887128c2d343c386860d04066439188ee12e21bcc09504a5037606e809c86b30c7c52c42eb817a38b213cc55f04f1065e18a8172820b10fc22191108167065c18b80b30ab20bac2cc817302de17842c8810509320324193d1c100110bae7658196833b132c0ce42b98b6631c2111c10d08ee12e40b580ff08a5065e27f8196833f0c7c73591d8832f156405983c3033e11ac1118391032e06f478e85b513c60ae41934223832e15640de83c30b6a0f0c0cb8559037a15320cbc19f08d602cc2ac822307223c740cb82b9887e20340b28490832f067c11180b308d615640de819708d6445c0868453088616c2111c3c305d6156411181bd033e11ac0598bb11e3a30fc2c88599204e3efc7d586cd097218cc87f865b09422d9c10c82b906b20704273854f092205146758a9886b347642ea823e857316442ac90d3222e0d6427082b886b301640b283a10706124215cc16b027a050c07f82b902490bae11182eb129e15641e1819f08d6088c0de837906b118ae10c823e86f312e424985bb1c2e0c7c1bc4391837a16641c8854b08a10d664f5895714da07148ed86cd1b362cea175c559044606f40cf846b0786409c5d1800f0b76385c18f851d16c10a3e17584b88447088c147819f08d60bde086880c851f43940cf4223833e11ac1118197186d088e1838223186e0e741cc819f01660a3c086816a851f11ac04582f7051e00ac8e1428f88d6059488880b50316089603e813c844702cc83a8c36833f13fc2ac819f037a088c1e185b506b219c431583c30ab2067c0de82230b6a0d6478e8225051e0e4c3ec4671929e284a2dacbe7148a26c45668b93195e09dc0e28b9123710d665148ab116f20a2c8a98992851f10fc248816508a9) (ReplayFast.packedGroup 6 0x1ee03d88611115136e25e81c909b5367e6cf85808b0b16148508e8ea0a3008c3fc4f419e8224a40e381c9138d40ee2d380e107e6391224ec49d091d01d601b80d700e9285613b81c7142940de0e091d8864b0c5c19288be913b11dc2284325862e0c4c81b830f1112236444e885b119a0c94322905120750c9642d832523dd414618e887306360c7c47c8579093e16aa81dd1c9213e10fc4928145171e0eb447c84930ad2168a81bc31711c53cce799836486fb193c1be5035863a43bc7ec50278aca480a5abc93d16ad3f9e18f8fe685ab036c16a502585ca04fa808c20d1ac53f9e1b2921123b53f866b3824c822700b400e811284e317dc138487590ea18227eec57f05c901ee430807a90eb355408d486190ea218444f4fdba1a638a2430c32b10c1291e191831f148d18f631e8a649fb30c74178411d830a047243ac31f063a21d27ebd09f1a9d13465b684d102b13f4e1458f2383923c8a7e2c28b1e453afe1c784e695b73afc2df462f883618ba56ccad915b5074e17882ef023644dc0e940f981f238f27e0c15f09213efe083810f00613ec60bb8fb085af159c16b411582ee0452775c03b1dd5054e01581529deb0c541bc46d1818e1b42165c2cb1de914b68a7852c83c306cc0f04caf81a232ba59dc45916752de616e8b7884f3166c13c42b98afe0ae27ddc18b22553ede06f8cc882a700640a94dc186263b62368c3411b8106ae2c981aa8573157c15c44cf8626094a14ac295099d0f661ec86d09d33121c74c4fb580ae43da7d8c0d30335046e0bf811a9baf08e46eb4d8180aa0e041d1459d831a34ea0c4c1890b3a3602137c26f04093ea61bf9154902711ec4094fa78ca60ab27cec571076212f47cac1ef09e517e62b785f8894f129c2d34f8f9df6094a1b5c33f06d53e3625e8dfe9f0b10fc4c34f81862a47d27bfc5d502493df634d84bb09ad368e23a85d50fbf368c3ef84529eeb0c541b94f7388ee33fa55bc10123612ab63bb89f50ff12a5625e87fc90b321645568ab7129e2a527b3c4bd09dd1aae7af86aa9ecb0c4c1b54f63801a0e4c17d86cd0e5e1b2a132c20904c90b5e262851d09e10b5604291ea83730b5416b826f03713d2e24983ac9e6743b415642138c3e084a797c2910d893cae33287fc9e2f073434d90ff15db2bb426c4f05887e425277dc1db0cfe077a633c0051d52428c3e3466185163e9a0afc15902be063c2454091812208e43c340ab98ce430a053c46f0d1a198433a8609076a02ac053819a9deb0644137835297430c741958ba09de70f7c3684eeb879a1d848eb81f88d2f039c34b4ead82de01440b643fb80c20fea733c3130b99056e078815a8d2301443484ae595a62b92731c1c91d5a0a8a730ce611cc6399c1058f9c9cc7083c1048e629cc33e54730820d1f25285650a84d89a3f072414591bc98b32aa448e89bd0cb22aaa54dc5630ac2316c54d84ff18b12a6e2b18d1f0c1a2a6a774c31702d93ab66d584da9d4f07244c94d1f8ac625f21f1c3e309f6347a750c30d06d93a660c791929d130c54186815899b3110c66c4e83887e157c406845508d60e4c6c14d618622358273ec0db224939de10c83f69cdf0c8c87d4d619a0e39bc6b04e75862e1732737c607217539ae2ad85989cab036c72a4e5d862a0dba72dd15f003a3b5272cc2e50b1604f20dcc1b90401068e07081a29cab09748cf41a581c20692154c421096e12b20fcc0d700ed0476154811d03f1393e1ee85e49c7b064409241a387c2068c85640fb8596049407c80fa9c6705ec12d83308be30e1c2f84d37870a34da317c2630c5d38b618b809502e534a687d8d2920b12e362298cff0ead2cfe06684210b4d2cc67198bd8875f0ebc5c6831d16612b6e5968bdb063a2e2256ccad915d60cac59f4ad986460c7c56c4611875e0c8c18f8ada8333035c0cc4309861e0c2216cc0db05b116d607285b483f707ec3084e2b80a2044a714c0590225389e09b8cca9c4315642ad839e802300441da4309861206341814b6d81fa056249ec32312792d9e5848b67063a2ec2589cb6d16260c745de4917922e24044ac4e1f8842171c2594e1b8ad245d270ac04f00f937d62c290df2135263e044808d131d0a9e15387da9be702240468df29b6b36d46fa8e1b046e38826fac239047639e26f9c30f049d378e05e80bb1b2a0d4a6dace1f1cee08f474c4d9b9caa476a14dc02f005a0a6a6c8ce011a921a8c2988e289b073e947004d4b8b1e1662699c56523763c52676c91f1566071c4df4c9f9ca20dba619c20d1a952f867dd8f7514552bb6299829c92e32bb42ac85570ab630cc616897109992bb62ad8a8a92e315642ad8971185a07245454a538ab201340ef81af03b6165c30e824e936b05546f943b7876e2b324d9d13309ad257e13382591b9907de12c81f69223065425c48ff8516217e10c82f4903f072487e47fd8ade46523b8d20b23991b7e078801e8d93486c84d46c38ab60ea2347c1c71b2d190e0e684cc83ff155427e81b903fd0b1e00d86c283ff09bc16381fe8c1b07242664607831e1b222fcc1ef0ff917a62af8f2a8b9b156c68d45af88ee115a06ec04901b90ff64ee89b5039223fa1fcc05908a10fde195829105dd099611e80d5219d07e613281f8875f2f845a0832b15d90df62b781ef0ee10da620f83c08587426c18e90f4854f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4ec09f845508f6385257bc43f15c33f04078849092d33eb448e4965816a458a4b0c3131f1d24f62ad8591087e1552218c55b13ca24fa215c42b086203321a3c34f01990d161a2834701992066259818f09210fe61fc84528d5710fc35540ab883e02aa3e0c19501991eee1998ea08f270d2408f4781867e47d2355c55b0b221aaa29cc6cb213e1b3435790ff02aa0c443ed84931a0e354c6c98553042e0fd47ae879319ae14e43b3c1011b4e21620a5c14b0ece22a443c884b103e208a3b3c14b085222c23a3c41b2249052e3a387810ece1e045a78b53097e157c0a547818852305a3b3c767181d1d1e1118747168e2fbc53d881f12c11d9e540881f12cd1d1e2148bf685e30cac84f91c921e2124c178814507591ca63948ae10e522e8459a472996ae0c7449e8afa885310a4754910b1d5210a40c0872912ca163c21487470e523b8c45447299d5210a423e87470ae60d2c3dd87670f021f0440c872892cb259c57b8c1310322a023a3cea9085206042c784291d5215cc3a384a71ad610fc2ad847d0eee2e345e983ff09211d1e4b4874712ca2d323a3cea908521d1c11188a492d330242148ea917362d3c4fe89691e6209dc1618219183130262148ea9030230226b5c4a91a7a06341d64c098b1e10a47548c090ae6156c23e8777101a2f4c08783a29813163c6b5496592ca29fc7e98c089e63060457c4f2d838e3cf26b5c6c31149052e0a58a5885df35ac1774f0b8ab6436a754cea9085230543938c0a9dc71b0c183434b9e160d2a769cdd10a1d3aa67548ed31e5a10a476183071dc53cb66078ed39d5210a4796855b0fa633c43938ed314fd3cb6214872718090d2e1a58c8c9e17129425c4cf1862233c2754cea91e163c9e540860d12cd3c3e25e85611ec53c2e214822308ee00544524ee390963b4e30688229d5322a42148223181d3a8e34c861b2341395e4f284529ca3086466b4e398516465a6f1c33f1bc60f0a6bbc4992222351625285aa97db2fb448c4d3b88a6115c22083a300ab01540b94d379f2235da678c10d08ee05cc162845699df0e4c66ece971e9d315e21f8f6c97db07344814beb9e4e216229cc18d02d9088e1118f73021a11dc22b84b900aa03fc036442997da14e4450842917d503ce0e3865904ee315a002c00501e5077e00281de99b300147da4cb5800a3efa2cec0050b39068600281a0991b001466c4c67800a33c25f9c0051a6d2cfe0028b3e927f001449f4b75800a33ba1e1c0050785224e0028892856700141594297800a0a5a578c0051fa92ab60028d3a93ef001466e40cd800a0332018c00500612796002909c90c30ea40a747f589b22dd435147c7893e2e3c804848e8a732fac29c87c717d91f764b4828b1a5227f23e3c5730d4914e65a38beb114214e43e38bec8a7322845fa8b9517e62fb42c7849f0a72384464683a917e22bc44fb8291063a0bec10c87dd0d991f1e18a8d4b0a73127c29c85a68f8732d424747bf839212f41448f3b1cad1ef619f8f808f730c6c49247b3846609b42d447af863a185231cc6391b2d1e6632c81c704ee18e631c86a28f1711ac3bfc2e121691d9624990508e8f11d400a4727893e11dc55646a5893e169a0a5c14b1281005624f84b8800b005400282e31e611a2608092028c4b124c728406ba0e240742769076800b3b8c0028ea880d30c4c8c14005800a3b8c6a240059dc6279477185630d120054034806b18e20b7408080050eca46943bf420b9e1e38e41058f0a80d711dc03542db87520272035c06b00d2050215fc20b1ead047e188906a81830c6c4f5406f863a189484d406d82da1d2c0b540159dc60052010c3170495005600287270eca00540e487b909fe047c79882e11d52001439380150f3201b403487bd0ac2008415a806f1eb6083c1048e8c80df3cc4002811f00420a4c3c582b50f320c7c85887c68043047c00287270eca00540e487b90ab207143a3879900da01ac010831b05b615e43e3831f0fa61e2a010cf31023e0b8475480050e4e1e643de82fb0dae193436986370d9a196c2b08765002a07243dc8559018201b403580691eb60d9413e8275041e1a941048e491d1a05e415f806f0aaa10dc3d787c70042319a3d7c0051e5a1e2c1458e710f7d01be1528005097613c4751851d08321f1c4308f2d124a1e2a010c51d0f7d0056798811f0eca0b8475480050e4e005401084ff0c1a1ee2010c765000a3aa406087bd05f61b3487f91d90f160c3c73587ae802b3cc4002811f05c23aa43cc87651da6190c3dc8021002a0764036872704ee3f1c0378fe509fe1ef42768fea823f047c0028f3f0f861dfc3b28005002a00843d990d71e62162c002872700de01b403585090a0a1ee43de81c903de3f343fa8f489ef70a248134e63897a398a7b5d11f0235047e08f8f309e7f3f74798c6891e6201ac034847f02810d9e06b80d906cd29d653a8f6a9e6301ac03481411a8a11dc3444e95841e3a523ccc7991dc710bc3444e2985220a2c5284ddb9fbe162c7f440f38ab603cc2268fb489bb347426e4ced97c233b2675c513208d18e631c862a911708dc77148618106422a181c30f0605111e239845683bf111c2228030809b01340ef41858bce38a4273418185c215d46ed417f830205fc0bc81851ef50606430817703023cfa430cceb1e610bfe0c682ff16d9) (ReplayFast.packedGroup 6 0x5cc69789b68643369c08083171dd21b2461c815516bd011e02380151881011e00a8a8f002715947a18d83008e160c36686af19c212fc365864f21fe0a246d381c31e9e0ac4009843908761aea04bc10d204a025a0adc10d061e27c40ad8cb4822f0c8408b82ae802b15942c186cd21fe005426a853718122a7c3d18c0914b914de2b285830d9a43fc29b8a2b132a40f455945378aca12fc67690a689ab15fc17285650b061b3487f84d5181227b440944d5802a08a426a853719da34cc55945378aca02647a144d5860e20841fec3fd1382351453143fd8aca160c365864f0d9a43fc69983fd1a8a0c747e9890a87fb0ff481e8948802b15fc172855b0aca160c36690ff002a13542c287d30a6e204e14c87a38202295a29bc46b0aca160c366869b0d961adc29b89e9052211b42178a588b0b15fc1728015112a13562358565021a302422b8393028635241f689b2802b15fc172855b09aa11dc60487d30b0a3cfc00a88d28b0b15942c186cd0d361b2c29b8af70522211a26ac2290b0a237411485850aca160c36690ff1b06135442945858aca160c365864f0d9a43fc74b88131566325c19185851fa61e8a409c10d10252a7e23b85650b061b3434d8d490d6e0e4c3bb842f14fe11b454f4a5d9bca234a4f6c4770aca160c366869b1b062bdc1c98777085e3dc453f49e98aca160c366869b0d961adc29b829114b926ce630846d181d225646e86b710a520862b285830d9a12fc6c18af707261f3c21b8f2f14c1204e2b28af71b062a9c1c98d168c0716442bb82ff85fe1552184c4c51f290a6623b8ea908ad08a6301888f0c06204c14c83090aca160c36690ff0afe11dc2858229111a11041728821112a29ac81e89e8912b11b427f83bf20e20ec444c4309911e0c242b285830d9a13fc11484371ce22262114d0ff0a9a040411442998532180c44742999026180c14c4537897e135c7a38536887b12fc4d943098ab61f4c21e42998aca11dc14c810108ae0e4c6a48896853315942c186cd21fe08a66d3884882b70a6411490cb0612056a409c8950c0727b43018812936f0b9487946038aca26dc3014225844a28a618882228c0715642bf8c090ce229a45d181bd062e2cdc4f386031b3d26de2b2857f1aa640945148a68902727b4409857f204a26dc6048ba2936f1594409857f204a2e642c086cd0d3643fc4db4b99812e2e8c7d28b98812f0c5c0b980971ee611dc7044b9997322ea2812c47f20134094697816d02d612e40c9874b1b73006409248138aca040408691a514d108960868477102605b422b8d2f073a42e411249ed93da2e9a5cccf71172927b62b289ed213240246dc49ed973215942c0810d0afe0984366865b177e33ec0a28155167a0a4417a82191d8e27b267dc43f1a060eb25ccc5650b021b3434d8cfb17323dc45e54cfb99f6402684383930d3638046a98bca971f2c0c525860d12611ade2b285830d9a43fc6d38d330d96193c14482b10086160c36686af097e33846a481c30d8a03a41bd86b71a8110f6144843c80df3c540378fd3207a2e3a037c90f00de25327eec9a1207a28d27eac1c91e293f4e2b28f151eb6082489e4fcd898a07bc1d884f2821304440848b749e77140c1024ec7862e2c3e285867094af369c42a49b7936e25644f7903d14e126de6cb89019202245c0e389b68a43086428e91a08a3f29846a289be887b0a4452b4013808e338425f85650512369c0e18f4f05620dec074843d00250ece262851f076613ba0f9c4c50a4207ca4e5cb0f0c86272a74bc58f0d852a7e7b88a9e99bb1b3487f86cb1d2e3cea26acec70726135466e4ee3877e0e242284e338b263b8a6f1c3391bc5375e18990aa8a8f03446eb42ff8a8e0bfa0a9c02d02a530762148c1c81f30b2407c45958b2a094a677c5950092012c0b94b9181da2e42132c25904c90fee0309172832303641fd40fb832203ea140c313050130d606d8e32971f0c744f04af78b0e1b3487f869b097e33bc700442595ee0ffc064875708490bfe2a982ff171d2fde5fb846d18693f1e6e790869f7f043477445858a3a1612297c4730eee10fc29785ab072e0ffa762c1411d8a38f27dac1011a2d3e462b18565161d3b160a180ef0281184676288588047008c24743af8c220eba7c7c4a90ff1307e2b08c1e9f03156486d4189883606227b1c47b0eed307e2b1856516210b0e2b282c316a11ab6356824a8587307c4ff82c317392d862a186a48ce319c405942c384320a2484d831d0586197432d827b21ba194c33691ef16c20abc69683648b572bdc40642ff893e0bfc2d54f6181be093a6bbc6a51aed3d76322864f21a93d5e2368c2c9e7f0d5456c90629a8b08646fa47a39a0a1b2c84f87db0b0a106c19186d70c9a193c36690ff12421cd478a8d0f227a1e8c1b181791ec132361a78579182e3232271c55909c63512798c3172305015e029805702e50d3e1a790b088630e642184c6f9bde124c6374ea9a22e050a263c0b7199110c6263839d08613a864f28e9d996a15326c9c433085a2bba6a9c39b210d0b4616e833d02460b426a2c44b0aa9341e8ad80228d5b1ab41274cd7899632d260bc57906a23512430c59310c130262ad810d08ee088c22b83110fa60b140b941dd805e00740ee4ba1862a41d2212c3ad084a2bda5c6c13f02822d5e0258e9c96a7)) (q (ReplayFast.packedGroup 6 0x2cfa545c42f0a1d29762c2867d1209295e0528e9104123a9211fc23f1f5e43ea526cea31b2d217e148885e8377163c0dd87b293e70d046e84603887e2d8430149f1897e13144cf442b86820d0c21541b58b0a06d433e454d93ca15324f6c7a317e916a675f84e701162dd20f1c1e30b5119ce7e1902f1dae3de482f8673210927a61c28e1c93bf239c69588e8939f12f427849cb89261fe244cc41b1cf91bc64e588990de107ce0f99060939741e475d83cb20f526de8e58e4291330f341e38ebc912b05cc04e80b52221211e25e84ef100a136241fc83f162516862b585a11f4e1b9241fcae506562b4c59c4821900a3d9a409c39516051e8e1ca8c4a8ecf2d9c8c0831f06462b42378cec1079241fa364d17709191aee2c88326802b00546ee46b789ca143a340ce35041238da313c4cb09cd16162c2914923163a122c2d0131d2a3f3a1d2c059074915f61a08b3e802b15f410680148afb40c4675904a8a73411482183c91d3d14de6188c528a3f33041069029079240b226ec4dd1b2d13563d291388877032c8e243d38c3e0852088c39d0222345a1d9c8a51536236c4618e3f11a90a6644f888d112238fc44c42258af21a920d0c43f19f60e0424840979a6a068449f4043841e0fea005c00b008621c4037c06f0086002c58c894f160d01be0058b230087010c04b800b10c9010e04b804300de002c2bf8aff044a054c2ac842f037a02cc130c49f085a17643e3848b0a8a35da112caff03a31644798409780de002c02182250afe11dc0e888688087010c0058b030086002c037886d129e2c5a021c06f0016025c02186cd0d3638041c98b8f08ee1ddc22b810d10d1025e5c7857f08ee025c130856310cd09866a483930eee21a2081d1d915a901be005806f160221ac58a8d53021a098467d814502aa425c58685630b021b3432d886b16022ba45288ad715b623fc5938e97139d01be0058b0110d604345868563162a203468b846b0726360c58f40438b06158c4e58a4c8017002c1d983d310b215942c186cd21fe1b5c32686cb0c9e196c144920302020a64081857f00de010c45e406f8ab206f403743d3978a226c4a78bac87670ecc005810310b215942c186cd21fe1b5c32686cb0c9e196c03789f3207a25721d9c00b02060eca14cc2990206002c42c83d311d2190c41f43d387a60a242b292030202160c36690ff22523f743218a2487a715942c186cd21fe196c365864f0dae193403743b3860e238214cc00b17ae002c08189f30c862162081c00b020622f414c85650b061b3487f800b10b2369c08081031bca235a14cc10300162382081c10307a6002c1d985650b061b3487f87671dd2089414c43d3876615942c186cd0206002c87f87671dd215fc04b82998aca160c366865b028a3f640058b6302aa30ea081c1030016310c00583b30aca160c74b86cd0cb60c5c42c82990766002c2b2858318ee324c64e853916fd0ece00583b318122eb21d9c00b179d0a6614c8d3286f307046994367898a14743fe43218ab2352c184c42f01650b0e4c78379019905460a8816c85330704364415181ba3ef2009ca7b08da2a2a005c1510016004c14c84d5044a10bc427846d10950a665478f6f1502354c42941fb968e11b45ac415183f6004c00581510a1608a6450846d116507ee005815103f615942c186cd21fe369c080857f008507ee2b285830d9a43fc6d38101116e11ac40688d082a3159411485830d9a43fc6d38101001611ac009857f020640242ac81bd09fe15942c186cd0cb60544504868116b905462ac81bd051211ac67f850b086e39c4161846d18c5040e2bf8ec6802b3acc75c85131d35002e00a800b002613fc28585650b061b4c31b88bb104a07cc18440158206002c0098229002a15642bf842f0ce206f418b843a802b040c00580130aca160c36690ff0afe369c080902504521564269857f0ce206f418b85650b061b3487f8151002a40f44a141f3916622ec1d888a08207040c00588b682a300544eb41038206002c54741038026002c285822909a615fc3388311002a2d72005c01302060894285800b0aca160c3698637109613fc0a841d19afe379421f8777021e0e647508425211a1c9c27f857c82a3213c42b8fcd1035040e00588530016004c114857f1aa602cc3388e970622147a005c5650b061b3487f857f1b4e0404005804385ca0a62005c00b0aca08a42c180130a1613fc45388df098a33741c988c50aca160c369863703e6131469986cd21fe369c02182890d96193c313811707620ecc27983d303de0d9c37883fa801708a400984d3002a354c2bf867106222dbc0058b68802b34cc2b285830d9a43fc6d3804305121b2c327865b1a8a0c747ec8df51fa60abc07581a903a207ec081400b9aa615fc338831101663a5c27f85650b061b3487f8da70202098432d843f1a2e33ec1c981451a5e05447ec82e5169a04ec5a98071016e002c1028353076237644a5827713bd004e00a801306421356545846d14f610bc54743218aca160c36690ff0afe1adc6d38c410202011c81288b8808f3d5c5f74013802a011c42680131171011e00a832115220c840238015085e15942c186cd0d360ff221dc9bb1a8a296a1fecf7114f50c862bf80470aca08a42c186cd21fe369c0808d330382004c00a865b06420ff4812831102da) (ReplayFast.packedGroup 6 0xa54218410b8b2235fc21f893e821313fc02ec50b00b901be1cc839d1afe0a5c0a98b7512790176164858f037e3cc408581bf05fa017427387e90211017617e839d021606fc183806f059215e4088834f045e01742ac813f08d633fc2a785530fd2048a09fc2fd037e042c183806f059215e408885870d9a43fc5b78aa7143e46e44c44123821a0d3c2bc858f06a215542258123095a3b3c16582bb027d04460a98d7f02222dd42d4893d07320a5a17ec10b186e042c0df83070afe0b240378579094e17648728a8f09060d3c1178c4312e6443428a42c9859206fa087ccf10445042e0858c09037d042e087806f0af21a943e68c8c80ab042c02a410f821e06fa114c5630ac21f820dfc22905fa1fa40df862709ce132419941bf845201bc0df82fd050a1fa416b82fd0452048446842fd80de06fc112870719190b5e1ce8399089615e42c78559052e13842aa4123816a048c70a813c859f15642aa8cd708a50a161a490b0837f06fc142850b114e11b446241fd98ca304a0dfc28508d607f411481bf0242236a0dfc06f04520b5c38d81bf11b507f603791db0da618dc114850b050a11ac0fe8d8d02421ddc0dfc5591a3616441ce8399037d0a1614288e5050a08a428582cf05ae0ae42c086d30c6e23dc1d98399084a3792167c229059e0b5e273854f11390b3e15c85810da618dc28581fd04520e641ce85931cd615640378d7f037f055c5ba8031222e06fa142c2850572160436986370a160b3a142c229050a0ae42c086d30c6e142c2ac87d303fa0a6623b8120850b017415c85810da618dc114850b0532370c14284cb09920b5c17e833391a20c8665a8d1685fb1604366865b073a2dd44688853071e055c0a285bf11010b5e26484cb0a9e370c74e42858a160ae42c086d30c6e0a14167c8a711c2237c71f88c482af055c0d0428589ce08a4285911707320e746e184771d421774735805d063208a423b85dd00de0ae42c086d30c6e15640df81fd8766235a0dfc29308ee10fc0d0893d05fa06fc0fe82cf050a050214cc2b90532226a114c06f04520b4e16988b6845322dc15c822900ba156416b85830d96427c3e9846b06660cec190850b03f50cee2858ba28667142c5fb4321801e440a16bc2b90b021b4c31b850b117a22ec46088a11c7e22ca114c8b7045201bc169c225116908a6285822900ba0b4c2ac831b116a27d468d831905f2123c24985bb11810b4e169822989ce153c2648ed504520cca169c05d00de15644fa82b904520c842c086d30c6e22d468d831905260ccc2a282d303ca22f446082d711750cce4f288c086433f6c88b806f027a050c160858510490b761d8819d814a295c74041098a9e042422a405d8a1601bc34a805c824316ac40687770702109202ec57f016601bc118805d00de04840ce846b098e3c742d588d0833b0b740ce412180de04840c2c31522ad04862bf805d21ca01bc02e84c708d60b7425c8b8d084232ec0908af7071e06147548ebe859315fc059405d89fe15fc2e1806f00ba08c616e9160833b2de41b9847707220c34210819d15ee2e4c3bb405d80de1a5402e8f1d00de2de442f87bb033a32c43fc88d0833b11dc1c885ab23e501762bf806f00ba217c18a836b01650176037805d0626092c16e819d1eca06e6199825e80bb15fc037885f0f760674118805d090617cc33e883680bb15fc19082c90ab2139c2a490c50ab201bc16484e70aa2150c2a4854f10be06e409082c909ce15242a185590a9e01bc2a8885f0372132c2638231099212745f3833b0be610cc4a2805d025629724a2c07d002e364a02ec05d0e0600c2263c30d1db10b262bf82c906430c5419042c9a29a0b24189824b15d2131a24ec2dd06e10b267ed806f0866385424e840103560b74869855906e204ec16482cd09c227a224ece151fb601bc2ac82dd1a360c342c890d316f20dc409d815906760b241668bc9002e2bbc20e849c90bf0b7403745c3862a2c3a141c559218e043e2bf8a9e80df043c037831505050af6368822e850715fc58741b58aca160c366865b137e217c530410f821e219427f810f033a080c0058559036a133c29d8825117643140f785c2836b06d414184ff021e450441282bd106d0a0e087850b002506d6087819d036a0a0c27f91410b021b2c32786d30c6e002c41288bd11760d9c1408b4506360ce489e81ef18a10a0e27f810f2282160436690ff15b620920dac84d021f002c0da810f1cce23420dac1b5021e214c41d82830aca21aa141c58322020a0a15ed1bb20790a0e81e886a836b20ac087c50b0016156408783132306346c2a4828309ce00241258a1d04da332415e410f89fe11dc21981b51c2a01f40878456836b002c2ac8e1918e20e4421085d9020211dc2d585f3183e251458981b51ada21f42368b4a836b36c40da89d8962715640058e19072211dc21085d90b5621424a2c91d1ada2512586cff31d6a083c8244af7897246d41b84ad38b061b3487f8ad295d3156470c4729907e1ca41d883ae95cb3fb480a820920812b6e4268837207a219256ac1c51a652b4e4348da710a1131e26784c704652a7e28580b293cb3414365909f116a22f445d9145091522568ed86cb05e3234c44188b905e221b2029c16d02e6014c44a44e389c6345a1a8c555037e27921a3c351068d12b686484ad017e))) (q (q (ReplayFast.packedGroup 6 0x16ec8518f5b02fa125413182d4853321fc14c8880876701541b5821b113e226c43b855f06ba352210dc88f0c1a190c45e88c110f61bf4380855f1cda0c7c7f3821b0b76428c7ad817d11310dae42688530532214217fc55b10fe220421f8b6105fd0d761c9839506ba23944688fb524090d76145835d114a2a6c344844686bb10fc3bb8d171b5e11ac0808a4511450cf6274850e867701540054333852624f2182c3950cc10bf67398d1685e70e545f842918b1e3c2a0e9c29103a506d606284d08313018c5c8415b862e34ea0a8c2690311025e1e48dea80ab025c0ad87bd0212025c0ad857f00aa36a477a8e5d06860d0459f8123885615dc287405582460154178810902b6048c02a8f9102a1015604b810902b6048c72e831b060e0c542c782fd0aee0bcc0da860d12e6156c21f8f8500aa1f3a0dac30703690bce18383151f22265455982f3028a43ac11742fd8212056c09182fd060a33b42664305860e0c540dac85914a22a3c0da814521d50bf660f810902b6048c72e831b060e2acc1798145062a43ac62042f38b061b344f18b7a85e30c144c44151860e31045548b7b02a22f846cf42b59aea15fc219842d085e0f0c769415b8246056c15a812310a50ad6306882a851f0a24145892a8247365404b812313e63744708834313ed0a06217801282b7042446e8109012e048c2bb86a511a5048e084857f1515025e0ad81090246025c64b860d133909b66a481718d9a1b2c1c9872e812f0a3c1408097062605c48b08b45030a334c136835d19ee2442147c281012e35d40b88b450602375c216889282470a0404b81090afe05c41478ef502461b0c2a585410a9218a477984fd130e143a091c123056a0a0404b8ef502b60a3c0b882171b52476c366865b21fe06145a2831b04da10ec1ae8aef0e76250c56881c90b8e0fbc1f991051d25048e04b8281051e38cc0918c36856b0ad404b8171042e056c140828f23b61b3432d8109168a0c6c39d8b7a856b0a0404b828f0212048c63a4281812e0a040ad82f1056a399c182882a85e30a0408488dc85030a0404b42b58c1a2092140c4cf1b522d14219842d0136224c00d828082b70ad455d82f1056a042404b88591582056c1118a9885e30ad442e415b898e34c46a48393072a2a645448daf1ec6111c2a9844102b50ad604b82b523b61b3434d86d306262164178873d0a3a2a4c28383fc851f05c4189828f1cba09b419e842d05850bc68ed86cd0d361b4c1898e670e7a14747b88a7f0a0e2aaa15ac1091566042415a855b1c32088c42a42b582122a42147c31302e22d148b0831b19a633dc1474097812e0ad417886430c1a244a178c2b515760ad404b84ad037e0ad442e42bb9b2e216215ac097056a0aec17885e912120bcc17885e923b61b3434d881f0392365c71989e085e70bc417e882a85e317a48ed86cd0d36183421789031ee2243a15dc2b5012e0aec178816d123d0bc604b82b523b61b3434d82f3085e0bc448c42f382da0aee4df91db0d9a1a6c15d8fc705e226e215dc2bb11f50bc67b88858856b025c08482b50bd224142f483b2856b26ec247816da3b61b3434d868f10b102a61b58824812f042404b8c97012e042405481bf189902a608488ed012f0bc408491db0d9a43fc199816d01520cec04b82b508f2265215ac109037e0cea04bc16d01520cec3ba855b23b61b3432d8aa9087e26d45318591062a39741b9885902a60c6c15a8219012e0bcc0a28eac8677476c36690ff067625d2054c16d0af6476c36690ff105a21548dc80a9110505b64e0883d0af6476c366865b21fe0c5405489dd23de04040b681450f723972054c0a91a450cce1788109066611dc084843123b61b3487f81bf132a2acc23cd1b91c662dea23bc1090666476c365909f0d9a1abc87f882d10aa41648dc828711060c344ef4431a3b61b3487f810912ea22e419dcc39136a2d7c8dc8a908667282c1998a2b1f8e20f2199ca3313fa28d48ed86d30c6e157c71f8a1682a30c54235810d02a22e82178c2f1021211dc218833306762422218c10905e211dc2188a310c8634c423c8858886304241788431093a11dc8ed86cd0d36372c1c985e90d662a048438852893b0424178847719da13344df4477932a153c8ed86cd21fe33b45598f15163d10c6178810908620ccc8ed89750d9a241478b891e8863042411782f1886204242a88333037e476c24e84770d9a1b2c1c9869b05e2026426f4551891e25ea28acdab22c9123e4ba89050bd2246a218c4310aa214540df85a9091e3c5c42e448f8d9a123a2d4c1bf1085154621881090a9f2b045968ad5147114562188109189a12b650986431531123e2c186431a6110c621881bf091e476c366869b021212b46e5839308ed132673d83c91fe111de2af84770eee115c0808ad2895b127444a448f837e042415d848e893b0e44312911c891f06fc41e44318212476c366869b0862123c2f4842f0d6629ea247d1db0d9a43fc581903d152110c650583b38c1a26ea1b5c60d10990cee2f4891e8667244c4d28643125101565e9805507450c163068aa685fb183442942cba22e0b2609984568577183441941bf821a3dd40df8c708247055478c8123092614fc2dd831b060908be620860d151d06fe06e8133032d04fe14d8f1282470c5468d41118ab216446bf843f0eee) (ReplayFast.packedGroup 6 0x407c80a8f871eb212dc1548e991a5e259424282cd0f5604ac1a48cbb1c5a08ac0f080911bba399448745bb9eaa1962117c22f0b762e9c4b98235116e0c1c6218b5d081e2a3a11fc3110526055408f90cb0636085c11f45bb8b762a3a35dcddf0cb116ee45b8c370b223e04620822f039a08d445b830718863f145ae422f845e282461b8591116e346462287010d9a43fc2dd8b5d151e16dc8ec45bb986e22dc4da81231602310408481c11a662a3a117c8b70d76311461b86fd045e1e4c08f8c47063616ec2498f18845f2d7435d8701045e1b32380cc450b06158c615422fa1fe311454791d90382042411746fd8d76002c62246ef8c1a251a364c575220d1aee50488b71a32164461b46b998de2e0a296c52d00111a960bd8330837f23c40df8c9884f311ac43041bf958a09e4643831b0d722e2c0df8bdf13d6047c2a98b2f1eda0c8c6564279990e1a9435c8b8b0622164c8c18ca31a161aec6568279189e3c1437242798d722e2c6438c4f04f21ce235dc6b91716321c62b8c4e8d731a9451e8ac5037e2f7c4d4840f19511a964788317189e17346434327864e16620dfcc87037e399c62741bf91e232640df8c4e8d1f0c54267805712c11a2606b91428cef3e04287466789ca0e7a315c2bf0b09189622c86248c5315e40054625878e2cec33d85fd08e1051e21087c0825304a40a3461980ae0762094c60702523ee44e24607934604a451b46038b1e164c03e80b90eb61aea2eec1c10211176616f87ba8ba715ac156916f21e1137613b81c50db50b9e0f7903d04ee1dc20f4ca7d03d22e5c26e82e70d2a2bca173c2e717fe07a45cb837900a916de0e0805489e30cac2fc41e989e230042c781e913f22fa436188a283d32ff40f48b4912c6103e13b840e83d307a45fc8559037a228a278c59b09bb07a45fc82e70166228a173c1e90a122fe210ec31f1a3e3f9c7368643214616ec7ad80db02fa098c3a341e983d207244b141e983d22d242db8bfb097a1fd20f4c2e70b6e134c2148c011c362fec25e8bfd0a3a258c0e484d9149a137442386990d46085c56686170c4619dc333836709e246a42e98af303da07a4691821d172e09dc50a8caf0429170e14983028b6f258c53e84ff17f22ff425f81c9085230046ad850517fd103e0e2862b081e46e22d8ce791fca0f2c7f4435986b2299a08cc0e5023116ae2c2882e8b53178c88b84e68ad3002c19245519842309c28e8c2484cb096410486ee834f069c104826504b207d20fbc1a704ca08240fb42af855e245c53881c513dd0bc65058f45152106e62a4857b021a30240dc8e7518120bc20dcc1b908d6203417841b98a9e134c0dc8ced049e3a0c3528f408373216430681b88a9f13345f545498246002a1a0c34117d90fae2de85930622460c02b83ea8a83181c25a44fd9f6e0ff2268c10d0b5d132e05b80b506a513265fb8c54898f14242144011a2ce19d42318417002235ea24ec44921790afe15f849d098e082452b845d1c91131e740845d1c8d1276052820f041a457215fc49d08ba3d3415f8e4a89831864496423f84ee08fa256d0c91c89127652b8fe4891f09bc87044799dfe388c1e48efc88ef3c8471d83c91e3d111e3d285a6887713247f74431a3760a8a215d019082e407a13cc49304f10ff626581d509cd0ece2b48f530dce38fa1b5c43f0b22156c7af904e859f10fc3bb83f907320a5c16743418392071c4dc424f92d23eb40e389bc837321640e6890e835f093c12981af037109e613c85a285ff11d487c42b1887e1b22157c4d3120108be117897283d743fc32d814a812f025c6fb41e7805e39320a5d1ef156e2492091c1c30afe134c0a5805505fa35c472e822d06820d0c0918b3f207e06bc3d9414b8386134c0a5855b00aa0bf43098e671c32397424c8fbe8297070c02a8e5d03820c6c0a58c470abe476c85185bb0d9a1b2c20d869b21fe193c6cb899910b22c1c144913d1d263cf485384df05620abc0f581e7008a0394260852b0d721f542db414b86ba070c72e80550382134c18a825100ae25842178095085a224c0a582ff06d61b348ff8b0886d71a6c87f8d9716663c5442c42ffa3b61b3434d90ff05fe47641fe885886bb134c17e433b8c86275a17fc55f1f462d8a17ec1db00a90b562bf850e84db09b42c142d38b622cca10dc80f1fae1a620e1c1c302e2070426641c38386217442688530ab605c40e08f3d10ae180c42841c38abe05c40e091db214e1b3425f869b21fe216443884df1d260e4c08088bd1a2e235a0b8c171021223740b8810904360cec45c88d3044a23a447691db03861b2c84f87651172234c21f85910ab61c347a988e7052a3b3474e42999a5a0aba10dc055021205c444b41c38d96427c366865b10aa220c2df9103028a3d2c469417182e20cec142833b02e20a4c05481c304360a6446b8a9b1a910a66006842b11ee23bc8ed857b0d9a3df449e421b8c860e4c1ca8ec3107220ec354883483872174429885123b610fc366869b0386003426b8857097615ec49e41c387260e546d7884a82e30cec1b581c30b1e15e410d82ff02e22344470812108d6161c6dd86cd02021a6c17e4171844a2a6c46b85831a9212fc0b8421b83860b4c19d41c386d6015410d83b30c8613340e1829906ba0b54215cef11a910b5647b87110abe39b418f8fe71196)) (q (ReplayFast.packedGroup 6 0x36246c5803500da3a2c1f8901f00823bb4024809d075214ea036c03501ae01b42e785fb083a001403a83ef086901d625b819b02fa407a036c0d700223c4401b807100ea01dc6f08381216612241d38e64806b00447888f8701ce05dc10f80351d16035c35e8f86806b3e1c008800507e2407c01a8eed009201b404d40c980223c44073901d0192350474580f181d6405a077c0111e22039c0bb8601029103ae1c0804f07d23532064c0111e22035c3b08697203e405c56590190796045202dc5f1203101067cf8081082e019c0088f11000a05f40699143033609543048c671aaa062c7ac846301c500d60088f1101ce060c7cf821f1f61007e59d85ed1a8100460089019083e016c86180112032007c01a804107121144089405b885e0322028c03b03f1004600f9017006a407402083c700a2114407a80eb1eb21174666868d0cea459c0088acd0236407c02d901a81d7014400f80350eee405c80e83c7008200147348f9f1f0e049c745803b01ae01dc2e785fb1f6205a2028c01f202e01040028ac31dda03dc002804115863bb41d58035203a03ac7ac845d00a210ac7cf80ef0dbe3e1a077c8751f6103ae01a901d003e405c1e38041024e3a2c65785c90cea2cec80f8aa5074501460208035203a007c80b83c708ba221c33d90c10bfa046c2388f8702e203c42f3401f806a40740208005197e40640338fb71dda020400f901b082201440a08e8b195e034407c85c90b9e116422e85fb203e3d6421081931f3e26dc7d88f8701161d5c066834504aa1a9480a4051997e406401a901d0796033a00fccbf203200d480e91171d160f2c88b8e8b00823edc7768cbf203232bc2e785fb0bfa00d480e8041199a11bc7ac845901de407c00f82cd1f0d00d601a805101d6190480b40eb81d63bb407b803500a21792075c00500822b0a01ac051008200d480b844f1fb500d60648f9f096e407c09a8e8b01ae40641e4803b00ee00d42e4405188fe0322020cd8b1b120104776800500a20b6a067d1171d1501060758f8702ca3e7c0b18e8b0082405c6c5812b203a113c1f280ce825703440028cbf20320f2c65785cb0b9e46bc2fd819b0ec205ec80f9015084216748068547201d03ae7cf81631d16010480b80591f6218248ea8d55195e0f14075901d0796406425784ff1f5103ae064844f096e0e8480f812b06fe3d6480c80eb1af5058e02090170283001409a83e9024e0502067d183073d02be810825d201d010602080d31f3d01060678f5900823e7c0bc85db015e403a067c163019e3d6415b822b07473e1c1e68caf0b9e17ec166cfb11f3d0ade0678f591f3e102480d81271d163bac80f81e1890e1002067c0cf08ba406406484092036077621785e4819f077433d80cf20321024211901a83bb17ec3958f9e819f0ddc1e383b508324082064c0cf01920f140ee8eed07e63a2c80780af056d077616680cf83c2033c0898ed482c704ac80e40cf82c63bb40f080cf03ba058c77682cd9b12362c34f41dd81de38aa0b1c1dd01ee405a067d01b01920f140028f5907de0f7c1f9901d20323a2c22e8163019e05a20b1c1dd202e00ec06483c508123bb40b18f9f1f0e3dac0fc41dd87ce03220b4cac31dd903260b48005019204d40ee81e1022604ac7ac86dd203237840f484631c8a407a0b4c2cd1b160e8c0b486c08747077480b8eed000a10242e3850318ce406a166c0c903c2120a11cc2891eba369a064d01d03c243941d1901f0afe40740ee9017000a18942829019077e0f042c6801d019215d403e8e4283bb001402c823920320b3480e83b7203e11640ee43b7859a078480e90e5074742d4658833183262e32166c1e109060aa6284839e83bb07a41e581dc8473078402c86c6828338540a0422b824e3a2a0f0c1e1202e08ac80d8005021a2b0c2048eec8457001420e84350fee07842358777080107861f3800507b24064227901d00b236246c585c70a063914633901f203611642cc874b1dda03e40eec07d1d1503e61e580cf876e32ba057c235047208f480683eb1f91024e89f85b2800b0014810405b803e3e1a01ac01102563d62002c0e11d16037c7768035019e001402d8de100ee016c80c84190126407c807825d01c23a2c03080df1dda02047cf80cf0b9202bc19881771f0d016e02d901d000a405c06f8eed07ba03e2049cf9f02fa037c77680e11d16106c807805b203a001480b80610d0647541f780931bc203e62f280f78812406a049ccaf1d15016e06780e101be3bb47cf8005202e3a2c01a83cd03f2016c2e591af201e02dc2a38093201a08d467240af8b9646bc2e48005202e403c12e80e11d16018406f8eed01023e7c06780af186a0cc480a81791eb2102480d84871f76151c180900c815f106420a901920da406a02dc5cb235e02bc8074005a01e09740708e8b00c2037c776803501023e7c0678d891b1632fc80c841900b640741e581f90b92172c61a8331235e40540be817702f2407c7c38f59000a02be0578fc8800b03840a180f701c202d405885f501f20b345f98385036642f400284850891016e65f90190832403c12e80e11d16018406f8eed01023e7c06783e503c21b3c8d7822b00b613941d181dd046a1784788844f0ccd08ae0408e8b006a39941fd41e19f3e037c776900f01c202d405b8d891b1605f40bd817702f2) (ReplayFast.packedGroup 6 0xf0c82a8ec88027142400984ff037e142c05f803501a623d445788f9119a38fc35386af1bde22fc1fa89cb076502fe04f80bd8a122a7a04fc03502a615640e881bd04c1004e2ac80351a36004c18a800b044a004c2bf8308802704242ac80351a36027c05e84ff002607540eb83130016089446091db0d9a1b2c38188bb0d5e427c0ef86b8802713fc05e809f006a004c0058225017e12e423580cf0abe158447940cf821213fc0e085810d9a18cc4608825106e223c45d82770486102c72f40bf806a004c005822509fe02f404f84930572033c2c140138a1613fc05e809f021207042bf8559006a386405f8493093e0ae406881fb002643f426440d18b02033e36588c11176427c5c140bf806a156470c81090806383476a8fc10a8a02f427f809f09721f0c2d3846b05722de42c086d30c6e2094460886506ce22ea05ec035087e2274057c4e50211027e01a88bd0e4e00d445e843f0212070427f84e50572114422a846b0202184201ac035013e22d201ac509153e163c05784ff0a1210bc01a86770c52169a05dc51d06ce1b9c74740af813e142461e409f872200d625b8509015e129454f8195013e2d1427f8193016a031c285803509262364084800b1c2e13940ae8d5f0ce6384c2288bf6815f47cc05d809f0a12163c2ac80ef0b3243142b4409f8a1202bc04f8559178e26445138aaf1916103c5bb81bd11b102be284809f09fe06fc01a89910ab238645578c8b098a2ddc1978a26813f45e42bf80bf153e0d5c04f81090a1605742969183017a002c05d842d23e60c64063818f19ca02ba05fc0bd001602ec07740bd89fe042405d85591c3216f406784a3094a10cc6f180cd0d2a09c201ac035017702fc05d84b509fe163c00b80270a1615642848599017a07040ec8df3062e1fcc11485830d9a43fc3b791d90df102f605e8027040200a405f90c30162005c03e810910221f8c3a082dd0f8900d68bc8559086613fc21680351c3203d403480f1021216f406880cf8a1604242f184e522f210b407a80690ab238640e084ff01ce142433b84b7236a355c0638d5f05a220a406788a50de203dc43388cf065621f207ac58f236a0022078c509006a142c27f867711b1034625280ef1bc609c44fb4035896e10b427f85090866142c8bc803505ca002c0df80d10b3612941b480f1000a13b48228fb320de2f1c1b09061155a40e428989ad03de0b4a078c4ff0406006c03e89b681a3142401a82e5085a142c06884b481cf039c70683be81a312dc19840358a1212dc21684ff0866142c8bc84930ab203bc05980d10fa612d406381950326002419380f1006a03d470991b70d2209342728451116903de23683b10a3e3b4207acd5f040213f412640358a16156401a815d049903c61b48d3f0466091400d81090dc206fc2a880f101ea1612068c0ef085a0ca421985090a1603bc05984b7085a13fc2498559019a051c0c78193064e0da418c830b01a238c46729117021216ac0df855101e203d615f8c5c81e326b44d883b3130903be252834f13ed039e1df84af01cd03ae2b3905a81cf0e2c27340d38ace15b463940d1840a359c18540cf910a215c87e88f2819320bc036819c815f0d1418540a7807e245447e81cd126d02762cb853f219501de186875a80eb07bc002406d919a0ec4457405b8b1e01a2028c33f168901261e684af1fc5007e4cd8bd1193628bc5c0840f157100160028f9e80230c0412f4005800a036c8074005800a00447ac812f009100460088f1100b6405c0228d2c800b407400f901b010e016c80b8005082605f405780511d1636246c5840900e9016e88b80499d16018400f901b000a104c0be8087015e1a22002c01f2036001420a9020800b4084002901502f6007c80d808700223c441348077202e0274776803d01a601240678061014d012603b90170092407480f83c500da3a2c1e5805a80db027477680111e22034c03b9017000a4054134817b203e007c80d80871596406403386cf235e178c03685e0814f448c0fc409d80ee405c6c48d8b058a0ea47db4077800a4054134817b0092407400f901b010e00441c980511d1601dc033901908123bb404e845707c21eb204ec3c50c3901de00f901b010e012480e8005202a05ec13480511d1601dc06986bf1dd901de00f901b02f609a4667860502c2403a028c061079a035c8918050800b012400881432042407c0ca800508422ab400f901b201a144c0088f111b12362c80785e31f9206a43168075806a3bb202dc77d2031012680f83ef000a290a020c819095500d629d83a901b9007e7cf801f1c9e00d200fc01100b63bb403a8049003e029c80b83db0081007e03b901f203a406403a80111e2202747c380e7003e03c203ac077203e0fd4745807501ae3e7a053cf9f00223c4404e8f8701ce35042f780ee813b078480f841d203a3e7c1ff837507020e1c80b9019078e1164053405b9f3e016c80f807780ee07847c340779f3e004478880e702ee03bc2f7821f0191016e1fa807700224074069817d033603ac3049017233a2cec02d40779d16034403ad01b00223c447458037000a107403a8435078a01dc2e4867513ea407480b8b3b0846406203ac41d1d16423c80e80111e2200dc80b83cd00ee172433a8b3b03ba4062036cfc9047a403a020c3810492434201ad019000a)))) (q (q (q (ReplayFast.packedGroup 6 0x164018c0af181200c202cc0af085e30a2018c0590062041c2b185830d9a1a6c0b788d6820f0164427860d104d016601888c3006211b4452850b11a500c60188059115a11b446540598062016425f810701de356a083c0af017e11ac2bf84c9101a1ddc08083931b2238bc6a44059806202bc05f8059002600842368c6a80b311ac0188059101a040421f81070016476c36686cb21fe1abc84f86b9021604440e9410b821600842368c68821704240e082a310ad041e23580af006201643bb843f101a041c1c889f5092612842488e89193d01660578013008d00c605780bf0b2211ac018856303a2156c6bf880d087e1ddc090810100b20e4c1cb839b02e2055c66c85430216070c6a481d390aa05c40e08d9a838705c40e08859099a23a2085c8ed03863524085800d1955074605781d1002622e20e8c0af017e0742018c0af017e11ac01881b3185a07460b888bd1182070479241b3802602ba018c5910ab635fc406843f0eee048402c8393072e0e6c0b88157006233640d9855d118e070c6a4810b001a31b2057c0af11a202bc117846b0b2235fc406877702020e4c0e881fd01a23dec84b8d911366042416781c10aba10c20e8c22f0eee0e4c21f880d1afe16442ad839707360484470817102ae237466c855d1a9102be117846b05ee08bc23581d103fa043422b83931536352405789b283a308bc6a9908718ee2a6c1c98d4918e906a68f780d2833710fc68b8d81092106561058681041e0834784418f851246ac19191350412174a0c5d1d901a5060e2b28cf282ef12f47ea81c91b5905be0778d9682db09dc0e386ba82d316ec87d416585be0eea0b0c15503421dda01ec17b02c100de01b803c823b1fa41174043823a074a01cc0390085058e2c884e282bb04e4165410b8ab6042a0acc3170585045e2b8811682a7373c26841498902175425c89b707e61b845c6801919e9051e1718f74826b12b42d3409f92ce208c09a896f013e10a209ac919028e250441181150baa1fb4240892f09260cac0a48153062a0c5c4a889032356073409a41538fda12042ea816f0c3a1b044db85b9096105264978147128204540a28d2f22e22e3432482e30dd21f6c4a841479046340408a41438a12008209ac013004104564118919026a070408a896c826b25ac4b68109085200844b784bf0abe476c6a486cd0d960e4c6b1855b12321cbc0de8940822b1334010801312cd00865f788a90042283c5a740219506307408a8b9b063e04d460d855f21fa39b47ad81c1042e08dc454802113f904d660e811517360c7c3ee88a9062e050a08ac115062604d40a1c6c10b22301209ac1351835045660e89fd022a27f40a18af91832307473b91910cb9050e5f782ff181d04d660e8a830b6e43f208acc1b231a43f203fd0cd164901a627f81150a122c940df899b03de04d40a1807f00d1050e28481151cba238a08ac4ff022a15840688b4506360a0c435826b1ad244f20a0cd9f01a504560688b2106f20422068c1271572046c068814102460452068c143024e046c0a480d1028d05260938ab90236048c0a3c50b1565050e0938ab90282046c0918ab3028e03e40a18b44828f049c08d80f9062619c20a1c11b024e2ae40a0805501f22ad448f83130d260c6c52881271572046c10b814306722aec72988588287034c71482ef0bf1050607c82310235049e48f850d150214140938ab4826b3d941378004824f1424093412f863617e208dc22f02362ad408a812f1572046c55a81b910a504be08d8505156904ae28e8858823704ac55c800b01f213a4095811b1572424436686af157629bc42c84c50a3a145c82b90a3042e034c18d85c2825714345408509123e049e5598a9d097a37fc34c86171f3a08bc0c08a50823708bc07c8e9710a5045627f8ab281f303e455a81150a0a2ae207cc1151572142442c8ab301f2046c06940f9937e086426981151572247c67686590f32293434c8a6f0a3a193c55d80f90d2a294208ac853024e2ad408a812b0b1e049c55a8561137e160c36b864d1f0229bc00590b1063643ec48f412b90a615fc0938ab5153e045608a8ab2824f13fc559854909fe2acc4df891f19da049c34a8dd114de0d2413b80d30c722162093c4ff123e26fc559816d1575046e183885281a31a5442c84bf1572034455d411599da3cf2089c7771d56345a07cd1270bf1034e06980f90a162dea07cc0d30a1a2e043778a6081df07040b840d3845e03bc0898b810bba044c5c0811501de017406988811d2e044c05980ee81a729840898b81169a251c07c80d3022a2df44ed8403023609dc59e80d316f2061434a815905622dba08dc5610b021b3487f89db20b214d429982a30d961a2c369863724120a943c78211042a07b40398b690762119c27784690836061c2da411589fe03ba069c113170203e40778ad70aca160436690ff01a60422089c50901dd03e607780f90a122e0207ccb4d08da2da207ac1c904ee3c5c1e940ef81de2e0407a80f7830208ba07acb4d16f6298456b894701e30e540e486851fa903be53086ef16f5039e327869881a7070478a8a60808b43fc7ea403d807a011471240d18b6e356a067ca95100a463a05fc49f0972127c708842f090200d628780138ab200d468d85090026127c6c38b61044a10b421985a90f8e16b469782f9031a) (ReplayFast.packedGroup 6 0x293c555891d0bf2297a097c5c7094a44e2082ce452271028e1ca8d43101e3212040c0910102028c214850d0a0e2abc64081bf13223b6c3518647187a31e4645847b0ab62abc4c881c923b22ddc3f987d3144e0d2c55785450af211442298b1b0726040414482a08147142c2638c0a8103028c082812f00b6041427f8c070ac229fc2bf89fb0b06045436681c521fe34cc8ec8af501022d2a097c0a30a160416082842911a21ef4091898b162e47fc55482890d9a1b2c87f864f20b22884283822d168a31f40978b70820b004c21784288197004c46940a38206041405180cb024f2aa40098aa68197028c0658b7100262dba065c42f0146032c0e0810918e9032e06591d88147028c52f8643099a27640e081711d2e2d6a051c13f024e190c26681c102e2028c74b822e827f049c3218a9b0b061b3487f91d9038205c400580a30af20d3c60b898f08862bc2093c4d31536160c3668a8d10a21a6c74b81b918b1041621480131805040e142800a81ff3c5408140a3944a12fc5038a9b04d902460518c8f0122143460640a381462ac2065ca9b2375028e06580a31905032e75384cc8123264c0488c8f0196320c3068ab0819702441e280b311b5030e0f780450392084a048c99301222c740518c8318be14146448f9d0d4e011455840a3802631ea048c5d518f5021e3c3809104763f7a026c16f009902162bc857704060dbc0158e88810705040684081861a1e02008cca7017e3252006c3eb1af100265aa89d3173d000e04080cb0d9a1f540088081000600241af800b0106021434d865b010e0e4c00684d70e1e12ec299857b05ea1fbc1998794810f028c44e80868147020421f87ee810f1fec040c0110006020467040118022201c00987fa8023000c00880818d6201468fd80c48023000c004835f00160044028870f0af6020c043808509fe202c8ed86cd0a32196c25d8d110f221fac149893d0fa10146043808501010046001800906be002c043808501961b3432d86af00221c3c028834901460206262851880a3000c004835f2162002a008c0cb0d9a196c001800906be002c6e8834909fe04fa004c00300120204008812701fd004600180510012004409180c323b61a5440b40518102000c00881050012004400191db024e014434a877a824f000c00491db0102004434a880a80a307240e680030012476c008874300a21c82040c0090102000a082c123001203fe3c285650b06000a040c4ff05f61c3a004c0110d9a03fc0828633010202140938e6702c21dcc3aa80090481058635786330102021467087590e9e1a7412041278d5e196c3e88ce1024e000c09189b50e25041636680030fd6048c08281c10d5e196c34d8ce10576028c78b8dc10eb104fe3b98cf90f21049e3c68cf90ed5041602a800281ff2ba407f801301a503fe00986cd0cb633e406840a390b233e43ca4011802203fc3d080a30ec503fe0e08109000500463d380c30f42032c366865b0022000c37d857f06222c3a065c003018b00c42c340c39b2e347467040a383921c92004c1c50e69000e00186f50006002409380130de5002600480030e09002600480030e3202fc3844009814600240018087010a1c4c061865f0c76338428d81d30e15030e00181d70106021437b8d110df5028e18780090006031436040098e2a000e0018009014618c430d801303a1028e00180a30eba00240eb87a90102004c4048dfb0e7d028e00187d700061fc42c883251cd500263ff800383ae000c0048307010a020c051800901021e7c40080d30ea2344432f84050a1233b412040a3a272030c05180090ae6155c0418085019603fc1708f8881ff163c09f915a819715cc0f140c381463a6489c40a38146030c0c6822f020a469a061c0090ae6020c04380850185028e00485730106021c04280a30187078c7c540a39a7a03fc8d3822e80231e2467c87628007000c004cd190bbe030c2c8859319ce0044119800901964702001c1d7085e000c3b187450102004c3b985050e1e12f450a8722800712040ee80030146004c0418081073e1d243e887b10f9607341ca81551f0606c477040a38146004c0b08d370fd505862698d37010202143a786350cc61ed4359872c814705843a640038146000c04185d504461e3467c828b0cba437432987830f3a1f242b8831d206a0a646d341dd8622088c3a4878d0106021472081cd038a004c39a41d7824e075c0ecc48100ed031606285de83af1c5440a877903ae3974093831503b2202467086b50c9233e43cb8593066e0cd4862853f05650766009812683af1d7440a8779024e075c009880883af0204042871e824f049c3f341d580ee11f411741d38a021c3a0e8c80919c22052093c7ff0e12049c0e887510106021418380d31c82071439841d18b2234620e1c64301a106de27681f683670d0c2be41a9835203420b7c67f04a5055e14e80d08243036412c90cf04c904460c5811a809f115c0278e568217145478d4107840e06dc137830280ef0b8c03b40af99de180a03bc58d0a8a01dc0a480ae80ef43e485a80771d8a0dc203bc373197201dc1b840af88a208ba02cc0550026076a023cd71191900c60578031050202bc018857f020e01642af81b3015e00c421780471a9218346b14107885e14da02cc1b3006202bc02c80bf189a2a64306897a80b3)) (q (ReplayFast.packedGroup 6 0x3c9c004409d8c1a0452012c31f029500260048c0a801b185404f4009950e032450088af004a00840e6800902aa04bc4f6839f037a003404e412f8ab609e469b4009819228040128021039a2d548ec90ff0cda19148e4828b0852309c457812f00120452097c0c91402309472e831b0bad009645780c9002602cc012822e8193164445783171cd62fd204ac02700dd015e117812f017a0314366818b069e305c064844300260c5c0ac8251019a015c04a8efa8317004c05f8a8d18723c5c503412f817e22d2064c22f017e15cc61e8579017b014c00540878aa62db414d8d0280b71e1c043888b1ded014e05e80a5017a004c029805b11a1014e02d812f017a04242018315019215642c780530c32043424e412fa15e032605e8013017a032411740bd85fa04bc05e805b0316397419c84991f7e08ba0c5c61300a904be15a80bd80b6166c05e83c501010446676817a817b0b546e883391b2a27cc2bb817105fa2b241898f610365020e355817080b700c405e805b0d2a048c7c88e67224202fc6768082817b02fc1174085887e08ba02dc0bf045e016c04240278ab21f4c052812f0382004c01381110189009e05e818b011a009a0c5c0130a12238a05ececb0026029428480bd025e13fc47181c11f56044636690ff022105ee0c580d082bf12a4767412f8a123b1c28481090026238a052c0a50a16370402d80bd0626004c09783fd0a06057c05c82330d59057e28580a50626004c21a8b4501be06ba097c05b017a13947db84ce81fb187426740a5802601a2046ce970049017602e8c2f119239d462d405d80ba31a4550808d130614340f48c630baa03f2046caa1011a017650c850900ba06fa046cc69014a06fc0468c69018a1b3434d812e80bb0174550412f9b2e31b207ec0f1162102960e4898280bb08d446480c500261b3487f805d038247641838b6a811b004c6314089845e01164a98013175201140e48a68808b01145d780c50d9a1a6c0098ba9011a203c5d54045808a14345ca404580262ea44a9808d014a17545d58ae303de29a40e4856f046a12f43cd8089018601145d880730c3e1944353821121c61ff412e832d0a4e04ba052c0131752279c53480a3175e02345d589530cb21a8c323903d0baa2b8a051cba913ce02345d58f2d12a5028636680c4811b29a405084ff1ba22ea40518349166e14145d780c50d9a43fc04691d8814713fc5d485490a0a2eba050cbad176229a427f8ba9097e14140468d5b175d02360e48952811315bc0228651224e438a01ec17b04b600f42fd816080ff07bc2b682891e2a192c32286370c9e13d2037c025004f004c11740258a160324009802506d604d2012c4ff06d23c7401282070192004c31381351afe0c82012c0851e3a13fc1b485090192004c1ce83990d6e0424012807f004e02845e68c78804f13fc1b486b709c2004c2d48109037e009c6b38c15145e266c33e8db50cf20f2c13b8ef9206608ec7f240278212009c04f8e6505ca22bc0378c0a804f009c5518a1b130a2eec0e282770b61009e1d8819d133500960df86b7004e0234012808901621f143a0875f0fc6028c65c83b1014a36d203fc58f01921564225850909fe1adc084808505ae2d0c27f801300fd03262bb80850a1615e4005857300263cec03fc2e500fe0012042c1fd07360e7414880130b1e156427f850909c21adc08480850a8a154c21f90af0da20af438b83510d2a0812042c4ff0a1207f41cd86b702120a4446c81fd09c20e6c27f85090d6e042488a82910732156467d8e1901fa3b542d481bf0ff23e3c2d28085019103f61cc8cfb127a129c07e908f02bd07f6148855903fa10fc68b8e1915c23c1c21242078882126a0fec291002623420fdc3170ce107e60ed817083ef0cec52d400380061b620f6c0030b69078e001868883c3000c10e4039800600e20efc0032285054600181508323000c0c841dd800639520ebc00307f50626001818883a7000c5f241d1800645aa0a6c003029906c600186fe831b000c8544175800634e20b7c0031a29058600181748283000c8fc413f80064492097c00322f503d60588e1481470bac100409b872a29ea03acffb15550126051809b0b360204269850500ea29b44de81db049e316448e86a304ee188c024821480eb04bc04d859b049e03d40408075101e1a8c32384d303b6141405183c509aa3c6c5738933027e2c2a097c78b025d04fe13b83b11fc904be2cd8081078a141404d824f01ea01d426a84d303b6028c6ed813f025e400a09fc09b09a6166c0ed824f1bb602041e2850501ea01d426a80a30b163fc4097c3b112fa09dc5d940758ae601d43bf858b1b8e29dc11740758b36026c483824f09a6076c07a84bd0102141424789cd008a01d42b780c303de1a9c2c584f307963f3a07ac5051556028c04d859b0102134c5e18a23039a076c4c680f504ee01260388fdf0b16376c02485b081ff073479440a38ae6028c884822e814715cc1a6409b8b36020426980a3078a04bc1e2809b095a44e204dc5730b1e155c22184811b8e0d341d484330baa438455680ff049a1874348809b1b72396207fc6130bc6179c71e813c8147166c04083c50b1e155c2828e97025e442c0c08a7721c244e418d8421095a16642198da3061e05745568e590d2209340e080a30d321a8c327864701fe) (ReplayFast.packedGroup 6 0x30e208dc30716dd0266064811b01322d6c6048b6e813303240718099174a30245df409981ae032404c8317022e031436b864d0d96427c366865b21fe3f9c38e9057220600940be825d01b6148c3b681de823700340de80c88133035c50f80130132288208bcc3b0236045c00680d7019200c4430411781ae045c08dc0c90b362a7c63f4117819206e406286cd0d36045c6428f8d085e002208bc11701ae157c07180d30fca078408d4117978a038e06b80e3024606140644099818a1b3434d84d3049e365c04c82ba81c7035c02980e3153e0322071c00d01ae014c04880c9062a038c8ed86cd0fa62d145b8831b03d62aa2071c2fd01af032461e8c0918f1003e322909f001e1f6a064c8d10026234c42888290192236428288d511a217540bb8868819322d446880c9018a1b340b881c110a243fc34d9189053a040429991ad0b5d032e36b864d0d9a196c32b871d05b2466a064c0cb11a1027600687d2813328942f48c7e812f01dc24081d480fb142458b40418c1e182c0b7818d00ca0aaa01dc2a5001500d606d817d027d00861cf8d632099003600683f3006a003409980210dc204b430e8033007635bc6748d1319fa351c06a8d2c8077165c01a800d026618740b9802104a615642ab8171025100d60048035001a00ec6ea83c7222e374a01dc1a5001900d600680e107e6178c00685590b2e187403e8253009600ec09c80351af900ee2cb82530ab235cc01ac17301310086529800d828600342ac8557001200d401d83cd012e109c02081931596430c13f8021005e00b400e8d8f198600c4092820d1af2249c4d182a5039a048204bc0970075010601a800900760f34235800d0ab2156c213839f004234846f88d5901b205e43d285e5218609fc2748de9005e04f46c78cc5082a05346bc403b806a00242ac85570ab6388466880310f4500d601a803b19b500d60068097006a00ec3be8dea8077003425b86ec806b00342ab855b007600d46e2403b8ab615642ab80090f46015c00680970076109c29e85e5096e010204bc0090ab2156c1cf8097001a155c01ac4b7090500362ac855b0192050c004800d006a0e7c04bc097079a0f2c6f34035801a12e401a403b8ab2156c1cf8deb04fe40446cc4035883e050c2ad853d21860e1c2458c36801b050c2ac855b073e053c0a18117019200340718035001235441e48d5d0ab2155c2ad850f1ac613ec619403580120f242ac85570ab61e8c01a817d00c200ec6fe825d0836078a01dc5590ab600ec04e841b0826381c1f190111b4102760be8191013a097412b8da1029636ca04ec17d00c2078a01ac17d01ae11ac03085571b7e373420d815902c217ec04e8035044213a40a841599b9a257c1318d851b4a052e27d8d6681c7050c376400d8aae156c24180e3001a104c2118de8801b3564071842d1be205f46de80d90ab2097401c800d1af1038e6ac817d1b7a01846f384171be207746aa81311a42118c09b80e31a11045e0a1814f0192052c69381170262382a08bc143001203242ac855b079a045a0a5cdc90ab2155c0ac820d0a1e367427d814b1bf105666b281791b92383c12e80d9001238846f6803b0792075c6fc84150bca380a0a7c1431b6e03242ac855b00120e7c6e983c91baa09fc8088004829715642ad80090792045e1cf8dec8193337c0648cb7022e336c22d89708287156c217822e822f337c0648cb7030e045c1e283dd07ca33546688463082e221c33d90c101c6389c6594117996e155c2ad84830286335423181168287156c2ab8559073e33444f6800908d60eac06286d507a9045e66a841700ce331c2ac85570ab610bc1cf8cbd19a205f41bb8ce303ba467419e83b88193332c2ad8131097208ba04ec17d0331008666383cd1b7900360f390c28013002406481d9013a00845ce8bf1001200840a58d0116a200344ff80210d861644603400d82860c7c00681168297008445541438042002404e84c71845045e010809d1509045621f8d608193002428280211821027e19186510cda1b8c86a811706c61f6c747826701b612540ef40218042027c04080c9001216443608317116103262638008813f027c0378428813f027c0108a0315120a9408a409f8042002404f84c715f5027e04f80210012131c0048a8902ee050a010c14f019200244dc80211d6e164453f4021829e032404f800914ce14240a5802106b204ac2b38d4f0436416c37282090cca273a0a7c0c9029e05640b48879001234642c88b4a82d3002428480210516027c76d81c9228d0566004850900422754145809f0682451c76d414f8192052e2c980090aae1f4c3608311106903260648009022a052c2c986c10622212a0a5c0c9022a00242848021013e196434c861b001214240108a590a42216208ac0090a12008404f86590d46191c8dc814b159e15d408a8b35069a03da08ac6590d46191c82c8287022a00220a5c0090a12008432c86a30c8e416414385931dbe1b041888863111a04560b4816d0636079436440c9813e00240a180090cb205dc07986990c9e13c45338edf14b1027628280098012032408a8021018a1b3434d809d057621640e08e01013630240b8409d8012045404e8020825f00c40a74115802603260648021022a07ec45341158192008400480c50d9a43fc54088a7060e042481b8b4c8193))) (q (q (ReplayFast.packedGroup 6 0x3e2098c0a10d3606e409780d5021d04be03e80a103863c5c028410f9c0240aa03ec0a121fe0264269857f007602fc03e81a881cb026406940cba1fe0a2c8ec91690196284c78781b9147d01460878a9901120394028866e81cb26ec04c80c50d9a1b2c34d909f03ee1da4881871d20ae3f9c20d827b04e605f421781410012182c7c68f710a5503561c9839500121aa401d4099825e024e26981f881071424648407d817e03e403e830701a604040418057018a345c36683930d3643fc32d91d9013228ac64988ff028a024a04cc1cd1c0228b2041c30701a603e464d8a2f1c72004203ec0bf11c601f402b80bd0af2020a03ec1010132015c05e8d171afe20342bc807d02c6042204cc0bf11c5024e0d08d1680eb0c540a38153085e029404989ed22ae01d2049c0a5085e054c1cf813d0d1e18742e84011807623ac008809901262f6204cc0991929018623980608133054c625409393462afc049809d146e181c13b86db165608fc4754093957e2e1c1af8b310c2a28dc2c8813d11d501ce192814280c3066c0b5403d889a0e92000c00903920e5426f86a10c7e00041eb83d10d46188c10a803d1fde39fc099861d025a3c347728f511f2e035422e8179012500f600481c9072a137c350863f00020f5c23586a30c8e134c1cf82a30202001e406803a80030724004839509be0004351803d000e188c10881e500e601c47f58fdf04ce106409b8131032a39847a6817901e207b2003c03d039200241ca800100e6018426980071fde162c28784e9026e04c48008f0d1f2e3d4412e841902f203940d8814103da1184232860b051210f42954007807a01c4269839f058e001c287858b08ea05b47324007807a134c1cf844b041a0724004839509be1a8c323800100e6001c151829d01e20a1c04c8fd104ba106400281311f263d240bc81ec813313dc27c8098807b002400083cb00e6018403881c9072a137c350863f02d2134c0ad85851fd23fcc163916d20163fe420c803d1f350006004807103920e5426f86a10c7e05a4351864709a63ff47f883cf058e06740a880010a1e0b84101415180120e5426f86a10c7e0f3c23584d31ffa0e7c7738fb71b022f3401d400189d211ac163839f1fe20024039806100e206748b690071fee14146e88151200a3e6470f807100020b9415182c1220905a600483ab06d232fc1e884fb02d23f8a0b6c503040105a61068fca82b7056c73f4165938e24a452a8a7901e62b1a0b0c3950011056e7fe83cb1ffd05367fe823d1e0502be2c7813c811b02bc7b4405d976a29ac0a6805d0a0a02320a6c509011b22440b086cd0112056c5de814d011a2eda0a6ca6b029a25520adc15b02c21b3434d800902ca2edc7b88bb882cb166c0ad80b282c303145dd415b977602840ad8089210e0e4c2858bb70d3638045dc415b9776142c5db80c50d9a43fc34d8a6b02e207045764159811a2a7a02ec05d12a905360e4869b1b2e2ee202ecbb700ba05345dd80c50d9a1a6c76d414d80ba2edc01d814d011211d43bb814f8726398a0a6c1011a4a0222055c0bf0075003600680aa829700340dd4143801a346a09fc00d135504f600683a8827300340da40fb801a03ea093c00d03fd048e0068bd2824300340de411b801a3b32071c00d052903260068e18817700342cc40af801a0e1204cc00d0aa901d603a800a8123036c09f407585fa012600683131a3600ee01d8509012201245e080490122255c044807500920244573803b0192469c5368505086e1efc5e140918076051c06440758076142405d8a8d00ea002405d8aa9013200ec0648091015e3e3435186470bb20bfc3618110817700ec04885d901762d6c17f8b6e817702ec61c809100760bfc63a40bb8076032403a8091015e00241ca86611d6e3eb204cc03b012202642ec80750012141463e8aab16e626340e48304815f0b7c03b831502ca33bc2e0836c8123012401d85d5177d01d6286803a8093012403a812680fb0e641ce82968093012401d8075149e175403a80d0809301f401d8049012202bc05d807510b102be0578075155502be282803a80fb247403ac0af00fa00ec03a80490122093c06b90e70db646ac34380db02fa106c12e806303bd02be01d80750092024403e8323054a0d7c064800d1a321f4c1aa850d015e12c203ec03b00fa02062ea80f680fb032401d807500922c5408b8afe80eb00ec03a807d0192038c604811b01020f1407180c90132262c71980c901c6043401d847d02b62dc43d78a20823700ec28480c90076038c2cd8c75022f469c2a98a2904461fb4216854081c700ec2848c3881af0a2419181ac80eb01d42ea803a8133142401d40758076142463a403b8192035c03a809100ae023474b803b021e31d201dc0750102035c01d85610b061b3434d8f8c8077032403a809101ae015c74b803b0372288c3218aaa807700ec06480750122035c02b8e97011a038c5548bc1162e288463e80c51ba21b3436b831b069243fc32d864d06c629045b8403b81ae038c01d407581c6035c00580d70192031436686cb0d361abc84f8117013208d408d8d970bd2048452f8311052634ac54681b900e9048606b80990236045c06286cd0d36380435784071ca1046e2cd80c9153e026408b811b0432035c0718bc11cda2aa208dc099046a032408d80131812) (ReplayFast.packedGroup 6 0x8472285c70a06319c3e1803a80431874010861d00e22b9409684b9187e05fc0138eef0bb63e82013c009002a009c409809b01860bca013cff504124132010cd63004241f47fa902320f206dc780401f87e6162c23e81a306aa01ec0f94005803e00140578026803f007c05580f6803f011c024806f003e0424055800b020600da023c047000901260088004806f203c35186470221009e00280ab060e0122002c0ab006e01e40398509179601e402c8005004e007c055850901a221b404182e7145501e603c80090156009c02c885301e221aa03cc0ab0a1a032a02cc0ab01a20164039c0ab0195016602c8027000a02ac284881d105a12f407f890880b3009c002801f02121424286890d1272267c4918009072a042a01bc02722420122013c0ab01ee032a002c0050af2009a002c005004f0274024401590da20b40f788e6800b02ac06580ab0a1a04d428680ab094e00140588434800b016406f80590a1a02740398181004e0e7c170801f088e00241a782a501c214e423c80851daa021c6af8ac90c26179c0028247002a11dc01b8078810f11e429c824d087634fc0d38004810b00bc0f387b3049901ce05580f7000101662bc84a7069e016202dc50d058d012602480870ae6016c055813480b70124286804921c2012402d80770156132c082405b810a012428481db003e123c2c590e10ae601cc0558095014a132c7ba85f32076399402d40a581560414024409588fa012202dc05b1209021e2868048810b021402485730a12007c74b843f1ad604e41c7848d010e24f2042c0ab045d01ce0248573015602140a54049812a012405281028093002c00f8109071a02ac068800b00e63f540244073815602f2024d1d900e5007e28280ad09fe040c0058dd1003e0ce40248d970d46191c0558110803f13fc00f80ad8a0a0296055858f045e1b0c065401f8156047400f403d829a414a00fc507003e374470880ab007a140c056403d8a0a040c0ed8dd1015600242bb858f017a399427b84fb024e10ec1c1803d01f604ea00fc50505ca37441a480ab003d02860668e6a80630c4c052803101f9026606680988023028401d400b8016004200fc00b003d01b6005806c8213002c0df4103801604a207cc00b11b103be00589ec81cb002c45f40cd80160c92065c00b11c50326005882e818b002c42040c180162a5a05ec00b133502a60058a108147002c517407d80163152039c00b15b901a60058b6480af002c4444055801623e2029c00b10b501460058872809b002c4bc40018076002c039800b1936004c005804d03b6004442c8c9b085e0002026c00b1359012600580ab1935011e01d80bf027d00c630e804c804b18ac635400b8afe00c4005802502b208ba012c031001604240e0822f11a2009442940318026002a012c4e50225002e012800b03f1009604e800b02e200c430981e7004a3b5421f8fc08063012445c40258092234a011c0c10075002e01d804900a2011c00580550b2204f40118315006200946048b5e804b031436b864d0d96427c36690ff0092009438e90570cae440c4e9827504fa106c0be875303bd00c66528a391712014c5ed402380aa30240114025809227bc8dc8a708047164409e80c50d9a196c87f800b008e01240118b5f189a012405180251521008e2c8813d05f9002e01d803123b61b2c84f809d02aa0bf40058023023d00c604e804700a2012451c803b006231ac2b185810dae193402b8049023e26d418d90fb17b5008e18d8d0d004501560238055019201240058293045e045463a405580d2011c0248c9701a6476c36686cb0cb6427c02a8bcb045e01f406840698382031436690ff02f5015e17e800a80a7103c560404780ae031436690ff012a011c74b8053060e0442029c0571812011e04a80bd00a6011c0b8405380a6040c06286cd21fe03bc0bd4059868e057c066405180d213fc03480590026014406880c50d9a43fc0b881c10546142c004829d051a14c429a8533132e25fc06286cb0d161b4c31b82a508da0ec423384ef09e611a413381f5226e0462034c059009220b202cc04900b201a449080a912b2012406286cd0cb626840658311062e2524485828b0432466c05589a48197012401d85cd12e902a6034805900ea0bf2034c01300b301244ca80d1018a1b3487f8109038205ec151810122522622028c00b00a601a4028805901a2242449a80d3133a0a3c19581830cba175c4cc406981520146005804900a201a44ca405180a2004c02a81c1009234cc49b40a9801602a402c882a8153002c84482fc80a301240098920809301240288061887e00ea028c04901ca05c408680cb009201440728171062e02a406286cd0cb643fc34d84d308aa114c1c98e0110b207244ae89990076018405f8155135e00944a640e58382032e018854e8153012402a80c50d9a1a6c0e084df07260e540048daf09b214cc87f815680930314366869b019607046cb804900a2196c87f8057011202a418b812123660aec0128b62819700ec028817101430c5c0a140498092014204cc143007501461ae80508127122c01d407d8b7e440c0a28493075a00ea028c093025e039404c89d701ca08bc05080c500fa039409780890d3610bc0048051072a380406540e58372028487f869b025e043c1c9803b1a2e040409880e523de)) (q (ReplayFast.packedGroup 6 0x21ba001c0190a3a000c000803b12762c1c42c8b2900c2001c2288101029d000e09585270a52159c1448017097a006c01b832300ce01940f78002806f005c01b87bf0a3a021a01bc03b002e0a2428e84370112114c22881010726381426d8086804f01c40034003806a343c05480910cda1b1422f80028037025400bc51d00ae006400b82890a4e14a42b3801b00ca13ac0f880271a1e00dc86e86691e2a369c0e58051226a117c0c380ed0bd5014600b85670a52149c00d803721ba3c540e5806509d607c40138d0f051219a40768da704f60144153818708be05d2028c1790312077201bc5290a4e005c03283230cde1b941b283630fb609ec015c17d03bd009e19182890ca2171432990ff0d8a1ba43378f151b4e03a43ed836506c6072c0be827b03a2074c2ff8439092d006e19182891a52435402885d30ca605f4337836304f61ccc0ef401785120a9428e85270a5213a42cd801b03de015c191818f21b208e402886510ca604040be90ff0cde3c541b181c1004e006451a80370132005c049802b1d1900de01b830f0496005c113809300be3a3202bc0190149006e00d80190141006e00d805681230d94048836280370c8c14485270a52159c00c8733006a435468784eb0152117c362801a81530a9c0489134800701742b38323012a12f414485270a52019c03281ef03e200d468780a90db644d41b181cf030e19b434d90ff0d8a0a7c07480028153149c02e856706460254294806700ca07bc01a8d0f01220a9c0c3828906ca19b487f829f097a1b1407480d70d36073c0f8800380060dec26b409182f2024201ac5c50ca61ba433785a306ca00d41b14067897a0a24191856700a20ab42e9817d0ca2195432990ff0c6e19bc7ea84f306c6019c0484095897a03fa01bc107006d024e06480368117057401b407b826600da035c0ab006d01a601b807107da0b22022c069001d00ee0348071045d00de01b8071019608ba01bc01f0196005c02280b30032008403d854506d200ec01b85c7058e2f8c1fc8cb11dba024a022c021003e005c1b4804500f602a404580b31e76140c01b85c700d61f7c04a8a751271022e0b385f7161900f60c980c2807700ec758803d20cd00ee01d803f1d5d01ce039863d011500ce07080ad006602e401780b5000a10cc68384b3002502b6219822e812f00641634033806602a4056807a8067006405a8005004202dc04b80b9005e0ef40198009009602ea040c10d103500060408000806700cc000403180620002026c04d0e51032e0a480008193013472c40c7809a1302062c04d107d030e7bf80008183013456c40bf809a0eba05ec04d055d02ee0268766816742d400040b1a34e000202fc04d00bd02be3f68000815b0b8400040ab8b120002054c575000102960268bd6814701345ee40a1809a2562044c04d0111027e0268848813301341aa4097809a0d4a04ac04d06b5023e0268a728117013453c4087809a2572042c04d17a9020e0268aea80fb01344ad407b8b1a000203cc04d13dd01de0268bda80eb01345a0405d809a0172039c04d148e2922025c0610096001a037c00500dd01c623e800080df0004418897b00c2469a036c001106200c44bd406989020002031d1151dc5016e000804d000a2b1c2848ac114f2175452a892902ca463c04e869906fa299202cc0010a1225d202bc0191301013604b8000802f005c000404785160a2456f402b840a080c063802b0249002602380091d7a00f483f4009807600247604047a0f63aec01f9078806f0aa400040218a0a000200fc50d00010066284800180020062005c08b006d000600f800b00020184023809900321f3c1c98020808f00046048018808b3ad4834800920e1004e03080928017048400c4001845e004c022804d008e002c06080011e6a10bc077404d8112001400c812100d201f4060828b063e00440548d29009901568c780e721b1014e0f785a0803f142c00f4051851215ac799404b9ed21142024c6eb14750086051800b01a2034c0e6828b004100de0478036808f076400c8101032e01d406e82e91cb60c540d580ba808b026408140098792002201fc3cb001100f61e6800880770f1c0044039891a00ea01bc491007500ce284805a8063253c08b400380c6000a013c0d90071007e00280b280370c8c336809f06c9006607c859101ca032c05080c50026002c21f8d7f003603240e3801f00a6035401380510032038c74e40278026002c1448021a14a000200fc0f90b22039406580a1018a004c00581c700ae14bc00483950cc2014a00dc0cb0026032c21781090016006c00f851d0001007e00481090036159c7c6806d1041006e06580f9017e015200cc4450235005e88b86e10096006422b91170102005c28281a307e6178c370801b003201dc101861d00121424038801f004e00c42848021011100c603b8033011209dc018403387623ce401f8fe48063272450580c31375009e0048977076224146b1803c803f020400b8505003e25dc2848905126225d425e80ff1235007e2848081002e141488b83f30bc600641178077008a007c010ca0d1892071c13b82f31fc5007e6168a0501e62bf200cc47d090208ba00bc23501021424002850507e61b842f1861d0062006c00b80190066012c7f08595013a346400f804f222e068c3b3835501c2) (q (ReplayFast.packedGroup 5 0x3142001c00701120064000800b001e13a4006801510da0a24001800511d9000e00187d8801b00440038013104a003c00c8005003628e403c800d0002274200dc00f002600640058001003621b413b81c50032001436d88ec8037000400581c5001e0064002807701060174001807f098a0292009c001002601bc007800b0032001451c807705ce2cb2009c0070006002c044801b00260a2419180528037001c00780588027003c0058013000e003c00c82f08027001c04480030ace067c00c8a0b16062d7c13b8293004603aa007c0130006002c2b3801b1db6003c34c909f0b3e124c057401b800e004c00588250036004479b401b800e209404480030ace439c0cf893112860a4c00180230435004e003800b00de00140bb80011611003e003822e8017001c48d800700160064548400d800607bc1918e8f0b421b942998f2a8017001c0028a990002134c00d8007003e008404d8a93019e292a004c089000f00ec003806900f6003407a8456800f007c01d8019000a001c013806108a2387c7bb8012800f00ec00c804b007600641c880050062001c010800100d6164c0178029005a0074220854d040600f4228810107260234143800900b6215c040809f10aa01544224009800e00ec04e80050032076c010806300020a7c32586210016009400d800f014e0022012c02500d9003e0ed801b001e02f40044007800a001a006c07100f6013c22b80331c29002e700918f0091001e000800680133a1c803803f2015001e00f8007004202fc00c80c1097a01cc02680c50ada058426b86990d46185c32384ef0006011c14e81c9018d001e00f8099007601ac003845108ae152c2a9800d0011001e01d806b0132022c258812300c2002c0038097196900265ab80088057072402090e68037008400d8003006a2af44cf80371942000c0428803005602745c2402b8a4a063c20d8323007219b41b1836501b600aa01cc4930ad6196c2df83f7028a144401c843705d900d600d856b0006011411a80510e6e248c03e82890646269c4f885250a4600d468790d5013a0244054894b0cda19ac3db865b08be010a028c0450036000c02883230082166c04e809910ae04f42588cef003e180a028c2350006166c04782891faa072432586450c42427c8e4809d1e46136405f8075098643c431783f6808b000c00d804500a2023c14480031e46028a028c0030082270c737866d0d3618cc6fd8859038e10346a140418646000c1448fd50392063c32280d70db6106c327817d04ba036c0208f230a550116491807d121a3c6c0228996806f2af44cf808509ba28ca00dc0030042005e58280610162) (ReplayFast.packedGroup 1 0x64010800b0012000c0038005001a0004007802b002d001e0038c48801f001c4bb400d800e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30594 : (runProg 6 (evenMask 217) (s30594,get4 s30594 0) p30594).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4169 := (m.poolC true [19, 50] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4395 := (m.poolC true [28, 47] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h64 h76 h80 h84 h90 h102 h104 h107 h116 h117 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u40 := (R u104 Z2030 104)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u48 := (R u62 (R u46 (R u38 Z2362 38) 46) 62)
  have u42 := (R u62 (R u46 (R u38 Z2365 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have good : Claims4 f s30594 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4671 u48 48),(R Z7545 u119 119),(R u1 Z3 1)⟩,⟨(R Z966 u84 84),Z5256,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1921 u102 102) u117 117),(R Z5679 u107 107),(R (R Z1921 u102 102) u117 117),(R (R Z1921 u102 102) u117 117)⟩,⟨Z3445,Z6660,Z3445,Z3445⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4972 u14 14) u48 48),Z7783,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1205 u56 56),(R (R Z5356 u48 48) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u76 Z2287 76),(R Z5826 u45 45),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3653,Z6799,Z3653,Z3653⟩⟩,⟨⟨Z440,(R Z5060 u84 84),Z440,Z440⟩,⟨Z1487,(R (R Z5466 u42 42) u48 48),Z1487,Z1487⟩,⟨(R u116 Z2694 116),Z6120,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨(R (R Z4083 u14 14) u42 42),Z7001,(R (R Z4083 u14 14) u42 42),(R (R Z4083 u14 14) u42 42)⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z5159 u84 84) u107 107),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u65 Z1692 65),(R Z5570 u48 48),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6400 u119 119),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨Z4324,(R Z7309 u88 88),Z4324,Z4324⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4908 u14 14) u84 84),(R (R Z7596 u28 28) u119 119),(R u65 Z26 65)⟩,⟨Z1047,(R Z5286 u45 45),Z1047,Z1047⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5700,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨Z3512,(R Z6720 u88 88),Z3512,Z3512⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4992 u14 14) u42 42),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5385 u90 90) u107 107),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2431,(R Z5853 u117 117),Z2431,Z2431⟩,⟨Z3782,(R Z6830 u88 88),Z3782,Z3782⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z5082 u84 84) u90 90),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1559,(R Z5489 u48 48),Z1559,Z1559⟩,⟨Z2838,Z6202,Z2838,Z2838⟩,⟨(R Z4123 u84 84),(R Z7130 u28 28),(R Z4123 u84 84),(R Z4123 u84 84)⟩⟩,⟨⟨(R (R Z783 u12 12) u48 48),(R (R Z5179 u84 84) u117 117),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,⟨(R Z1760 u102 102),Z5597,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6446 u119 119),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,⟨Z4447,(R Z7414 u80 80),Z4447,Z4447⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4935 u14 14),(R (R Z7688 u28 28) u88 88),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5308 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u121 Z2117 121),(R (R Z5768 u42 42) u48 48),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3548,Z6745,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5020 u14 14) u42 42),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1375,(R Z5407 u90 90),Z1375,Z1375⟩,⟨(R u57 Z2515 57),Z5976,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3830,Z6852,Z3830,Z3830⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R Z5103 u84 84),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨Z1588,Z5516,Z1588,Z1588⟩,⟨(R u121 Z2954 121),Z6280,(R u121 Z2954 121),(R u121 Z2954 121)⟩,⟨(R Z4184 u84 84),(R Z7194 u80 80),(R Z4184 u84 84),(R Z4184 u84 84)⟩⟩,⟨⟨Z864,(R Z5202 u90 90),Z864,Z864⟩,⟨(R Z1816 u107 107),(R Z5626 u45 45),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z3333,(R Z6508 u88 88),Z3333,Z3333⟩,⟨(R Z4500 u117 117),(R Z7483 u80 80),(R Z4500 u117 117),(R Z4500 u117 117)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4953 u14 14),(R Z7734 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1143 7),(R (R Z5333 u48 48) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2204,(R (R Z5796 u48 48) u107 107),Z2204,Z2204⟩,⟨Z3596,(R Z6779 u80 80),Z3596,Z3596⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R (R (R Z5038 u14 14) u48 48) u117 117),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u76 Z1430 76),Z5431,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u116 Z2589 116),Z6020,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3881,Z6924,Z3881,Z3881⟩⟩,⟨⟨Z651,(R (R Z5128 u42 42) u84 84),Z651,Z651⟩,⟨Z1614,(R Z5546 u42 42),Z1614,Z1614⟩,⟨(R u57 Z3020 57),(R Z6328 u80 80),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨Z4250,(R Z7240 u88 88),Z4250,Z4250⟩⟩,⟨⟨(R Z915 u90 90),(R Z5231 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u104 Z1851 104),Z5646,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z3384,Z6588,Z3384,Z3384⟩,⟨(R Z4604 u107 107),(R Z7513 u88 88),(R Z4604 u107 107),(R Z4604 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4687,Z7553,(R u1 Z7 1)⟩,⟨Z971,(R (R Z5270 u42 42) u48 48),Z971,Z971⟩,⟨(R u38 Z1931 38),(R (R Z5683 u45 45) u117 117),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z3471,(R Z6672 u119 119),Z3471,Z3471⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4977 u14 14),Z7799,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R Z5362 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,(R Z5831 u45 45),Z2339,Z2339⟩,⟨Z3703,(R Z6807 u88 88),Z3703,Z3703⟩⟩,⟨⟨Z473,(R (R Z5066 u48 48) u84 84),Z473,Z473⟩,⟨Z1498,(R Z5472 u42 42),Z1498,Z1498⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6138,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,⟨(R (R Z4095 u14 14) u48 48),Z7082,(R (R Z4095 u14 14) u48 48),(R (R Z4095 u14 14) u48 48)⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R Z5165 u45 45) u48 48) u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z5576,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z3106 116),(R Z6410 u28 28),(R u116 Z3106 116),(R u116 Z3106 116)⟩,⟨Z4371,(R Z7333 u28 28),Z4371,Z4371⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4913 u14 14) u45 45) u84 84),Z7608,(R u65 Z30 65)⟩,⟨Z1054,(R Z5291 u45 45),Z1054,Z1054⟩,⟨(R u104 Z2061 104),(R (R (R Z5753 u42 42) u45 45) u107 107),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z3521,Z6725,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z314 7),(R Z4996 u14 14),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1358,(R (R Z5391 u45 45) u90 90),Z1358,Z1358⟩,⟨Z2443,(R Z5864 u117 117),Z2443,Z2443⟩,⟨Z3787,(R Z6835 u88 88),Z3787,Z3787⟩⟩,⟨⟨(R u76 Z575 76),(R (R Z5087 u84 84) u90 90),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1564,(R Z5495 u117 117),Z1564,Z1564⟩,⟨Z2843,Z6224,Z2843,Z2843⟩,⟨(R Z4144 u84 84),Z7149,(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),(R Z5185 u84 84),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1764 u102 102),(R Z5611 u42 42),(R Z1764 u102 102),(R Z1764 u102 102)⟩,⟨(R (R Z3259 u119 119) u128 128),(R Z6456 u28 28),(R (R Z3259 u119 119) u128 128),(R (R Z3259 u119 119) u128 128)⟩,⟨Z4463,(R (R Z7424 u28 28) u80 80),Z4463,Z4463⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4939 u14 14) u90 90),(R (R Z7693 u28 28) u88 88),(R u65 Z62 65)⟩,⟨Z1119,(R Z5314 u90 90),Z1119,Z1119⟩,⟨(R Z2131 u107 107),(R Z5774 u42 42),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3566,Z6751,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z5024 u14 14) u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1379,(R (R Z5413 u90 90) u117 117),Z1379,Z1379⟩,⟨(R u121 Z2541 121),(R Z5988 u88 88),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3854,Z6859,Z3854,Z3854⟩⟩,⟨⟨(R (R Z621 u14 14) u45 45),(R Z5109 u84 84),(R (R Z621 u14 14) u45 45),(R (R Z621 u14 14) u45 45)⟩,⟨Z1592,(R Z5523 u107 107),Z1592,Z1592⟩,⟨(R u121 Z2958 121),(R Z6296 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩,⟨(R Z4215 u42 42),Z7202,(R Z4215 u42 42),(R Z4215 u42 42)⟩⟩,⟨⟨Z879,(R Z5212 u42 42),Z879,Z879⟩,⟨Z1822,(R Z5631 u45 45),Z1822,Z1822⟩,⟨Z3351,(R Z6522 u88 88),Z3351,Z3351⟩,⟨(R (R Z4555 u42 42) u107 107),(R Z7491 u28 28),(R (R Z4555 u42 42) u107 107),(R (R Z4555 u42 42) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4958 u14 14) u45 45),(R Z7744 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1149 7),(R (R Z5342 u42 42) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2213,(R Z5802 u107 107),Z2213,Z2213⟩,⟨Z3613,(R (R Z6783 u28 28) u80 80),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5043 u14 14) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1458,(R Z5436 u48 48),Z1458,Z1458⟩,⟨Z2613,Z6046,Z2613,Z2613⟩,⟨Z3886,Z6953,Z3886,Z3886⟩⟩,⟨⟨Z695,(R Z5132 u84 84),Z695,Z695⟩,⟨Z1633,(R (R Z5552 u48 48) u107 107),Z1633,Z1633⟩,⟨(R u57 Z3030 57),(R (R Z6348 u80 80) u119 119),(R u57 Z3030 57),(R u57 Z3030 57)⟩,⟨(R (R Z4273 u42 42) u90 90),(R Z7249 u28 28),(R (R Z4273 u42 42) u90 90),(R (R Z4273 u42 42) u90 90)⟩⟩,⟨⟨Z921,(R Z5238 u107 107),Z921,Z921⟩,⟨(R u104 Z1857 104),(R (R Z5663 u42 42) u107 107),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨Z3390,Z6606,Z3390,Z3390⟩,⟨(R (R Z4624 u45 45) u48 48),(R Z7518 u88 88),(R (R Z4624 u45 45) u48 48),(R (R Z4624 u45 45) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4704,(R Z7581 u88 88),(R u1 Z16 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5275 u42 42),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u7 Z1990 7),(R Z5688 u48 48),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3493,(R Z6708 u119 119),Z3493,Z3493⟩⟩,⟨⟨Z247,(R (R Z4982 u14 14) u107 107),(R Z7829 u119 119),Z247⟩,⟨(R u57 Z1248 57),(R (R Z5376 u42 42) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2346 u110 110),(R Z5838 u48 48),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3729,Z6811,Z3729,Z3729⟩⟩,⟨⟨Z484,(R Z5071 u84 84),Z484,Z484⟩,⟨(R u126 Z1536 126),(R Z5476 u107 107),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2732,(R Z6176 u80 80),Z2732,Z2732⟩,⟨(R (R Z4105 u14 14) u117 117),(R Z7097 u28 28),(R (R Z4105 u14 14) u117 117),(R (R Z4105 u14 14) u117 117)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z5170 u45 45) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1706,(R Z5583 u117 117),Z1706,Z1706⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6420,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,⟨Z4399,Z7373,Z4399,Z4399⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4920 u14 14) u84 84),(R (R Z7633 u28 28) u88 88),(R u65 Z34 65)⟩,⟨(R Z1074 u117 117),(R Z5297 u48 48),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u120 (R u104 Z2075 104) 120),(R (R (R Z5757 u42 42) u107 107) u117 117),(R u120 (R u104 Z2075 104) 120),(R u120 (R u104 Z2075 104) 120)⟩,⟨Z3527,Z6732,Z3527,Z3527⟩⟩,⟨⟨(R u71 Z318 71),(R Z5001 u14 14),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R Z1365 u28 28),(R (R Z5396 u45 45) u90 90),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2451,Z5956,Z2451,Z2451⟩,⟨Z3805,(R Z6841 u28 28),Z3805,Z3805⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5092 u42 42) u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1577,Z5502,Z1577,Z1577⟩,⟨(R u57 Z2941 57),Z6244,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R (R Z4163 u48 48) u84 84),(R Z7173 u80 80),(R (R Z4163 u48 48) u84 84),(R (R Z4163 u48 48) u84 84)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5192 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1773,(R Z5616 u42 42),Z1773,Z1773⟩,⟨Z3318,Z6484,Z3318,Z3318⟩,⟨(R Z4475 u42 42),(R (R Z7444 u28 28) u80 80),(R Z4475 u42 42),(R Z4475 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4944 u14 14) u45 45) u90 90),(R Z7701 u88 88),(R u65 Z66 65)⟩,⟨(R Z1127 u118 118),(R (R Z5320 u48 48) u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z2183 u110 110),(R Z5782 u42 42),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3574,Z6756,Z3574,Z3574⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z5029 u14 14) u45 45) u48 48),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1388,(R Z5421 u42 42),Z1388,Z1388⟩,⟨(R Z2556 u117 117),Z5998,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3861,Z6865,Z3861,Z3861⟩⟩,⟨⟨Z629,(R Z5115 u84 84),Z629,Z629⟩,⟨Z1598,Z5527,Z1598,Z1598⟩,⟨(R u121 Z2962 121),(R (R Z6306 u80 80) u88 88),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4227 u48 48),Z7207,(R Z4227 u48 48),(R Z4227 u48 48)⟩⟩,⟨⟨Z887,Z5216,Z887,Z887⟩,⟨(R (R Z1841 u40 40) u52 52),(R Z5636 u48 48),(R (R Z1841 u40 40) u52 52),(R (R Z1841 u40 40) u52 52)⟩,⟨Z3357,(R Z6536 u28 28),Z3357,Z3357⟩,⟨(R Z4567 u42 42),(R Z7500 u119 119),(R Z4567 u42 42),(R Z4567 u42 42)⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4962 u14 14) u117 117),(R Z7750 u28 28),Z141⟩,⟨(R (R Z1177 u88 88) u119 119),(R Z5346 u90 90),(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨(R (R Z2267 u12 12) u48 48),(R Z5810 u107 107),(R (R Z2267 u12 12) u48 48),(R (R Z2267 u12 12) u48 48)⟩,⟨Z3619,(R Z6787 u80 80),Z3619,Z3619⟩⟩,⟨⟨(R u65 Z418 65),(R Z5049 u14 14),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5444 u42 42),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),(R Z6060 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨(R (R Z4051 u14 14) u84 84),Z6964,(R (R Z4051 u14 14) u84 84),(R (R Z4051 u14 14) u84 84)⟩⟩,⟨⟨(R Z703 u110 110),(R (R (R Z5148 u42 42) u84 84) u107 107),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),(R Z5560 u45 45),(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z3034 57),(R Z6360 u88 88),(R u57 Z3034 57),(R u57 Z3034 57)⟩,⟨(R (R Z4286 u48 48) u90 90),Z7268,(R (R Z4286 u48 48) u90 90),(R (R Z4286 u48 48) u90 90)⟩⟩,⟨⟨Z932,Z5242,Z932,Z932⟩,⟨(R u104 Z1862 104),(R Z5667 u42 42),(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨Z3417,(R Z6626 u119 119),Z3417,Z3417⟩,⟨(R Z4643 u45 45),(R Z7524 u28 28),(R Z4643 u45 45),(R Z4643 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4904 u14 14) u84 84),(R Z7590 u28 28),(R u65 Z21 65)⟩,⟨Z1032,(R Z5280 u107 107),Z1032,Z1032⟩,⟨(R u7 Z1996 7),(R Z5694 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3503,(R Z6716 u80 80),Z3503,Z3503⟩⟩,⟨⟨Z294,(R Z4986 u14 14),Z294,Z294⟩,⟨(R u121 Z1279 121),(R (R Z5381 u42 42) u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2425 u45 45) u48 48),(R Z5845 u48 48),(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3775,(R Z6818 u88 88),Z3775,Z3775⟩⟩,⟨⟨(R Z514 u12 12),(R (R Z5076 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1547 u90 90),(R (R Z5484 u45 45) u117 117),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6188,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨(R Z4119 u14 14),(R Z7120 u88 88),(R Z4119 u14 14),(R Z4119 u14 14)⟩⟩,⟨⟨(R (R Z779 u12 12) u14 14),(R (R (R Z5174 u48 48) u84 84) u117 117),(R (R Z779 u12 12) u14 14),(R (R Z779 u12 12) u14 14)⟩,⟨Z1746,(R Z5591 u48 48),Z1746,Z1746⟩,⟨(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),Z6434,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨Z4422,(R Z7404 u80 80),Z4422,Z4422⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4929 u14 14) u45 45),(R Z7645 u28 28),(R u1 Z38 1)⟩,⟨Z1079,Z5302,Z1079,Z1079⟩,⟨(R u57 Z2097 57),(R (R Z5762 u42 42) u45 45),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3534,(R Z6737 u88 88),Z3534,Z3534⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5015 u14 14) u42 42),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1370,(R (R Z5401 u48 48) u90 90),Z1370,Z1370⟩,⟨(R (R (R Z2503 u80 80) u110 110) u128 128),Z5964,(R (R (R Z2503 u80 80) u110 110) u128 128),(R (R (R Z2503 u80 80) u110 110) u128 128)⟩,⟨Z3821,(R (R Z6847 u28 28) u119 119),Z3821,Z3821⟩⟩,⟨⟨(R u76 Z592 76),(R Z5097 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1583,(R Z5512 u107 107),Z1583,Z1583⟩,⟨(R u121 Z2949 121),Z6260,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4170 u84 84),(R Z7188 u80 80),(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩,⟨⟨(R u65 Z853 65),(R Z5196 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1791,(R (R Z5621 u107 107) u117 117),Z1791,Z1791⟩,⟨Z3322,(R (R Z6496 u28 28) u88 88),Z3322,Z3322⟩,⟨Z4490,(R Z7461 u80 80),Z4490,Z4490⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4948 u14 14) u90 90) u117 117),(R Z7714 u88 88),(R u65 Z70 65)⟩,⟨(R u7 Z1135 7),(R Z5328 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2194,(R (R Z5790 u45 45) u107 107),Z2194,Z2194⟩,⟨Z3589,Z6765,Z3589,Z3589⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5034 u14 14) u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1392,Z5425,Z1392,Z1392⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6008,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3866,Z6893,Z3866,Z3866⟩⟩,⟨⟨Z646,(R Z5121 u84 84),Z646,Z646⟩,⟨Z1603,(R (R Z5542 u42 42) u107 107),Z1603,Z1603⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6318 u80 80),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4239 u117 117),(R Z7217 u28 28),(R Z4239 u117 117),(R Z4239 u117 117)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5227 u45 45),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u104 Z1845 104),Z5641,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨Z3375,(R (R Z6568 u28 28) u119 119),Z3375,Z3375⟩,⟨(R (R Z4590 u45 45) u107 107),Z7506,(R (R Z4590 u45 45) u107 107),(R (R Z4590 u45 45) u107 107)⟩⟩⟩,⟨⟨⟨Z164,(R Z4967 u14 14),Z7769,Z164⟩,⟨Z1194,(R Z5351 u90 90),Z1194,Z1194⟩,⟨Z2282,(R (R Z5821 u45 45) u48 48),Z2282,Z2282⟩,⟨Z3645,(R Z6795 u88 88),Z3645,Z3645⟩⟩,⟨⟨(R u65 Z427 65),(R Z5056 u14 14),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1476,Z5448,Z1476,Z1476⟩,⟨(R u116 Z2648 116),Z6108,(R u116 Z2648 116),(R u116 Z2648 116)⟩,⟨(R Z4068 u14 14),(R Z6985 u88 88),(R Z4068 u14 14),(R Z4068 u14 14)⟩⟩,⟨⟨(R u7 Z710 7),(R (R Z5155 u42 42) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u1 Z1666 1),(R Z5565 u45 45),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z3057 121),Z6370,(R u121 Z3057 121),(R u121 Z3057 121)⟩,⟨(R Z4307 u90 90),(R Z7289 u119 119),(R Z4307 u90 90),(R Z4307 u90 90)⟩⟩,⟨⟨Z942,(R Z5249 u107 107),Z942,Z942⟩,⟨(R u38 Z1877 38),(R Z5674 u107 107),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨Z3427,Z6642,Z3427,Z3427⟩,⟨(R Z4655 u48 48),Z7535,(R Z4655 u48 48),(R Z4655 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4673,Z7548,(R u1 Z4 1)⟩,⟨(R Z967 u84 84),Z5257,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z1922 u102 102) u117 117),(R (R Z5680 u45 45) u48 48),(R (R Z1922 u102 102) u117 117),(R (R Z1922 u102 102) u117 117)⟩,⟨Z3447,Z6662,Z3447,Z3447⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4973 u14 14),Z7791,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1206 u56 56),(R Z5357 u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2289 u107 107),(R Z5827 u45 45),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3656,Z6800,Z3656,Z3656⟩⟩,⟨⟨(R (R (R Z462 u12 12) u14 14) u42 42),(R Z5061 u84 84),(R (R (R Z462 u12 12) u14 14) u42 42),(R (R (R Z462 u12 12) u14 14) u42 42)⟩,⟨Z1495,(R Z5467 u42 42),Z1495,Z1495⟩,⟨(R u116 Z2695 116),Z6124,(R u116 Z2695 116),(R u116 Z2695 116)⟩,⟨(R (R Z4084 u14 14) u42 42),Z7009,(R (R Z4084 u14 14) u42 42),(R (R Z4084 u14 14) u42 42)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z5160 u84 84) u107 107),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u65 Z1694 65),(R Z5571 u48 48),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6404,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨(R Z4331 u42 42),Z7312,(R Z4331 u42 42),(R Z4331 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4909 u14 14) u84 84),Z7597,(R u65 Z27 65)⟩,⟨Z1049,(R Z5287 u45 45),Z1049,Z1049⟩,⟨(R u71 Z2016 71),Z5701,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3515,(R Z6721 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4993 u14 14) u107 107),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5388 u90 90) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2435,Z5855,Z2435,Z2435⟩,⟨Z3783,(R Z6831 u88 88),Z3783,Z3783⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z5083 u84 84) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1560,(R (R Z5490 u48 48) u117 117),Z1560,Z1560⟩,⟨Z2839,Z6208,Z2839,Z2839⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7134 u28 28),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩,⟨⟨(R (R (R Z784 u12 12) u14 14) u48 48),(R Z5181 u84 84),(R (R (R Z784 u12 12) u14 14) u48 48),(R (R (R Z784 u12 12) u14 14) u48 48)⟩,⟨(R Z1761 u102 102),(R (R Z5608 u42 42) u107 107),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6448 u119 119),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩,⟨Z4451,(R Z7415 u80 80),Z4451,Z4451⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4936 u14 14),(R (R Z7689 u28 28) u88 88),(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5309 u117 117),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u121 Z2119 121),(R (R (R Z5770 u42 42) u48 48) u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3550,(R Z6747 u119 119),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z5021 u14 14) u45 45) u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1376,(R (R Z5408 u90 90) u117 117),Z1376,Z1376⟩,⟨(R u57 Z2516 57),Z5980,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3833,Z6853,Z3833,Z3833⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R (R Z5105 u42 42) u84 84),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨Z1589,(R Z5517 u117 117),Z1589,Z1589⟩,⟨(R u121 Z2955 121),Z6284,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4187 u84 84),(R Z7195 u80 80),(R Z4187 u84 84),(R Z4187 u84 84)⟩⟩,⟨⟨Z873,(R Z5203 u90 90),Z873,Z873⟩,⟨(R Z1817 u107 107),(R Z5627 u45 45),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z3335,(R Z6512 u88 88),Z3335,Z3335⟩,⟨Z4506,(R (R Z7485 u80 80) u119 119),Z4506,Z4506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4954 u14 14),(R Z7737 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5334 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2207,(R (R Z5797 u48 48) u107 107),Z2207,Z2207⟩,⟨Z3609,(R Z6780 u80 80),Z3609,Z3609⟩⟩,⟨⟨Z387,(R (R Z5040 u14 14) u48 48),Z387,Z387⟩,⟨(R u76 Z1439 76),(R Z5433 u42 42),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2596,(R Z6026 u119 119),Z2596,Z2596⟩,⟨Z3882,(R Z6949 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z683,(R (R Z5129 u84 84) u107 107),Z683,Z683⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5547 u42 42) u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3021 57),(R Z6336 u80 80),(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4263 u90 90),(R Z7241 u88 88),(R Z4263 u90 90),(R Z4263 u90 90)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5233,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u116 Z1852 116),(R Z5648 u117 117),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z3385,Z6592,Z3385,Z3385⟩,⟨(R Z4616 u107 107),(R Z7514 u88 88),(R Z4616 u107 107),(R Z4616 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4691,(R Z7563 u119 119),(R u1 Z12 1)⟩,⟨Z973,(R Z5271 u42 42),Z973,Z973⟩,⟨(R u46 (R u38 Z1933 38) 46),(R Z5685 u45 45),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z3472,Z6690,Z3472,Z3472⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4978 u14 14),(R Z7802 u119 119),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R (R (R Z5373 u42 42) u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u110 110),(R (R Z5833 u45 45) u117 117),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3716,(R Z6808 u28 28),Z3716,Z3716⟩⟩,⟨⟨(R u76 Z477 76),(R Z5067 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1499,(R (R Z5473 u45 45) u107 107),Z1499,Z1499⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6148,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩,⟨(R Z4099 u14 14),(R Z7084 u88 88),(R Z4099 u14 14),(R Z4099 u14 14)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5166 u45 45) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1701 65),Z5579,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z3117 116),(R Z6412 u28 28),(R u116 Z3117 116),(R u116 Z3117 116)⟩,⟨Z4374,Z7337,Z4374,Z4374⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4914 u14 14) u48 48) u84 84),Z7609,(R u65 Z31 65)⟩,⟨Z1070,(R Z5292 u48 48),Z1070,Z1070⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R (R Z5754 u42 42) u48 48) u107 107),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨Z3522,Z6727,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z315 7),(R Z4997 u14 14),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1362 u28 28),(R (R Z5392 u45 45) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2448 u107 107),(R Z5865 u117 117),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3789,(R (R Z6838 u88 88) u119 119),Z3789,Z3789⟩⟩,⟨⟨(R u76 Z576 76),(R Z5088 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1566,Z5497,Z1566,Z1566⟩,⟨(R Z2848 u56 56),(R Z6232 u119 119),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7155,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨(R u1 Z823 1),(R Z5186 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1765,(R Z5612 u42 42),Z1765,Z1765⟩,⟨(R Z3260 u128 128),Z6460,(R Z3260 u128 128),(R Z3260 u128 128)⟩,⟨Z4467,(R (R Z7436 u80 80) u88 88),Z4467,Z4467⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4940 u14 14) u90 90),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u65 Z63 65)⟩,⟨(R (R Z1124 u88 88) u118 118),(R (R Z5317 u42 42) u90 90),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2164,(R Z5777 u42 42),Z2164,Z2164⟩,⟨Z3568,(R Z6753 u88 88),Z3568,Z3568⟩⟩,⟨⟨(R u71 Z332 71),(R (R (R Z5025 u14 14) u107 107) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1384,(R (R Z5414 u90 90) u117 117),Z1384,Z1384⟩,⟨(R u121 Z2542 121),(R Z5990 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3858,Z6860,Z3858,Z3858⟩⟩,⟨⟨(R (R Z623 u14 14) u45 45),(R Z5110 u84 84),(R (R Z623 u14 14) u45 45),(R (R Z623 u14 14) u45 45)⟩,⟨Z1594,(R Z5524 u45 45),Z1594,Z1594⟩,⟨(R u121 Z2959 121),(R Z6298 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩,⟨(R Z4218 u107 107),Z7203,(R Z4218 u107 107),(R Z4218 u107 107)⟩⟩,⟨⟨Z881,(R Z5213 u107 107),Z881,Z881⟩,⟨Z1827,(R Z5632 u48 48),Z1827,Z1827⟩,⟨Z3352,(R Z6524 u88 88),Z3352,Z3352⟩,⟨(R (R Z4559 u42 42) u45 45),Z7493,(R (R Z4559 u42 42) u45 45),(R (R Z4559 u42 42) u45 45)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4959 u14 14) u48 48),(R Z7745 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u71 Z1167 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R Z5806 u107 107),Z2242,Z2242⟩,⟨Z3614,(R Z6784 u80 80),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z398 1),(R Z5045 u14 14),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1461,Z5437,Z1461,Z1461⟩,⟨Z2626,Z6048,Z2626,Z2626⟩,⟨(R Z3903 u84 84),Z6955,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R (R Z700 u80 80) u110 110),(R (R Z5134 u84 84) u117 117),(R (R Z700 u80 80) u110 110),(R (R Z700 u80 80) u110 110)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z5554 u107 107),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u57 Z3031 57),Z6352,(R u57 Z3031 57),(R u57 Z3031 57)⟩,⟨(R (R Z4275 u42 42) u90 90),(R Z7253 u28 28),(R (R Z4275 u42 42) u90 90),(R (R Z4275 u42 42) u90 90)⟩⟩,⟨⟨Z922,(R Z5239 u45 45),Z922,Z922⟩,⟨(R u116 Z1858 116),(R (R Z5664 u42 42) u45 45),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z3412,Z6614,Z3412,Z3412⟩,⟨(R Z4627 u45 45),(R (R Z7521 u88 88) u119 119),(R Z4627 u45 45),(R Z4627 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4707,(R Z7584 u88 88),(R u1 Z18 1)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z5276 u42 42),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u7 Z1992 7),(R (R Z5689 u48 48) u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3498,Z6713,Z3498,Z3498⟩⟩,⟨⟨(R Z268 u14 14),(R (R Z4983 u14 14) u45 45),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R u121 Z1274 121),(R (R Z5377 u42 42) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2401,(R (R Z5839 u48 48) u117 117),Z2401,Z2401⟩,⟨Z3754,Z6812,Z3754,Z3754⟩⟩,⟨⟨(R Z491 u90 90),(R Z5072 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u126 Z1541 126),(R Z5480 u107 107),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2735,Z6178,Z2735,Z2735⟩,⟨(R (R Z4107 u14 14) u117 117),Z7099,(R (R Z4107 u14 14) u117 117),(R (R Z4107 u14 14) u117 117)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z5171 u45 45) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1712,Z5586,Z1712,Z1712⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6422,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,⟨Z4403,(R Z7398 u80 80),Z4403,Z4403⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4921 u14 14) u90 90),(R Z7636 u88 88),Z35⟩,⟨(R Z1075 u117 117),Z5298,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5759 u42 42) u107 107),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨Z3528,(R Z6733 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z5012 u14 14) u42 42) u107 107),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1366 u28 28),(R (R Z5397 u48 48) u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2452 u107 107),Z5958,(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3806,(R Z6842 u28 28),Z3806,Z3806⟩⟩,⟨⟨(R u76 Z586 76),(R (R Z5094 u45 45) u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1580,(R Z5505 u117 117),Z1580,Z1580⟩,⟨(R u57 Z2946 57),Z6248,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4165 u84 84),Z7179,(R Z4165 u84 84),(R Z4165 u84 84)⟩⟩,⟨⟨(R u65 Z847 65),(R Z5193 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1782,(R (R Z5617 u45 45) u107 107),Z1782,Z1782⟩,⟨Z3319,(R Z6490 u119 119),Z3319,Z3319⟩,⟨(R Z4478 u107 107),(R (R Z7446 u28 28) u80 80),(R Z4478 u107 107),(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4945 u14 14) u48 48) u90 90),(R Z7705 u88 88),(R u65 Z67 65)⟩,⟨(R (R Z1128 u88 88) u118 118),(R Z5321 u90 90),(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨(R Z2185 u110 110),(R (R Z5784 u42 42) u117 117),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3575,Z6757,Z3575,Z3575⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5030 u14 14) u45 45),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1389,(R Z5422 u107 107),Z1389,Z1389⟩,⟨Z2560,Z6000,Z2560,Z2560⟩,⟨Z3862,Z6870,Z3862,Z3862⟩⟩,⟨⟨Z632,(R (R Z5117 u42 42) u84 84),Z632,Z632⟩,⟨Z1600,(R Z5528 u117 117),Z1600,Z1600⟩,⟨(R u121 Z2963 121),(R (R Z6308 u80 80) u88 88),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨Z4229,Z7211,Z4229,Z4229⟩⟩,⟨⟨Z888,Z5221,Z888,Z888⟩,⟨(R Z1842 u52 52),(R Z5637 u48 48),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z3359,(R Z6538 u28 28),Z3359,Z3359⟩,⟨(R Z4571 u42 42),(R Z7502 u28 28),(R Z4571 u42 42),(R Z4571 u42 42)⟩⟩⟩,⟨⟨⟨Z160,(R Z4964 u14 14),(R Z7751 u28 28),Z160⟩,⟨Z1184,(R Z5347 u90 90),Z1184,Z1184⟩,⟨Z2279,(R Z5816 u107 107),Z2279,Z2279⟩,⟨Z3620,(R (R Z6792 u80 80) u119 119),Z3620,Z3620⟩⟩,⟨⟨(R u65 Z421 65),(R Z5050 u14 14),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5445 u107 107),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2637 u52 52),Z6068,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨(R Z4055 u14 14),(R Z6972 u28 28),(R Z4055 u14 14),(R Z4055 u14 14)⟩⟩,⟨⟨(R (R Z704 u80 80) u110 110),(R (R (R Z5150 u42 42) u48 48) u84 84),(R (R Z704 u80 80) u110 110),(R (R Z704 u80 80) u110 110)⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),(R Z5561 u45 45),(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u121 Z3045 121),(R Z6362 u28 28),(R u121 Z3045 121),(R u121 Z3045 121)⟩,⟨(R Z4291 u90 90),Z7269,(R Z4291 u90 90),(R Z4291 u90 90)⟩⟩,⟨⟨Z935,(R Z5243 u117 117),Z935,Z935⟩,⟨(R u116 (R u104 Z1863 104) 116),(R (R Z5668 u42 42) u117 117),(R u116 (R u104 Z1863 104) 116),(R u116 (R u104 Z1863 104) 116)⟩,⟨Z3422,(R Z6628 u119 119),Z3422,Z3422⟩,⟨(R Z4644 u45 45),(R Z7527 u28 28),(R Z4644 u45 45),(R Z4644 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4905 u14 14) u84 84) u90 90),(R Z7591 u28 28),(R u65 Z22 65)⟩,⟨Z1038,(R Z5283 u107 107),Z1038,Z1038⟩,⟨(R u7 Z1997 7),Z5696,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3505,Z6717,Z3505,Z3505⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4987 u14 14) u117 117),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1282 u90 90),(R (R (R Z5382 u45 45) u90 90) u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2427 u45 45),(R (R Z5848 u48 48) u117 117),(R Z2427 u45 45),(R Z2427 u45 45)⟩,⟨Z3776,(R Z6819 u28 28),Z3776,Z3776⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5078 u42 42) u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1553,(R Z5486 u45 45),Z1553,Z1553⟩,⟨(R Z2745 u61 61),(R Z6192 u88 88),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z4120 u14 14),(R Z7121 u88 88),(R Z4120 u14 14),(R Z4120 u14 14)⟩⟩,⟨⟨(R (R (R Z780 u12 12) u14 14) u48 48),(R (R Z5176 u48 48) u84 84),(R (R (R Z780 u12 12) u14 14) u48 48),(R (R (R Z780 u12 12) u14 14) u48 48)⟩,⟨Z1752,Z5592,Z1752,Z1752⟩,⟨Z3211,Z6436,Z3211,Z3211⟩,⟨(R Z4429 u42 42),(R Z7407 u80 80),(R Z4429 u42 42),(R Z4429 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4930 u14 14) u48 48),Z7656,(R u1 Z39 1)⟩,⟨Z1082,(R Z5303 u117 117),Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R (R (R Z5764 u42 42) u45 45) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3545,(R Z6738 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z5016 u14 14) u42 42),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1372,(R (R Z5402 u48 48) u90 90),Z1372,Z1372⟩,⟨Z2507,Z5968,Z2507,Z2507⟩,⟨Z3823,Z6848,Z3823,Z3823⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R Z5098 u84 84) u117 117),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨Z1584,(R Z5513 u45 45),Z1584,Z1584⟩,⟨(R u121 Z2950 121),Z6264,(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨(R Z4171 u84 84),(R Z7189 u80 80),(R Z4171 u84 84),(R Z4171 u84 84)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5198 u42 42) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1813 u107 107),(R Z5623 u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z3323,(R Z6500 u88 88),Z3323,Z3323⟩,⟨Z4492,(R Z7464 u80 80),Z4492,Z4492⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4950 u14 14) u90 90),(R (R Z7717 u88 88) u119 119),(R u65 Z71 65)⟩,⟨(R u7 Z1137 7),(R (R Z5330 u42 42) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2196,(R (R Z5791 u45 45) u107 107),Z2196,Z2196⟩,⟨Z3591,Z6766,Z3591,Z3591⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z5035 u14 14) u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1393,Z5426,Z1393,Z1393⟩,⟨(R (R Z2584 u52 52) u58 58),Z6014,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3868,(R Z6902 u80 80),Z3868,Z3868⟩⟩,⟨⟨Z647,(R Z5122 u84 84),Z647,Z647⟩,⟨Z1604,(R (R Z5543 u42 42) u45 45),Z1604,Z1604⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6320 u80 80),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,⟨Z4246,Z7223,Z4246,Z4246⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5228 u48 48),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1848,Z5642,Z1848,Z1848⟩,⟨Z3376,Z6572,Z3376,Z3376⟩,⟨(R (R Z4594 u48 48) u107 107),Z7508,(R (R Z4594 u48 48) u107 107),(R (R Z4594 u48 48) u107 107)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4969 u14 14) u42 42),Z7772,(R Z166 u12 12)⟩,⟨Z1196,(R (R Z5353 u42 42) u90 90),Z1196,Z1196⟩,⟨(R u76 Z2283 76),(R (R Z5822 u45 45) u48 48),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3647,(R Z6796 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5057 u84 84) u90 90),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1479,Z5453,Z1479,Z1479⟩,⟨(R u116 Z2649 116),(R Z6112 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨(R Z4071 u14 14),(R Z6988 u88 88),(R Z4071 u14 14),(R Z4071 u14 14)⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5156 u42 42) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1668 1),(R Z5566 u48 48),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z3059 121),Z6374,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4311 u90 90),(R Z7298 u80 80),(R Z4311 u90 90),(R Z4311 u90 90)⟩⟩,⟨⟨Z943,(R Z5250 u45 45),Z943,Z943⟩,⟨(R Z1897 u45 45),(R Z5675 u107 107),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z3428,Z6644,Z3428,Z3428⟩,⟨(R (R Z4659 u48 48) u117 117),Z7536,(R (R Z4659 u48 48) u117 117),(R (R Z4659 u48 48) u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4675,Z7549,(R u1 Z5 1)⟩,⟨(R Z968 u84 84),(R (R Z5268 u42 42) u107 107),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1923 u117 117),(R Z5681 u45 45),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3469,Z6664,Z3469,Z3469⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4974 u14 14),(R Z7793 u119 119),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1207 u56 56),(R Z5358 u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2334,(R (R Z5828 u45 45) u117 117),Z2334,Z2334⟩,⟨Z3658,Z6802,Z3658,Z3658⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z5063 u42 42) u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1496,(R Z5468 u42 42),Z1496,Z1496⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z6128 u88 88),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,⟨(R (R Z4091 u14 14) u45 45),Z7045,(R (R Z4091 u14 14) u45 45),(R (R Z4091 u14 14) u45 45)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5163 u84 84) u107 107),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1695 65),Z5572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6406 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨Z4347,(R Z7319 u119 119),Z4347,Z4347⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4911 u14 14) u42 42) u84 84),Z7601,(R u65 Z28 65)⟩,⟨Z1050,(R (R Z5288 u45 45) u117 117),Z1050,Z1050⟩,⟨(R u71 Z2018 71),(R Z5703 u117 117),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3517,Z6723,Z3517,Z3517⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4994 u14 14) u45 45),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R (R Z5389 u90 90) u107 107),Z1341,Z1341⟩,⟨Z2437,(R Z5859 u117 117),Z2437,Z2437⟩,⟨Z3784,(R Z6832 u88 88),Z3784,Z3784⟩⟩,⟨⟨(R Z545 u107 107),(R (R (R Z5084 u84 84) u90 90) u117 117),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1562,(R Z5492 u48 48),Z1562,Z1562⟩,⟨Z2840,Z6212,Z2840,Z2840⟩,⟨(R Z4139 u84 84),(R (R Z7136 u28 28) u119 119),(R Z4139 u84 84),(R Z4139 u84 84)⟩⟩,⟨⟨Z811,(R Z5182 u84 84),Z811,Z811⟩,⟨Z1762,(R (R Z5609 u42 42) u45 45),Z1762,Z1762⟩,⟨Z3256,(R Z6450 u88 88),Z3256,Z3256⟩,⟨(R Z4453 u117 117),(R Z7416 u80 80),(R Z4453 u117 117),(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4937 u14 14) u90 90),(R (R Z7690 u28 28) u88 88),(R u1 Z44 1)⟩,⟨Z1107,Z5312,Z1107,Z1107⟩,⟨(R u121 Z2126 121),(R (R Z5772 u42 42) u48 48),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3563,(R Z6749 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R u71 Z329 71),(R (R (R Z5022 u14 14) u48 48) u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1377,(R Z5410 u90 90),Z1377,Z1377⟩,⟨(R u57 Z2518 57),Z5984,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3835,Z6856,Z3835,Z3835⟩⟩,⟨⟨Z599,(R (R Z5107 u45 45) u84 84),Z599,Z599⟩,⟨Z1590,Z5519,Z1590,Z1590⟩,⟨(R u121 Z2956 121),(R Z6292 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4191 u90 90),(R Z7198 u80 80),(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩,⟨⟨Z875,(R Z5206 u90 90),Z875,Z875⟩,⟨Z1818,(R (R Z5628 u45 45) u117 117),Z1818,Z1818⟩,⟨Z3339,(R Z6518 u88 88),Z3339,Z3339⟩,⟨Z4508,Z7489,Z4508,Z4508⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4956 u14 14) u42 42),(R (R Z7740 u28 28) u119 119),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5339 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2209,(R (R (R Z5798 u48 48) u107 107) u117 117),Z2209,Z2209⟩,⟨Z3610,(R Z6781 u80 80),Z3610,Z3610⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5041 u14 14) u48 48),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5434 u107 107),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u116 Z2602 116),(R Z6028 u119 119),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3883,Z6951,Z3883,Z3883⟩⟩,⟨⟨Z684,(R (R Z5130 u45 45) u84 84),Z684,Z684⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5549 u42 42),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3022 57),(R Z6338 u80 80),(R u57 Z3022 57),(R u57 Z3022 57)⟩,⟨(R Z4266 u90 90),(R Z7244 u88 88),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩,⟨⟨Z917,Z5234,Z917,Z917⟩,⟨(R u104 Z1855 104),(R Z5649 u117 117),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨Z3386,(R Z6600 u119 119),Z3386,Z3386⟩,⟨(R (R Z4621 u45 45) u48 48),(R Z7515 u88 88),(R (R Z4621 u45 45) u48 48),(R (R Z4621 u45 45) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4695 u117 117),(R Z7568 u28 28),(R u1 Z13 1)⟩,⟨Z976,(R Z5272 u42 42),Z976,Z976⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z5686 u45 45),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨Z3473,(R Z6700 u119 119),Z3473,Z3473⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4979 u14 14),(R Z7814 u119 119),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5374 u42 42) u45 45) u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2344 u110 110),(R (R Z5834 u45 45) u117 117),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3725,Z6809,Z3725,Z3725⟩⟩,⟨⟨(R u76 Z479 76),(R Z5068 u84 84),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u126 Z1530 126),(R (R Z5474 u48 48) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z6168 u119 119),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,⟨(R Z4100 u14 14),Z7087,(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5167 u45 45) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1703 65),Z5580,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z3120 u128 128),Z6416,(R Z3120 u128 128),(R Z3120 u128 128)⟩,⟨(R Z4383 u42 42),(R Z7353 u28 28),(R Z4383 u42 42),(R Z4383 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4915 u14 14) u84 84),Z7614,(R u65 Z32 65)⟩,⟨(R Z1072 u117 117),(R (R Z5294 u48 48) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5755 u42 42) u107 107),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨Z3524,(R Z6730 u119 119),Z3524,Z3524⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4998 u14 14) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1363 u28 28),(R (R (R Z5393 u45 45) u90 90) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2449 u107 107),Z5868,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3801,(R Z6839 u28 28),Z3801,Z3801⟩⟩,⟨⟨(R u76 Z580 76),(R Z5089 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1572,Z5498,Z1572,Z1572⟩,⟨(R Z2850 u56 56),(R Z6236 u80 80),(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨(R (R Z4159 u45 45) u84 84),Z7167,(R (R Z4159 u45 45) u84 84),(R (R Z4159 u45 45) u84 84)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5188 u84 84) u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1770,(R (R Z5613 u42 42) u117 117),Z1770,Z1770⟩,⟨(R (R Z3261 u119 119) u128 128),Z6468,(R (R Z3261 u119 119) u128 128),(R (R Z3261 u119 119) u128 128)⟩,⟨(R Z4473 u42 42),(R (R Z7437 u80 80) u88 88),(R Z4473 u42 42),(R Z4473 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4942 u14 14) u42 42) u90 90),(R Z7697 u88 88),(R u65 Z64 65)⟩,⟨(R (R Z1125 u88 88) u118 118),(R (R Z5318 u90 90) u107 107),(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2171,(R Z5778 u42 42),Z2171,Z2171⟩,⟨Z3570,(R Z6754 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z5027 u14 14) u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1386,(R Z5417 u90 90),Z1386,Z1386⟩,⟨(R u121 Z2547 121),(R Z5992 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3859,(R Z6862 u119 119),Z3859,Z3859⟩⟩,⟨⟨(R Z625 u45 45),(R (R Z5111 u84 84) u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1595,(R Z5525 u48 48),Z1595,Z1595⟩,⟨(R u121 Z2960 121),(R Z6300 u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩,⟨(R Z4223 u45 45),(R Z7204 u88 88),(R Z4223 u45 45),(R Z4223 u45 45)⟩⟩,⟨⟨Z882,(R Z5214 u45 45),Z882,Z882⟩,⟨Z1833,(R Z5633 u48 48),Z1833,Z1833⟩,⟨Z3353,(R (R Z6530 u88 88) u119 119),Z3353,Z3353⟩,⟨(R (R Z4560 u42 42) u45 45),Z7494,(R (R Z4560 u42 42) u45 45),(R (R Z4560 u42 42) u45 45)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4960 u14 14),(R (R Z7747 u28 28) u119 119),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1169 71),(R (R Z5344 u45 45) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2250,(R (R Z5807 u107 107) u117 117),Z2250,Z2250⟩,⟨Z3615,(R Z6785 u80 80),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z402 1),(R Z5046 u14 14),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1464,Z5438,Z1464,Z1464⟩,⟨Z2632,Z6052,Z2632,Z2632⟩,⟨(R Z3935 u42 42),(R Z6961 u28 28),(R Z3935 u42 42),(R Z3935 u42 42)⟩⟩,⟨⟨(R (R Z701 u80 80) u110 110),(R Z5136 u84 84),(R (R Z701 u80 80) u110 110),(R (R Z701 u80 80) u110 110)⟩,⟨(R (R Z1655 u80 80) u128 128),(R Z5558 u107 107),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u57 Z3032 57),Z6356,(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4281 u45 45) u90 90),Z7262,(R (R Z4281 u45 45) u90 90),(R (R Z4281 u45 45) u90 90)⟩⟩,⟨⟨Z924,(R Z5240 u48 48),Z924,Z924⟩,⟨(R u116 Z1860 116),(R (R Z5665 u42 42) u48 48),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z3413,Z6618,Z3413,Z3413⟩,⟨(R Z4631 u45 45),(R Z7522 u28 28),(R Z4631 u45 45),(R Z4631 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4715 u117 117),(R Z7588 u28 28),(R u65 Z19 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5278 u48 48) u107 107),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u7 Z1993 7),(R Z5691 u48 48),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3500,Z6714,Z3500,Z3500⟩⟩,⟨⟨Z287,(R (R Z4984 u14 14) u48 48),Z287,Z287⟩,⟨(R u121 Z1276 121),(R (R (R Z5378 u42 42) u90 90) u117 117),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2418,(R Z5841 u48 48),Z2418,Z2418⟩,⟨Z3756,Z6814,Z3756,Z3756⟩⟩,⟨⟨Z493,(R (R Z5073 u84 84) u90 90),Z493,Z493⟩,⟨(R u126 Z1542 126),(R (R Z5481 u45 45) u48 48),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6180,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨(R Z4115 u14 14),Z7100,(R Z4115 u14 14),(R Z4115 u14 14)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5172 u48 48) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u38 Z1724 38),(R Z5588 u42 42),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u126 Z3199 126),Z6424,(R u126 Z3199 126),(R u126 Z3199 126)⟩,⟨(R Z4407 u117 117),(R (R Z7400 u80 80) u88 88),(R Z4407 u117 117),(R Z4407 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4925 u14 14),(R Z7639 u88 88),(R u1 Z36 1)⟩,⟨Z1076,(R Z5299 u117 117),Z1076,Z1076⟩,⟨(R u104 (R Z2078 u102 102) 104),(R (R Z5760 u42 42) u107 107),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨Z3530,Z6734,Z3530,Z3530⟩⟩,⟨⟨(R u71 Z320 71),(R (R (R Z5013 u14 14) u42 42) u45 45),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1368,(R (R Z5398 u48 48) u90 90),Z1368,Z1368⟩,⟨(R Z2453 u107 107),Z5960,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3809,(R Z6844 u28 28),Z3809,Z3809⟩⟩,⟨⟨(R u76 Z587 76),(R (R Z5095 u48 48) u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1581,Z5509,Z1581,Z1581⟩,⟨(R u57 Z2947 57),(R Z6252 u88 88),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4167 u84 84),Z7184,(R Z4167 u84 84),(R Z4167 u84 84)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5194 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1787,(R (R Z5618 u48 48) u107 107),Z1787,Z1787⟩,⟨Z3320,(R Z6492 u119 119),Z3320,Z3320⟩,⟨(R Z4483 u45 45),(R (R (R Z7452 u28 28) u80 80) u119 119),(R Z4483 u45 45),(R Z4483 u45 45)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4946 u14 14) u90 90),(R Z7708 u88 88),(R u65 Z68 65)⟩,⟨Z1129,(R Z5326 u90 90),Z1129,Z1129⟩,⟨(R Z2187 u110 110),(R Z5788 u42 42),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3577,Z6761,Z3577,Z3577⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5031 u14 14) u45 45),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1390,(R Z5423 u45 45),Z1390,Z1390⟩,⟨Z2570,Z6002,Z2570,Z2570⟩,⟨Z3863,(R Z6873 u119 119),Z3863,Z3863⟩⟩,⟨⟨Z635,(R (R Z5118 u84 84) u107 107),Z635,Z635⟩,⟨Z1601,Z5530,Z1601,Z1601⟩,⟨(R u121 Z2964 121),(R (R Z6312 u28 28) u80 80),(R u121 Z2964 121),(R u121 Z2964 121)⟩,⟨Z4231,Z7212,Z4231,Z4231⟩⟩,⟨⟨Z897,Z5223,Z897,Z897⟩,⟨(R (R Z1843 u40 40) u52 52),Z5638,(R (R Z1843 u40 40) u52 52),(R (R Z1843 u40 40) u52 52)⟩,⟨Z3372,(R Z6542 u28 28),Z3372,Z3372⟩,⟨(R (R Z4575 u42 42) u117 117),Z7503,(R (R Z4575 u42 42) u117 117),(R (R Z4575 u42 42) u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R Z4965 u14 14),(R (R Z7753 u28 28) u119 119),(R Z162 u12 12)⟩,⟨Z1187,(R (R Z5348 u90 90) u117 117),Z1187,Z1187⟩,⟨Z2280,(R (R Z5817 u45 45) u48 48),Z2280,Z2280⟩,⟨Z3642,Z6793,Z3642,Z3642⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5052 u14 14) u117 117),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5446 u45 45),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2639,(R Z6100 u119 119),Z2639,Z2639⟩,⟨(R (R Z4059 u14 14) u90 90),Z6978,(R (R Z4059 u14 14) u90 90),(R (R Z4059 u14 14) u90 90)⟩⟩,⟨⟨Z705,(R (R Z5151 u42 42) u84 84),Z705,Z705⟩,⟨Z1659,(R (R Z5562 u45 45) u117 117),Z1659,Z1659⟩,⟨(R u121 Z3048 121),(R Z6364 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩,⟨(R Z4292 u90 90),Z7274,(R Z4292 u90 90),(R Z4292 u90 90)⟩⟩,⟨⟨Z938,Z5245,Z938,Z938⟩,⟨Z1871,(R Z5670 u42 42),Z1871,Z1871⟩,⟨Z3424,Z6632,Z3424,Z3424⟩,⟨(R Z4650 u48 48),Z7531,(R Z4650 u48 48),(R Z4650 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4906 u14 14) u84 84),(R Z7593 u28 28),(R u65 Z23 65)⟩,⟨Z1044,(R Z5284 u107 107),Z1044,Z1044⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5697,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨Z3506,Z6718,Z3506,Z3506⟩⟩,⟨⟨(R Z296 u102 102),(R Z4989 u14 14),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z5383 u48 48) u90 90) u107 107),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2429,(R (R Z5849 u48 48) u117 117),Z2429,Z2429⟩,⟨Z3778,Z6823,Z3778,Z3778⟩⟩,⟨⟨(R Z518 u12 12),(R (R (R Z5080 u45 45) u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1554,(R Z5487 u45 45),Z1554,Z1554⟩,⟨Z2836,(R Z6196 u28 28),Z2836,Z2836⟩,⟨(R Z4121 u84 84),(R Z7128 u28 28),(R Z4121 u84 84),(R Z4121 u84 84)⟩⟩,⟨⟨(R (R (R Z781 u12 12) u14 14) u48 48),(R (R Z5177 u48 48) u84 84),(R (R (R Z781 u12 12) u14 14) u48 48),(R (R (R Z781 u12 12) u14 14) u48 48)⟩,⟨Z1758,Z5593,Z1758,Z1758⟩,⟨Z3231,Z6438,Z3231,Z3231⟩,⟨(R Z4431 u42 42),(R (R Z7412 u80 80) u88 88),(R Z4431 u42 42),(R Z4431 u42 42)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4931 u14 14),Z7660,(R u1 Z40 1)⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨(R (R Z2105 u42 42) u45 45),(R (R Z5766 u42 42) u45 45),(R (R Z2105 u42 42) u45 45),(R (R Z2105 u42 42) u45 45)⟩,⟨Z3546,Z6739,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5017 u14 14) u42 42) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1373,(R Z5403 u90 90),Z1373,Z1373⟩,⟨(R u57 Z2509 57),(R Z5970 u80 80),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3824,Z6849,Z3824,Z3824⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R Z5101 u84 84),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨Z1585,(R Z5514 u48 48),Z1585,Z1585⟩,⟨(R u121 Z2952 121),Z6268,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4182 u84 84),(R (R Z7191 u80 80) u88 88),(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5200 u45 45) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1814,(R Z5624 u107 107),Z1814,Z1814⟩,⟨Z3324,(R Z6502 u88 88),Z3324,Z3324⟩,⟨Z4494,(R (R Z7467 u80 80) u119 119),Z4494,Z4494⟩⟩⟩,⟨⟨⟨Z87,(R (R Z4951 u14 14) u90 90),(R Z7727 u88 88),Z87⟩,⟨(R u7 Z1139 7),(R (R Z5331 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2198,(R (R Z5794 u45 45) u107 107),Z2198,Z2198⟩,⟨Z3593,(R Z6768 u88 88),Z3593,Z3593⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5036 u14 14) u48 48),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u76 Z1426 76),Z5429,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6016,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3875,Z6909,Z3875,Z3875⟩⟩,⟨⟨Z649,(R (R Z5123 u84 84) u117 117),Z649,Z649⟩,⟨Z1605,(R (R Z5544 u42 42) u48 48),Z1605,Z1605⟩,⟨Z3018,(R Z6322 u80 80),Z3018,Z3018⟩,⟨Z4247,Z7224,Z4247,Z4247⟩⟩,⟨⟨(R Z913 u84 84),Z5229,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1849 104),(R Z5643 u117 117),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z3378,Z6576,Z3378,Z3378⟩,⟨(R Z4602 u107 107),(R Z7511 u119 119),(R Z4602 u107 107),(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z4970 u14 14) u107 107),(R Z7775 u119 119),(R Z190 u84 84)⟩,⟨Z1199,(R (R Z5354 u90 90) u107 107),Z1199,Z1199⟩,⟨(R u76 Z2284 76),(R Z5823 u45 45),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3649,Z6797,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z430 65),(R Z5058 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1481,(R (R Z5464 u42 42) u107 107),Z1481,Z1481⟩,⟨(R Z2665 u119 119),Z6114,(R Z2665 u119 119),(R Z2665 u119 119)⟩,⟨(R (R Z4081 u14 14) u42 42),(R Z6993 u28 28),(R (R Z4081 u14 14) u42 42),(R (R Z4081 u14 14) u42 42)⟩⟩,⟨⟨(R u7 Z714 7),(R (R (R Z5157 u45 45) u84 84) u107 107),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u1 Z1672 1),(R Z5567 u48 48),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z3069 u107 107),Z6386,(R Z3069 u107 107),(R Z3069 u107 107)⟩,⟨Z4319,Z7307,Z4319,Z4319⟩⟩,⟨⟨Z954,Z5252,Z954,Z954⟩,⟨(R Z1919 u102 102),(R (R Z5676 u107 107) u117 117),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z3441,(R Z6650 u119 119),Z3441,Z3441⟩,⟨(R Z4666 u48 48),Z7539,(R Z4666 u48 48),(R Z4666 u48 48)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4679 u117 117),(R Z7551 u119 119),(R u1 Z6 1)⟩,⟨Z969,(R (R Z5269 u42 42) u45 45),Z969,Z969⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5682 u45 45),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z3470,(R Z6670 u119 119),Z3470,Z3470⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4975 u14 14) u117 117),Z7797,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1235,(R Z5361 u90 90),Z1235,Z1235⟩,⟨Z2336,(R Z5830 u45 45),Z2336,Z2336⟩,⟨Z3663,(R Z6805 u119 119),Z3663,Z3663⟩⟩,⟨⟨(R u76 Z470 76),(R (R Z5065 u45 45) u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1497,(R (R Z5469 u42 42) u117 117),Z1497,Z1497⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6136,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,⟨(R (R Z4092 u14 14) u45 45),(R Z7075 u80 80),(R (R Z4092 u14 14) u45 45),(R (R Z4092 u14 14) u45 45)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z5164 u84 84) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),Z5575,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6408 u88 88),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨Z4351,(R Z7322 u28 28),Z4351,Z4351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4912 u14 14) u84 84) u107 107),Z7605,(R u65 Z29 65)⟩,⟨Z1051,(R Z5290 u45 45),Z1051,Z1051⟩,⟨(R u71 Z2021 71),Z5707,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3519,Z6724,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4995 u14 14) u48 48),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1355,(R (R (R Z5390 u45 45) u48 48) u90 90),Z1355,Z1355⟩,⟨Z2441,Z5862,Z2441,Z2441⟩,⟨Z3786,(R Z6833 u88 88),Z3786,Z3786⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5086 u84 84) u90 90),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1563,(R Z5493 u48 48),Z1563,Z1563⟩,⟨Z2842,Z6222,Z2842,Z2842⟩,⟨(R Z4142 u84 84),Z7145,(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5183 u84 84) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1763 u102 102),(R (R Z5610 u42 42) u48 48),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R (R Z3258 u119 119) u128 128),(R Z6452 u88 88),(R (R Z3258 u119 119) u128 128),(R (R Z3258 u119 119) u128 128)⟩,⟨(R Z4455 u117 117),(R Z7419 u80 80),(R Z4455 u117 117),(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4938 u14 14) u90 90),(R (R Z7691 u28 28) u88 88),(R u1 Z45 1)⟩,⟨Z1108,(R Z5313 u90 90),Z1108,Z1108⟩,⟨(R u121 Z2128 121),(R (R Z5773 u42 42) u48 48),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3564,Z6750,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5023 u14 14) u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1378,(R Z5411 u90 90),Z1378,Z1378⟩,⟨(R u121 Z2535 121),(R Z5986 u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3837,Z6857,Z3837,Z3837⟩⟩,⟨⟨(R Z620 u14 14),(R (R Z5108 u48 48) u84 84),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1591,(R Z5522 u42 42),Z1591,Z1591⟩,⟨(R u121 Z2957 121),(R Z6294 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨Z4206,(R Z7199 u80 80),Z4206,Z4206⟩⟩,⟨⟨Z877,(R Z5207 u90 90),Z877,Z877⟩,⟨Z1820,(R Z5630 u45 45),Z1820,Z1820⟩,⟨Z3341,(R Z6520 u88 88),Z3341,Z3341⟩,⟨Z4510,(R Z7490 u88 88),Z4510,Z4510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4957 u14 14) u107 107),(R Z7741 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5340 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2210,(R (R Z5801 u48 48) u107 107),Z2210,Z2210⟩,⟨Z3611,(R (R Z6782 u80 80) u88 88),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z392 1),(R Z5042 u14 14),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1447,(R Z5435 u45 45),Z1447,Z1447⟩,⟨(R Z2611 u118 118),(R Z6044 u80 80),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3884,Z6952,Z3884,Z3884⟩⟩,⟨⟨Z686,(R (R Z5131 u48 48) u84 84),Z686,Z686⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5550 u42 42),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z3029 57),(R Z6340 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,⟨(R Z4268 u90 90),(R Z7245 u88 88),(R Z4268 u90 90),(R Z4268 u90 90)⟩⟩,⟨⟨Z919,(R Z5237 u42 42),Z919,Z919⟩,⟨(R u116 (R u104 Z1856 104) 116),Z5652,(R u116 (R u104 Z1856 104) 116),(R u116 (R u104 Z1856 104) 116)⟩,⟨Z3388,Z6602,Z3388,Z3388⟩,⟨(R (R Z4623 u45 45) u48 48),(R Z7516 u88 88),(R (R Z4623 u45 45) u48 48),(R (R Z4623 u45 45) u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4703,(R (R Z7578 u28 28) u88 88),(R u1 Z15 1)⟩,⟨Z982,(R (R Z5273 u42 42) u117 117),Z982,Z982⟩,⟨Z1977,(R Z5687 u48 48),Z1977,Z1977⟩,⟨Z3489,(R Z6706 u119 119),Z3489,Z3489⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4981 u14 14) u42 42),Z7819,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1245 57),(R (R (R Z5375 u42 42) u48 48) u90 90),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2345 u110 110),(R Z5837 u45 45),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3727,Z6810,Z3727,Z3727⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z5069 u84 84) u117 117),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u126 Z1535 126),(R Z5475 u107 107),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6172,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩,⟨(R Z4103 u14 14),(R Z7096 u88 88),(R Z4103 u14 14),(R Z4103 u14 14)⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5168 u45 45) u84 84) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1704 65),(R Z5582 u117 117),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6418,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,⟨(R Z4395 u48 48),(R (R Z7361 u28 28) u119 119),(R Z4395 u48 48),(R Z4395 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4919 u14 14) u84 84),(R Z7629 u119 119),(R u65 Z33 65)⟩,⟨(R Z1073 u117 117),(R Z5296 u48 48),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5756 u42 42) u107 107),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨Z3525,Z6731,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z317 7),(R Z5000 u14 14),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1364 u28 28),(R (R Z5395 u45 45) u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2450 u107 107),(R Z5871 u117 117),(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3803,(R Z6840 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R u76 Z581 76),(R Z5090 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1574,Z5501,Z1574,Z1574⟩,⟨(R u57 Z2939 57),Z6240,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4162 u48 48) u84 84),(R Z7169 u119 119),(R (R Z4162 u48 48) u84 84),(R (R Z4162 u48 48) u84 84)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5189 u84 84) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1771,(R Z5615 u42 42),Z1771,Z1771⟩,⟨Z3317,Z6472,Z3317,Z3317⟩,⟨(R Z4474 u42 42),(R (R Z7440 u80 80) u88 88),(R Z4474 u42 42),(R Z4474 u42 42)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4943 u14 14) u90 90) u107 107),(R Z7698 u88 88),(R u65 Z65 65)⟩,⟨(R (R Z1126 u88 88) u118 118),(R (R Z5319 u45 45) u90 90),(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2177,(R Z5781 u42 42),Z2177,Z2177⟩,⟨Z3572,Z6755,Z3572,Z3572⟩⟩,⟨⟨Z334,(R (R Z5028 u14 14) u107 107),Z334,Z334⟩,⟨Z1387,Z5419,Z1387,Z1387⟩,⟨(R u121 Z2548 121),Z5996,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3860,Z6863,Z3860,Z3860⟩⟩,⟨⟨Z628,(R Z5114 u84 84),Z628,Z628⟩,⟨Z1597,Z5526,Z1597,Z1597⟩,⟨(R u121 Z2961 121),(R Z6304 u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4224 u45 45),Z7206,(R Z4224 u45 45),(R Z4224 u45 45)⟩⟩,⟨⟨Z884,(R Z5215 u48 48),Z884,Z884⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5634 u48 48) u117 117),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨Z3355,(R (R Z6532 u88 88) u119 119),Z3355,Z3355⟩,⟨(R Z4566 u42 42),Z7497,(R Z4566 u42 42),(R Z4566 u42 42)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4961 u14 14),(R Z7748 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5345 u48 48) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R (R Z2264 u12 12) u42 42) u48 48),(R Z5809 u107 107),(R (R (R Z2264 u12 12) u42 42) u48 48),(R (R (R Z2264 u12 12) u42 42) u48 48)⟩,⟨Z3616,(R Z6786 u80 80),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5047 u14 14) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5439 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),Z6056,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨(R (R Z4050 u14 14) u84 84),Z6962,(R (R Z4050 u14 14) u84 84),(R (R Z4050 u14 14) u84 84)⟩⟩,⟨⟨(R (R Z702 u80 80) u110 110),(R Z5137 u84 84),(R (R Z702 u80 80) u110 110),(R (R Z702 u80 80) u110 110)⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R Z5559 u45 45) u48 48),(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u57 Z3033 57),(R Z6358 u88 88),(R u57 Z3033 57),(R u57 Z3033 57)⟩,⟨(R (R Z4284 u45 45) u90 90),Z7265,(R (R Z4284 u45 45) u90 90),(R (R Z4284 u45 45) u90 90)⟩⟩,⟨⟨Z926,Z5241,Z926,Z926⟩,⟨(R u116 (R u104 Z1861 104) 116),(R Z5666 u42 42),(R u116 (R u104 Z1861 104) 116),(R u116 (R u104 Z1861 104) 116)⟩,⟨Z3415,Z6620,Z3415,Z3415⟩,⟨(R (R Z4635 u45 45) u117 117),(R Z7523 u28 28),(R (R Z4635 u45 45) u117 117),(R (R Z4635 u45 45) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4719 u117 117),(R Z7589 u28 28),(R u65 Z20 65)⟩,⟨Z1023,(R Z5279 u107 107),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5692 u48 48),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3501,Z6715,Z3501,Z3501⟩⟩,⟨⟨Z290,(R Z4985 u14 14),Z290,Z290⟩,⟨(R u121 Z1277 121),(R (R Z5380 u42 42) u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R Z2423 u45 45) u48 48),(R Z5842 u48 48),(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3763,(R Z6817 u119 119),Z3763,Z3763⟩⟩,⟨⟨Z512,(R (R Z5075 u84 84) u90 90),Z512,Z512⟩,⟨(R u126 Z1546 126),(R Z5482 u45 45),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6184,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z4116 u14 14),(R Z7108 u28 28),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩,⟨⟨(R Z754 u80 80),(R (R Z5173 u48 48) u84 84),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1740,(R Z5589 u107 107),Z1740,Z1740⟩,⟨(R u126 Z3206 126),Z6428,(R u126 Z3206 126),(R u126 Z3206 126)⟩,⟨Z4415,(R Z7403 u80 80),Z4415,Z4415⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4927 u14 14) u42 42),(R Z7644 u28 28),(R u1 Z37 1)⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨Z2083,(R (R (R Z5761 u42 42) u45 45) u48 48),Z2083,Z2083⟩,⟨Z3531,Z6735,Z3531,Z3531⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5014 u14 14) u42 42) u48 48),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1369,(R (R (R Z5399 u48 48) u90 90) u117 117),Z1369,Z1369⟩,⟨(R u104 Z2485 104),Z5962,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3818,(R Z6845 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R u76 Z588 76),(R Z5096 u84 84),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1582,(R Z5511 u42 42),Z1582,Z1582⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z6256 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨(R Z4169 u84 84),Z7185,(R Z4169 u84 84),(R Z4169 u84 84)⟩⟩,⟨⟨(R u65 Z851 65),(R Z5195 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1788,(R Z5619 u107 107),Z1788,Z1788⟩,⟨Z3321,(R (R Z6494 u28 28) u88 88),Z3321,Z3321⟩,⟨(R Z4486 u48 48),(R Z7457 u80 80),(R Z4486 u48 48),(R Z4486 u48 48)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4947 u14 14) u90 90),(R Z7709 u88 88),(R u65 Z69 65)⟩,⟨(R u7 Z1132 7),(R Z5327 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2188 u110 110),(R (R (R Z5789 u45 45) u48 48) u107 107),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3579,(R Z6763 u119 119),Z3579,Z3579⟩⟩,⟨⟨(R u7 Z339 7),(R (R (R Z5032 u14 14) u45 45) u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1391,(R Z5424 u48 48),Z1391,Z1391⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6004,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3864,(R Z6880 u119 119),Z3864,Z3864⟩⟩,⟨⟨Z644,(R (R Z5119 u45 45) u84 84),Z644,Z644⟩,⟨Z1602,Z5531,Z1602,Z1602⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6316 u80 80),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨Z4235,(R Z7216 u88 88),Z4235,Z4235⟩⟩,⟨⟨Z909,(R Z5225 u42 42),Z909,Z909⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5639 u117 117),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨Z3373,(R Z6560 u28 28),Z3373,Z3373⟩,⟨(R Z4583 u42 42),Z7505,(R Z4583 u42 42),(R Z4583 u42 42)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z4966 u14 14),(R (R Z7765 u28 28) u119 119),(R Z163 u12 12)⟩,⟨Z1193,(R Z5350 u90 90),Z1193,Z1193⟩,⟨(R u76 Z2281 76),(R (R (R Z5819 u45 45) u48 48) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3644,Z6794,Z3644,Z3644⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z5053 u14 14) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,(R Z5447 u48 48),Z1475,Z1475⟩,⟨(R u116 Z2643 116),Z6104,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨(R Z4067 u14 14),(R (R Z6982 u28 28) u88 88),(R Z4067 u14 14),(R Z4067 u14 14)⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5152 u42 42) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u1 Z1663 1),(R Z5564 u45 45),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z3055 121),Z6368,(R u121 Z3055 121),(R u121 Z3055 121)⟩,⟨(R Z4295 u90 90),Z7275,(R Z4295 u90 90),(R Z4295 u90 90)⟩⟩,⟨⟨Z940,(R Z5248 u42 42),Z940,Z940⟩,⟨(R u38 Z1874 38),(R Z5671 u42 42),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z3425,Z6638,Z3425,Z3425⟩,⟨(R Z4654 u48 48),Z7532,(R Z4654 u48 48),(R Z4654 u48 48)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4907 u14 14) u84 84),(R Z7594 u28 28),(R u65 Z25 65)⟩,⟨Z1046,(R (R Z5285 u45 45) u48 48),Z1046,Z1046⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5698 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨Z3509,Z6719,Z3509,Z3509⟩⟩,⟨⟨(R Z297 u102 102),(R Z4990 u14 14),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5384 u90 90) u107 107),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2430,(R Z5852 u48 48),Z2430,Z2430⟩,⟨Z3780,(R (R Z6829 u28 28) u88 88),Z3780,Z3780⟩⟩,⟨⟨Z519,(R (R (R Z5081 u48 48) u84 84) u90 90),Z519,Z519⟩,⟨Z1557,(R Z5488 u48 48),Z1557,Z1557⟩,⟨Z2837,Z6200,Z2837,Z2837⟩,⟨(R Z4122 u84 84),(R Z7129 u28 28),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z5178 u84 84),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨(R Z1759 u102 102),Z5596,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R (R Z3232 u61 61) u64 64),Z6440,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,⟨(R Z4443 u48 48),(R (R Z7413 u28 28) u80 80),(R Z4443 u48 48),(R Z4443 u48 48)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4933 u14 14) u117 117),Z7663,(R u1 Z41 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5306,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u121 Z2115 121),(R (R Z5767 u42 42) u45 45),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3547,Z6741,Z3547,Z3547⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z5019 u14 14) u42 42),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1374,(R Z5406 u90 90),Z1374,Z1374⟩,⟨(R u57 Z2512 57),(R Z5972 u80 80),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3825,Z6850,Z3825,Z3825⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5102 u84 84),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨Z1586,Z5515,Z1586,Z1586⟩,⟨(R u121 Z2953 121),Z6272,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4183 u84 84),(R Z7193 u80 80),(R Z4183 u84 84),(R Z4183 u84 84)⟩⟩,⟨⟨Z859,(R (R Z5201 u48 48) u90 90),Z859,Z859⟩,⟨(R Z1815 u107 107),(R (R Z5625 u45 45) u48 48),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z3326,(R Z6506 u88 88),Z3326,Z3326⟩,⟨(R Z4498 u117 117),(R Z7470 u80 80),(R Z4498 u117 117),(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨Z88,(R Z4952 u14 14),(R (R Z7729 u88 88) u119 119),Z88⟩,⟨(R u7 Z1141 7),(R (R Z5332 u45 45) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2202,(R (R Z5795 u45 45) u107 107),Z2202,Z2202⟩,⟨Z3594,Z6773,Z3594,Z3594⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5037 u14 14) u48 48),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1427,Z5430,Z1427,Z1427⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6018,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3880,Z6913,Z3880,Z3880⟩⟩,⟨⟨Z650,(R Z5126 u84 84),Z650,Z650⟩,⟨Z1606,(R Z5545 u42 42),Z1606,Z1606⟩,⟨(R u57 Z3019 57),(R Z6324 u80 80),(R u57 Z3019 57),(R u57 Z3019 57)⟩,⟨Z4248,(R (R Z7238 u28 28) u88 88),Z4248,Z4248⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5230,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u116 (R u104 Z1850 104) 116),Z5645,(R u116 (R u104 Z1850 104) 116),(R u116 (R u104 Z1850 104) 116)⟩,⟨Z3382,Z6580,Z3382,Z3382⟩,⟨(R Z4603 u107 107),(R (R Z7512 u28 28) u88 88),(R Z4603 u107 107),(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4971 u14 14) u45 45),Z7778,Z194⟩,⟨Z1203,(R (R Z5355 u45 45) u90 90),Z1203,Z1203⟩,⟨(R u76 Z2286 76),(R (R Z5824 u45 45) u117 117),(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3651,Z6798,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z431 65),(R Z5059 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1485,(R (R Z5465 u42 42) u45 45),Z1485,Z1485⟩,⟨(R u120 (R u116 Z2693 116) 120),Z6116,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,⟨(R (R Z4082 u14 14) u42 42),(R Z6994 u28 28),(R (R Z4082 u14 14) u42 42),(R (R Z4082 u14 14) u42 42)⟩⟩,⟨⟨(R u7 Z716 7),(R (R (R Z5158 u48 48) u84 84) u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u65 Z1689 65),(R (R Z5568 u48 48) u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z3071,Z6392,Z3071,Z3071⟩,⟨Z4322,Z7308,Z4322,Z4322⟩⟩,⟨⟨(R Z964 u84 84),Z5253,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1920 u102 102) u117 117),(R Z5678 u107 107),(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨Z3443,(R Z6652 u119 119),Z3443,Z3443⟩,⟨(R Z4667 u48 48),Z7542,(R Z4667 u48 48),(R Z4667 u48 48)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30594 ok30594)
