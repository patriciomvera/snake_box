import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s33051 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 136347495104523) (lf 90117) (lf 90117)) (node (lf 90068884478223274941366282) (lf 9150404810258172526636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 120959836651660) (lf 1103489670777962516) (lf 120959836651660) (lf 120959836651660)) (node (lf 958549) (lf 828755799856988180) (lf 958549) (lf 958549))) (node (node (lf 352267) (lf 981884780365135883) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 1116998268757737524) (lf 16040452263) (lf 16040452263)) (node (lf 5973286937) (lf 7453160220494521352200) (lf 5973286937) (lf 5973286937)) (node (lf 3293453) (lf 7453367393773962166294) (lf 3293453) (lf 3293453))) (node (node (lf 13745439023113) (lf 1035944471588290644) (lf 13745439023113) (lf 13745439023113)) (node (lf 105016045559979) (lf 8634103147273783115830) (lf 105016045559979) (lf 105016045559979)) (node (lf 57731139018789) (lf 7453340364479616499720) (lf 57731139018789) (lf 57731139018789)) (node (lf 3244351) (lf 8560081971703559094304) (lf 3244351) (lf 3244351))) (node (node (lf 1573025) (lf 100061329932312) (lf 1573025) (lf 1573025)) (node (lf 5033746499) (lf 9150620994035402981440) (lf 5033746499) (lf 5033746499)) (node (lf 109412288176133265261609002) (lf 8560036924712169029644) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3342701) (lf 999900283486847014) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1597575) (lf 1035922479140667403) (lf 1597575) (lf 1597575)) (node (lf 26941055131685) (lf 981879282807144492) (lf 26941055131685) (lf 26941055131685)) (node (lf 14295916691) (lf 134702523793446) (lf 14295916691) (lf 14295916691)) (node (lf 2023607) (lf 8560181044298291658772) (lf 2023607) (lf 2023607))) (node (node (lf 1433739) (lf 102263641784378) (lf 1433739) (lf 1433739)) (node (lf 3557187619) (lf 126450683002932) (lf 3557187619) (lf 3557187619)) (node (lf 122610379350219) (lf 7231844327605877866504) (lf 122610379350219) (lf 122610379350219)) (node (lf 3490073) (lf 7453205266386399789082) (lf 3490073) (lf 3490073))) (node (node (lf 102815008776339) (lf 136347495612427) (lf 102815008776339) (lf 102815008776339)) (node (lf 105565801365676) (lf 1035930175722291258) (lf 105565801365676) (lf 105565801365676)) (node (lf 57731273482311) (lf 8781623031379431981064) (lf 57731273482311) (lf 57731273482311)) (node (lf 3211591) (lf 8191327234213792120864) (lf 3211591) (lf 3211591))) (node (node (lf 1351717) (lf 105558888153112) (lf 1351717) (lf 1351717)) (node (lf 14295802051) (lf 1117012562409111624) (lf 14295802051) (lf 14295802051)) (node (lf 1639370194860933164) (lf 5682272796012252938260) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3473785) (lf 7453277332776530870314) (lf 3473785) (lf 3473785)))) (node (node (node (lf 4630814725) (lf 9328721972) (lf 4630814725) (lf 4630814725)) (node (lf 97318390292621) (lf 9150566939844758159404) (lf 97318390292621) (lf 97318390292621)) (node (lf 9003002018649834406084) (lf 6124949611188743929864) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1007707) (lf 7305631311597431685142) (lf 1007707) (lf 1007707))) (node (node (lf 10403094675) (lf 105562444988480) (lf 10403094675) (lf 10403094675)) (node (lf 11437512784544503578662) (lf 8043618185729653817398) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376087583) (lf 828753600028393480) (lf 6376087583) (lf 6376087583)) (node (lf 3408169) (lf 909828290133966874) (lf 3408169) (lf 3408169))) (node (node (lf 156132798791692) (lf 1117018061242564708) (lf 156132798791692) (lf 156132798791692)) (node (lf 105015911309487) (lf 9150566947541339553850) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805324288199) (lf 8559955859918876213260) (lf 135805324288199) (lf 135805324288199)) (node (lf 3539285) (lf 7231916400593078714404) (lf 3539285) (lf 3539285))) (node (node (lf 3691372583) (lf 1053958868151468056) (lf 3691372583) (lf 3691372583)) (node (lf 13356253318) (lf 8634103163766457532500) (lf 13356253318) (lf 13356253318)) (node (lf 1958121) (lf 7231817312605183361044) (lf 1958121) (lf 1958121)) (node (lf 94567328481304) (lf 8191246178216592326704) (lf 94567328481304) (lf 94567328481304)))) (node (node (node (lf 1122439) (lf 136347495333899) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 1116992771199516724) (lf 4228259887) (lf 4228259887)) (node (lf 48934106603593) (lf 7305577260705321746440) (lf 48934106603593) (lf 48934106603593)) (node (lf 3162371) (lf 8191102048734865047574) (lf 3162371) (lf 3162371))) (node (node (lf 14228299922) (lf 1116998270033264704) (lf 14228299922) (lf 14228299922)) (node (lf 9076653869361651826838) (lf 1035927976699035702) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 7010555456314998652936) (lf 7181492323) (lf 7181492323)) (node (lf 3391797) (lf 7453223284083444187168) (lf 3391797) (lf 3391797))) (node (node (lf 10671579287) (lf 1035922479140667416) (lf 10671579287) (lf 10671579287)) (node (lf 106115691421857) (lf 8486457142587358347328) (lf 106115691421857) (lf 106115691421857)) (node (lf 7047274569) (lf 6272613637970259607564) (lf 7047274569) (lf 7047274569)) (node (lf 3539297) (lf 8560199067492894195748) (lf 3539297) (lf 3539297))) (node (node (lf 7046750217) (lf 837764092583641132) (lf 7046750217) (lf 7046750217)) (node (lf 12175256455500754599946) (lf 9150621008329054142554) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 679987) (lf 6125057704176870785044) (lf 679987) (lf 679987)) (node (lf 116553869885451) (lf 1044953873154637912) (lf 116553869885451) (lf 116553869885451))))) (node (node (node (node (lf 286739) (lf 94567328546860) (lf 286739) (lf 286739)) (node (lf 102816082665643) (lf 8633913990591875072044) (lf 102816082665643) (lf 102816082665643)) (node (lf 6375989319) (lf 972859991139221526) (lf 6375989319) (lf 6375989319)) (node (lf 2007253) (lf 7231916391796985692180) (lf 2007253) (lf 2007253))) (node (node (lf 1400971) (lf 1035927978913873974) (lf 1400971) (lf 1400971)) (node (lf 3288719405) (lf 125351037042740) (lf 3288719405) (lf 3288719405)) (node (lf 1777876) (lf 8781325793804024987656) (lf 1777876) (lf 1777876)) (node (lf 3244303) (lf 8191264178321450680342) (lf 3244303) (lf 3244303))) (node (node (lf 48929945346057) (lf 1053958870366240852) (lf 48929945346057) (lf 48929945346057)) (node (lf 105015911276715) (lf 864793387868880954) (lf 105015911276715) (lf 105015911276715)) (node (lf 107598678058756990325784612) (lf 7969876220142187741192) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3350935) (lf 972878685319921696) (lf 3350935) (lf 3350935))) (node (node (lf 3422855203) (lf 1116992771199516696) (lf 3422855203) (lf 3422855203)) (node (lf 14161584323) (lf 1026937269984591944) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962059) (lf 828759097855049740) (lf 131407411962059) (lf 131407411962059)) (node (lf 3482023) (lf 7305793449980110340134) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335443) (lf 1116987274916986924) (lf 1335443) (lf 1335443)) (node (lf 59926403964941) (lf 954857684774584364) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 1103492971191943216) (lf 1744981) (lf 1744981)) (node (lf 1693419988264583272) (lf 6051225692985136201750) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 95668115947654) (lf 981886979388424203) (lf 95668115947654) (lf 95668115947654)) (node (lf 12282388627) (lf 1035947767908483124) (lf 12282388627) (lf 12282388627)) (node (lf 122610245066907) (lf 8191075019440519381000) (lf 122610245066907) (lf 122610245066907)) (node (lf 3277083) (lf 6493992588950267789338) (lf 3277083) (lf 3277083))) (node (node (lf 837756402512576650) (lf 1035947767908483083) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638576148527) (lf 8043735281518988918842) (lf 34638576148527) (lf 34638576148527)) (node (lf 61029808365639) (lf 5903624713299868942348) (lf 61029808365639) (lf 61029808365639)) (node (lf 3342663) (lf 7305658340891777351716) (lf 3342663) (lf 3342663))) (node (node (lf 55528894341157) (lf 1053947873035026456) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295801989) (lf 1053968763756265544) (lf 14295801989) (lf 14295801989)) (node (lf 13503516619794991923246) (lf 6493929535256949604372) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3219847) (lf 7969903260431649685546) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 5771788299) (lf 13221568645) (lf 13221568645)) (node (lf 103915728511141) (lf 8634112148975479734316) (lf 103915728511141) (lf 103915728511141)) (node (lf 9003002018649834291348) (lf 7010393326728413020168) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2007261) (lf 8560009908611962896406) (lf 2007261) (lf 2007261))) (node (node (lf 12013723795) (lf 105558888153099) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957927) (lf 864791188845625398) (lf 101717107957927) (lf 101717107957927)) (node (lf 12913148743045081579550) (lf 7453232278088559411208) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3244331) (lf 8560145018799807512602) (lf 3244331) (lf 3244331))) (node (node (lf 4228128799) (lf 1117019159478976523) (lf 4228128799) (lf 4228128799)) (node (lf 12819325087) (lf 9150620990736868098106) (lf 12819325087) (lf 12819325087)) (node (lf 9076870068535266394310) (lf 7231799293808627335180) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359067) (lf 8560081973902582349860) (lf 3359067) (lf 3359067))) (node (node (lf 127005338427555) (lf 126450683002904) (lf 127005338427555) (lf 127005338427555)) (node (lf 48933166964805) (lf 9150639019429028773972) (lf 48933166964805) (lf 48933166964805)) (node (lf 15973810352) (lf 6051252713483388846100) (lf 15973810352) (lf 15973810352)) (node (lf 100059182202891) (lf 891817192172601406) (lf 100059182202891) (lf 100059182202891)))) (node (node (node (lf 1122313) (lf 837769595577647158) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 981886979388424244) (lf 7449468971) (lf 7449468971)) (node (lf 8120901719) (lf 8559955857719852957704) (lf 8120901719) (lf 8120901719)) (node (lf 3350935) (lf 7231916392896497319958) (lf 3350935) (lf 3350935))) (node (node (lf 47832447000599) (lf 9328836680) (lf 47832447000599) (lf 47832447000599)) (node (lf 136352328261814) (lf 8043735279319965663286) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789603) (lf 7969786148149640167432) (lf 15369789603) (lf 15369789603)) (node (lf 3522869) (lf 828753601639006240) (lf 3522869) (lf 3522869))) (node (node (lf 14966579351) (lf 102258474123288) (lf 14966579351) (lf 14966579351)) (node (lf 106115557171377) (lf 1026926274868330560) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121032777) (lf 7305631306099873546252) (lf 8121032777) (lf 8121032777)) (node (lf 3457381) (lf 7453250308979743342630) (lf 3457381) (lf 3457381))) (node (node (lf 7046832137) (lf 94563771777068) (lf 7046832137) (lf 7046832137)) (node (lf 15772246211) (lf 9150639029324633423974) (lf 15772246211) (lf 15772246211)) (node (lf 2007251) (lf 7969732111551181389844) (lf 2007251) (lf 2007251)) (node (lf 9328836632) (lf 8560181067388035842110) (lf 9328836632) (lf 9328836632))))) (node (node (node (node (lf 1106053) (lf 864785690750451723) (lf 1106053) (lf 1106053)) (node (lf 102816082649251) (lf 864785692227010604) (lf 102816082649251) (lf 102816082649251)) (node (lf 5839167571) (lf 999883787524096026) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 8560081965106489327636) (lf 8121147447) (lf 8121147447))) (node (node (lf 3020005381) (lf 1116992772206690358) (lf 3020005381) (lf 3020005381)) (node (lf 106114751783085) (lf 116554004594740) (lf 106114751783085) (lf 106114751783085)) (node (lf 16644776148) (lf 828747002958528520) (lf 16644776148) (lf 16644776148)) (node (lf 3162391) (lf 8560289131788860375062) (lf 3162391) (lf 3162391))) (node (node (lf 48930482233353) (lf 119856096297046) (lf 48930482233353) (lf 48930482233353)) (node (lf 855787295844221098) (lf 8412580091001303466042) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 128108474425509) (lf 8191246156226359771144) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506497) (lf 7305793446681575456800) (lf 3506497) (lf 3506497))) (node (node (lf 12013838499) (lf 102260353220632) (lf 12013838499) (lf 12013838499)) (node (lf 15235342531) (lf 119852807929928) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139978) (lf 8560081960708442816524) (lf 130857656139978) (lf 130857656139978)) (node (lf 3473779) (lf 8191246172719034187814) (lf 3473779) (lf 3473779)))) (node (node (node (lf 872488965) (lf 102263641554996) (lf 872488965) (lf 872488965)) (node (lf 59926403915789) (lf 8634031084182186917932) (lf 59926403915789) (lf 59926403915789)) (node (lf 12544308436063486623764) (lf 1103500669249847366) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 136905775456441) (lf 7453178242589612261398) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 2214731785) (lf 1035930178205564986) (lf 2214731785) (lf 2214731785)) (node (lf 1387172460461703204) (lf 1053967664244621364) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 999920078253801626) (lf 6493992579054663139336) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3440925) (lf 828753601236353050) (lf 3440925) (lf 3440925))) (node (node (lf 8043618172539877081226) (lf 1117012563684425818) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 11732412989545260630046) (lf 9150539925943575281722) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 108203214782563847118798886) (lf 6493920523659648335884) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3244363) (lf 8781397866791225835556) (lf 3244363) (lf 3244363))) (node (node (lf 94569074278532) (lf 119852807815192) (lf 94569074278532) (lf 94569074278532)) (node (lf 1630279) (lf 1035944469373567060) (lf 1630279) (lf 1630279)) (node (lf 16040943847) (lf 7453160227091591118868) (lf 16040943847) (lf 16040943847)) (node (lf 3441021) (lf 909828291610361904) (lf 3441021) (lf 3441021)))) (node (node (node (lf 11074183301) (lf 125351036878859) (lf 11074183301) (lf 11074183301)) (node (lf 846773498580123812) (lf 864791188308672564) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 47834326425623) (lf 8559919828922833928200) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577847519) (lf 7453223278585886048278) (lf 16577847519) (lf 16577847519))) (node (node (lf 7748434236364146507923) (lf 1026926274868150283) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802505339063) (lf 8412580088802280210486) (lf 135802505339063) (lf 135802505339063)) (node (lf 23623090264) (lf 8781397851398063046664) (lf 23623090264) (lf 23623090264)) (node (lf 3375405) (lf 8191264180520473935898) (lf 3375405) (lf 3375405))) (node (node (lf 6375596059) (lf 819749693805658136) (lf 6375596059) (lf 6375596059)) (node (lf 1581121) (lf 981890277923422272) (lf 1581121) (lf 1581121)) (node (lf 9076870068535266164902) (lf 6125012663782550487052) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3539291) (lf 909828290805055524) (lf 3539291) (lf 3539291))) (node (node (lf 1035927981061849222) (lf 1117012562409111576) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933166964745) (lf 1035953265466703958) (lf 48933166964745) (lf 48933166964745)) (node (lf 974947) (lf 828750302298767380) (lf 974947) (lf 974947)) (node (lf 102258473893899) (lf 891820490707484740) (lf 102258473893899) (lf 102258473893899)))) (node (node (node (lf 79791760533807327459983364) (lf 100064886849590) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 11879702699) (lf 1116994970222805044) (lf 11879702699) (lf 11879702699)) (node (lf 66526426882073) (lf 6051207670890045292552) (lf 66526426882073) (lf 66526426882073)) (node (lf 3383707) (lf 882806692101259286) (lf 3383707) (lf 3383707))) (node (node (lf 84023517546408279781031942) (lf 126452897726536) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16644571321) (lf 9150539923744552026166) (lf 16644571321) (lf 16644571321)) (node (lf 15772442819) (lf 882806691161735176) (lf 15772442819) (lf 15772442819)) (node (lf 3522871) (lf 8191102054232423186464) (lf 3522871) (lf 3522871))) (node (node (lf 4362346521) (lf 125351036878872) (lf 4362346521) (lf 4362346521)) (node (lf 869299194305118384) (lf 8412697187890150195264) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16712016101) (lf 828752500785184780) (lf 16712016101) (lf 16712016101)) (node (lf 3408231) (lf 7453277330577507614758) (lf 3408231) (lf 3408231))) (node (node (lf 1400875) (lf 1053936877918650412) (lf 1400875) (lf 1400875)) (node (lf 1810635) (lf 747672312786239496) (lf 1810635) (lf 1810635)) (node (lf 2023603) (lf 828753600833699860) (lf 2023603) (lf 2023603)) (node (lf 125353386082328) (lf 8560181070686570725444) (lf 125353386082328) (lf 125353386082328))))) (node (node (node (node (lf 1597573) (lf 954857688331354156) (lf 1597573) (lf 1597573)) (node (lf 8633859947400709554314) (lf 8633941012189639344172) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6107586627) (lf 1044923082332766240) (lf 6107586627) (lf 6107586627)) (node (lf 2040055) (lf 7453340371076686266388) (lf 2040055) (lf 2040055))) (node (node (lf 253969) (lf 102263641669690) (lf 253969) (lf 253969)) (node (lf 105564995961004) (lf 1053958868151468084) (lf 105564995961004) (lf 105564995961004)) (node (lf 12765696389844703002698) (lf 6051252706886319079432) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3293463) (lf 6493974574551758274586) (lf 3293463) (lf 3293463))) (node (node (lf 3959676955) (lf 126450683002891) (lf 3959676955) (lf 3959676955)) (node (lf 855786745484361882) (lf 954865381221662778) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1099005867797004452) (lf 8560199052099731406856) (lf 1099005867797004452) (lf 1099005867797004452)) (node (lf 3195205) (lf 8560181050895361425440) (lf 3195205) (lf 3195205))) (node (node (lf 15235080355) (lf 1053944574500093976) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 136347495612488) (lf 1613893) (lf 1613893)) (node (lf 1071985919098699946) (lf 7969903243938975268876) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 3375481) (lf 8781559997477323096102) (lf 3375481) (lf 3375481)))) (node (node (node (lf 2483134469) (lf 105557411659787) (lf 2483134469) (lf 2483134469)) (node (lf 11068532857727317475340) (lf 1035922479141011500) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510599237829) (lf 5534653800828964536328) (lf 121510599237829) (lf 121510599237829)) (node (lf 1121531563521933496) (lf 6272613643467817746454) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1543675923) (lf 1116994970222805003) (lf 1543675923) (lf 1543675923)) (node (lf 1499191) (lf 1117021358502264884) (lf 1499191) (lf 1499191)) (node (lf 1810645) (lf 7969732104954111623176) (lf 1810645) (lf 1810645)) (node (lf 3211559) (lf 828755800259641370) (lf 3211559) (lf 3211559))) (node (node (lf 2214764557) (lf 1053967666190827620) (lf 2214764557) (lf 2214764557)) (node (lf 12953575611) (lf 1053944574500323386) (lf 12953575611) (lf 12953575611)) (node (lf 128108608643271) (lf 7305577262904345001996) (lf 128108608643271) (lf 128108608643271)) (node (lf 3391829) (lf 7453250307880231714852) (lf 3391829) (lf 3391829))) (node (node (lf 1026915284114751620) (lf 136347495497752) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98530627489893313900199942) (lf 8486484175180238897236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958063) (lf 6125012668180596998164) (lf 1958063) (lf 1958063)) (node (lf 3383707) (lf 7453340386469849055280) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 126453166161972) (lf 73735) (lf 73735)) (node (lf 846773498580074636) (lf 981884780365135924) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 103367511405016791359471638) (lf 6051198663690790535176) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16510730462) (lf 7231871356900223533078) (lf 16510730462) (lf 16510730462))) (node (node (lf 46732801155093) (lf 1035933476740448320) (lf 46732801155093) (lf 46732801155093)) (node (lf 7010591510958326464662) (lf 954863182198407222) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 23623041056) (lf 7305676339897124077576) (lf 23623041056) (lf 23623041056)) (node (lf 3522861) (lf 6125057710773940551712) (lf 3522861) (lf 3522861))) (node (node (lf 10805829787) (lf 954857684640038936) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 1116998268757803072) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 57731273498697) (lf 7305604284502109274124) (lf 57731273498697) (lf 57731273498697)) (node (lf 3408225) (lf 7453340379872779288612) (lf 3408225) (lf 3408225))) (node (node (lf 2617548809) (lf 1053968763756265496) (lf 2617548809) (lf 2617548809)) (node (lf 57729259970569) (lf 1117019159478976598) (lf 57729259970569) (lf 57729259970569)) (node (lf 1007699) (lf 7453205263087864905748) (lf 1007699) (lf 1007699)) (node (lf 105562444922904) (lf 999907981276201030) (lf 105562444922904) (lf 105562444922904)))) (node (node (node (lf 1122438) (lf 100064618528822) (lf 1122438) (lf 1122438)) (node (lf 11745452199) (lf 981890277923356724) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865737) (lf 828744803935240200) (lf 66526426865737) (lf 66526426865737)) (node (lf 3260681) (lf 999900282413105174) (lf 3260681) (lf 3260681))) (node (node (lf 100065692762246) (lf 116557561380948) (lf 100065692762246) (lf 100065692762246)) (node (lf 11585104751532957909018) (lf 1116992771199778870) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 57731139264581) (lf 999900281473581064) (lf 57731139264581) (lf 57731139264581)) (node (lf 3473723) (lf 8560054950105794822176) (lf 3473723) (lf 3473723))) (node (node (lf 12886220958) (lf 837769590141796376) (lf 12886220958) (lf 12886220958)) (node (lf 869298094524989600) (lf 8486529200181396406336) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 59930564976683) (lf 828753600296828940) (lf 59930564976683) (lf 59930564976683)) (node (lf 3391851) (lf 882806693175001126) (lf 3391851) (lf 3391851))) (node (node (lf 58827831877675) (lf 7822239236948668891180) (lf 58827831877675) (lf 58827831877675)) (node (lf 1810629) (lf 1103500665089097736) (lf 1810629) (lf 1810629)) (node (lf 1108019663920054450) (lf 7969741118750436147220) (lf 1108019663920054450) (lf 1108019663920054450)) (node (lf 126450682494987) (lf 8560289158177139441734) (lf 126450682494987) (lf 126450682494987)))))) (node (node (node (node (node (lf 548869) (lf 136348770959384) (lf 548869) (lf 548869)) (node (lf 90068884532267570048622602) (lf 837764093523214380) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 972858891627593748) (lf 5302214727) (lf 5302214727)) (node (lf 958517) (lf 7453250299084138692628) (lf 958517) (lf 958517))) (node (node (lf 614411) (lf 981884783653765174) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 116553870278708) (lf 16040583343) (lf 16040583343)) (node (lf 8120901657) (lf 7969669054559328321544) (lf 8120901657) (lf 8120901657)) (node (lf 3326221) (lf 8560172038198548529174) (lf 3326221) (lf 3326221))) (node (node (lf 48929945346069) (lf 1035944469373550603) (lf 48929945346069) (lf 48929945346069)) (node (lf 105016045559963) (lf 9150611981338590085174) (lf 105016045559963) (lf 105016045559963)) (node (lf 59930162274341) (lf 8191210127429340741640) (lf 59930162274341) (lf 59930162274341)) (node (lf 3277119) (lf 882806692772347936) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 1026920777309929496) (lf 1335331) (lf 1335331)) (node (lf 6644359235) (lf 9150639008433912496192) (lf 6644359235) (lf 6644359235)) (node (lf 109412288176133265261412394) (lf 828755799320117260) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3285391) (lf 1044936279760633894) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1204363) (lf 1053936879865249836) (lf 1204363) (lf 1204363)) (node (lf 26941055131661) (lf 1035922479140896812) (lf 26941055131661) (lf 26941055131661)) (node (lf 14698569923) (lf 101166210834470) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 8560199058696801173524) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 102260353220619) (lf 1302663) (lf 1302663)) (node (lf 3959873587) (lf 128649974693940) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 7305631303900850290696) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522841) (lf 7969714100451206758426) (lf 3522841) (lf 3522841))) (node (node (lf 120407194820755) (lf 136348770959446) (lf 120407194820755) (lf 120407194820755)) (node (lf 1564735) (lf 1053944574500208698) (lf 1564735) (lf 1564735)) (node (lf 61029942616135) (lf 8560289124092278980616) (lf 61029942616135) (lf 61029942616135)) (node (lf 3227975) (lf 8560262115688654241824) (lf 3227975) (lf 3227975))) (node (node (lf 3557138469) (lf 981890277923356696) (lf 3557138469) (lf 3557138469)) (node (lf 15369543875) (lf 1035953265466703944) (lf 15369543875) (lf 15369543875)) (node (lf 1957999) (lf 5903633724897170210836) (lf 1957999) (lf 1957999)) (node (lf 3506553) (lf 7969786166841337839658) (lf 3506553) (lf 3506553)))) (node (node (node (lf 9463472261) (lf 116553870114827) (lf 9463472261) (lf 9463472261)) (node (lf 103915460059301) (lf 8486529189186280128556) (lf 103915460059301) (lf 103915460059301)) (node (lf 9003002018649834406036) (lf 6272523563778688778248) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1007675) (lf 7453205264187376533526) (lf 1007675) (lf 1007675))) (node (node (lf 12013707411) (lf 954868679756480523) (lf 12013707411) (lf 12013707411)) (node (lf 11437512784544503578646) (lf 8412553067204515938358) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376054863) (lf 7010510420318724866056) (lf 6376054863) (lf 6376054863)) (node (lf 3457321) (lf 972878684917268506) (lf 3457321) (lf 3457321))) (node (node (lf 1302559) (lf 1053968763756265483) (lf 1302559) (lf 1302559)) (node (lf 105015911309471) (lf 8486529196882861523002) (lf 105015911309471) (lf 105015911309471)) (node (lf 128108608413863) (lf 8781316788803793485836) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359063) (lf 7305703376888051138596) (lf 3359063) (lf 3359063))) (node (node (lf 6912598055) (lf 1117009263874179096) (lf 6912598055) (lf 6912598055)) (node (lf 126457193447558) (lf 9150611997831264501844) (lf 126457193447558) (lf 126457193447558)) (node (lf 16040927409) (lf 7305604288900155785236) (lf 16040927409) (lf 16040927409)) (node (lf 9060122648) (lf 8560181059691454447664) (lf 9060122648) (lf 9060122648)))) (node (node (node (lf 1237127) (lf 136348770959412) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 864793387331960884) (lf 7449485359) (lf 7449485359)) (node (lf 66526426882133) (lf 7453151213295266594824) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195139) (lf 8560036930209727168534) (lf 3195139) (lf 3195139))) (node (node (lf 116558232961156) (lf 116557292929096) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 1053942375476953142) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15504023779) (lf 7231916385199915925512) (lf 15504023779) (lf 15504023779)) (node (lf 3424565) (lf 7969732118148251156512) (lf 3424565) (lf 3424565))) (node (node (lf 12819095707) (lf 1053936877918584856) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 8634031095177303195712) (lf 106115691389105) (lf 106115691389105)) (node (lf 66527500738633) (lf 6493974566855176880140) (lf 66527500738633) (lf 66527500738633)) (node (lf 3375461) (lf 8560262117887677497380) (lf 3375461) (lf 3375461))) (node (node (lf 3288637449) (lf 864785690750517292) (lf 3288637449) (lf 3288637449)) (node (lf 12175328513094792527882) (lf 9150639022727563657306) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 111830139851395718072385586) (lf 6493992585651732906004) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 116557561364504) (lf 1071975470918910040) (lf 116557561364504) (lf 116557561364504))))) (node (node (node (node (lf 548883) (lf 819749699509993516) (lf 548883) (lf 548883)) (node (lf 129204361732267) (lf 9150422824656682041388) (lf 129204361732267) (lf 129204361732267)) (node (lf 7449731143) (lf 1044917585177280534) (lf 7449731143) (lf 7449731143)) (node (lf 2023543) (lf 7305703368091958116372) (lf 2023543) (lf 2023543))) (node (node (lf 1663115) (lf 1035927976698888203) (lf 1663115) (lf 1663115)) (node (lf 4362477613) (lf 126450682888244) (lf 4362477613) (lf 4362477613)) (node (lf 16644776148) (lf 5903651732698609958920) (lf 16644776148) (lf 16644776148)) (node (lf 3260687) (lf 8560199059796312801302) (lf 3260687) (lf 3260687))) (node (node (lf 18143619751945) (lf 1117009263874179083) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276699) (lf 7822284280641524072506) (lf 105015911276699) (lf 105015911276699)) (node (lf 107598678076771388835266596) (lf 8560172030501967134728) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375425) (lf 1044936279357980704) (lf 3375425) (lf 3375425))) (node (node (lf 2886000675) (lf 864793387331960856) (lf 2886000675) (lf 2886000675)) (node (lf 15235326147) (lf 1035944469373550664) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 7305703363693911605260) (lf 131407411962027) (lf 131407411962027)) (node (lf 3359091) (lf 7969876236634862157862) (lf 3359091) (lf 3359091)))) (node (node (node (lf 1597587) (lf 100064618266676) (lf 1597587) (lf 1597587)) (node (lf 26941055082509) (lf 8043735273822407524396) (lf 26941055082509) (lf 26941055082509)) (node (lf 46734814781461) (lf 134704671424600) (lf 46734814781461) (lf 46734814781461)) (node (lf 1693419988264583256) (lf 6125012669280108625942) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1140957193) (lf 1026922976333217803) (lf 1140957193) (lf 1140957193)) (node (lf 12550824099) (lf 1053962166686400564) (lf 12550824099) (lf 12550824099)) (node (lf 122610245001371) (lf 8560009900915381501960) (lf 122610245001371) (lf 122610245001371)) (node (lf 3293467) (lf 828752501724708890) (lf 3293467) (lf 3293467))) (node (node (lf 981871590588432522) (lf 1053962166686400523) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 34638576148511) (lf 8412670162993851039802) (lf 34638576148511) (lf 34638576148511)) (node (lf 65428391780423) (lf 6051198665889813790732) (lf 65428391780423) (lf 65428391780423)) (node (lf 3490121) (lf 7453232293481722200100) (lf 3490121) (lf 3490121))) (node (node (lf 55528894275589) (lf 1116998268757737496) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543813) (lf 1117019159478976584) (lf 15369543813) (lf 15369543813)) (node (lf 1648378493627121710) (lf 828744804740546580) (lf 1648378493627121710) (lf 1648378493627121710)) (node (lf 3375485) (lf 8560262121186212380714) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 9328836660) (lf 10000375941) (lf 10000375941)) (node (lf 97318390243469) (lf 9150620983040286703660) (lf 97318390243469) (lf 97318390243469)) (node (lf 52232775721031) (lf 7305541231908302716936) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007229) (lf 6125057705276382412822) (lf 2007229) (lf 2007229))) (node (node (lf 14161207443) (lf 105562445103168) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957911) (lf 7822284278442500816950) (lf 101717107957911) (lf 101717107957911)) (node (lf 14967070879) (lf 7969741112153366380552) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 8560172040397571784730) (lf 3260715) (lf 3260715))) (node (node (lf 6375612447) (lf 1117019160754192486) (lf 6375612447) (lf 6375612447)) (node (lf 12819292335) (lf 9150639005135377612858) (lf 12819292335) (lf 12819292335)) (node (lf 9076870068535266394278) (lf 7453160222693544607756) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3391835) (lf 855785095276511268) (lf 3391835) (lf 3391835))) (node (node (lf 127005875298467) (lf 128649974693912) (lf 127005875298467) (lf 127005875298467)) (node (lf 57729259987013) (lf 1035947767908483158) (lf 57729259987013) (lf 57729259987013)) (node (lf 1007733) (lf 6125039689778361270292) (lf 1007733) (lf 1007733)) (node (lf 100064886702104) (lf 909831590682116158) (lf 100064886702104) (lf 100064886702104)))) (node (node (node (lf 1677860873) (lf 864791193073483830) (lf 1677860873) (lf 1677860873)) (node (lf 4228243495) (lf 1026922976333217844) (lf 4228243495) (lf 4228243495)) (node (lf 5973401625) (lf 8781316786604770230280) (lf 5973401625) (lf 5973401625)) (node (lf 3449251) (lf 7453277321781414592534) (lf 3449251) (lf 3449251))) (node (node (lf 84022336846697872777953286) (lf 119855827861576) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261814) (lf 8412670160794827784246) (lf 136352328261814) (lf 136352328261814)) (node (lf 15772475619) (lf 8191147077034557440008) (lf 15772475619) (lf 15772475619)) (node (lf 3359031) (lf 7305658338692754096160) (lf 3359031) (lf 3359031))) (node (node (lf 14966841503) (lf 105557411659800) (lf 14966841503) (lf 14966841503)) (node (lf 106115557171361) (lf 1035933474257289280) (lf 106115557171361) (lf 106115557171361)) (node (lf 15638257893) (lf 7453205258689818394636) (lf 15638257893) (lf 15638257893)) (node (lf 3506533) (lf 8560054953404329705510) (lf 3506533) (lf 3506533))) (node (node (lf 1333122667527847972) (lf 981879282806980652) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 15772377291) (lf 134704670924888) (lf 15772377291) (lf 15772377291)) (node (lf 2007219) (lf 8560027921910960783380) (lf 2007219) (lf 2007219)) (node (lf 119855827861528) (lf 8560199081786545356862) (lf 119855827861528) (lf 119855827861528))))) (node (node (node (node (lf 1138821) (lf 94562832187399) (lf 1138821) (lf 1138821)) (node (lf 129205167055019) (lf 8043645201829859950636) (lf 129205167055019) (lf 129205167055019)) (node (lf 6107603027) (lf 1103490771094913056) (lf 6107603027) (lf 6107603027)) (node (lf 7986798679) (lf 8781442893991406600212) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887652990688889487364) (lf 1116992772475125814) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11879702701) (lf 981901273039798324) (lf 11879702701) (lf 11879702701)) (node (lf 1794139) (lf 7010456377123196321800) (lf 1794139) (lf 1794139)) (node (lf 3211543) (lf 6051252716781923729434) (lf 3211543) (lf 3211543))) (node (node (lf 10330573015638421454868) (lf 125353386082390) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 855787295844221082) (lf 8486367067296275890234) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 125909316706469) (lf 8560181037701221892104) (lf 125909316706469) (lf 125909316706469)) (node (lf 3522881) (lf 7969876233336327274528) (lf 3522881) (lf 3522881))) (node (node (lf 15235063971) (lf 981886979388424216) (lf 15235063971) (lf 15235063971)) (node (lf 14161633475) (lf 125351037157448) (lf 14161633475) (lf 14161633475)) (node (lf 130857656139946) (lf 909828289194442764) (lf 130857656139946) (lf 130857656139946)) (node (lf 3506547) (lf 8560181054193896308774) (lf 3506547) (lf 3506547)))) (node (node (node (lf 1409359877) (lf 102258474123275) (lf 1409359877) (lf 1409359877)) (node (lf 11068262641749675245580) (lf 9150539918246993887276) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 12544308434414017740820) (lf 1103509466550960216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 136905775325369) (lf 8559982887014198624278) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 3288473609) (lf 1053944574500093963) (lf 3288473609) (lf 3288473609)) (node (lf 1387172460461703188) (lf 1117018059967332404) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 990912328639266970) (lf 828752500516749320) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3473693) (lf 7305658335394219212826) (lf 3473693) (lf 3473693))) (node (node (lf 2214813717) (lf 1035953267681312868) (lf 2214813717) (lf 2214813717)) (node (lf 106115691405495) (lf 981886979388653626) (lf 106115691405495) (lf 106115691405495)) (node (lf 108203214755541699262988326) (lf 828743704692031500) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3293515) (lf 6494019616045590200356) (lf 3293515) (lf 3293515))) (node (node (lf 125355869642914) (lf 125351037042712) (lf 125355869642914) (lf 125355869642914)) (node (lf 47834058006599) (lf 1053958868151484500) (lf 47834058006599) (lf 47834058006599)) (node (lf 1958123) (lf 7969669061156398088212) (lf 1958123) (lf 1958123)) (node (lf 3473789) (lf 972878686393663536) (lf 3473789) (lf 3473789)))) (node (node (node (lf 13221666949) (lf 125353654517812) (lf 13221666949) (lf 13221666949)) (node (lf 792728653582860428) (lf 100060390408244) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 52232641372183) (lf 5534689829625983565832) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577847487) (lf 7969732112650693017622) (lf 16577847487) (lf 16577847487))) (node (node (lf 1220629) (lf 1026926277485690944) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 8486367065097252634678) (lf 101717107859607) (lf 101717107859607)) (node (lf 193520355442720) (lf 6494019600652427411464) (lf 193520355442720) (lf 193520355442720)) (node (lf 3391789) (lf 8560199061995336056858) (lf 3391789) (lf 3391789))) (node (node (lf 4228112407) (lf 837764092583575576) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1026926274868215872) (lf 35738356162593) (lf 35738356162593)) (node (lf 9076870067985174806694) (lf 6272586616372495335436) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3211615) (lf 972878685588357156) (lf 3211615) (lf 3211615))) (node (node (lf 1035927981531652230) (lf 1035953265466703896) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 57729259986953) (lf 1053967664244621398) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 7010483405318030360596) (lf 974931) (lf 974931)) (node (lf 102263909990424) (lf 1044942878038360132) (lf 102263909990424) (lf 102263909990424)))) (node (node (node (lf 9195012228) (lf 954863185621057590) (lf 9195012228) (lf 9195012228)) (node (lf 11879702695) (lf 105557948629044) (lf 11879702695) (lf 11879702695)) (node (lf 5973385289) (lf 6124994647185017716744) (lf 5973385289) (lf 5973385289)) (node (lf 3178761) (lf 891813891356016662) (lf 3178761) (lf 3178761))) (node (node (lf 100615985488019) (lf 128651921014856) (lf 100615985488019) (lf 100615985488019)) (node (lf 1531963) (lf 981884780365398070) (lf 1531963) (lf 1531963)) (node (lf 15772442787) (lf 891813890416492552) (lf 15772442787) (lf 15772442787)) (node (lf 3359035) (lf 8560036935707285307424) (lf 3359035) (lf 3359035))) (node (node (lf 270361) (lf 126450682724376) (lf 270361) (lf 270361)) (node (lf 869299194305118368) (lf 8486484164185122619456) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136355080093924) (lf 7453223273088327909388) (lf 136355080093924) (lf 136355080093924)) (node (lf 3424615) (lf 7969786164642314584102) (lf 3424615) (lf 3424615))) (node (node (lf 32438747504683) (lf 1116987273641361452) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663117) (lf 134702523547656) (lf 1663117) (lf 1663117)) (node (lf 1859795) (lf 7231871355800711905300) (lf 1859795) (lf 1859795)) (node (lf 125351036649483) (lf 8560262135479863541828) (lf 125351036649483) (lf 125351036649483))))) (node (node (node (node (lf 1138823) (lf 94567328825388) (lf 1138823) (lf 1138823)) (node (lf 8633913991695816810634) (lf 9150449846254446313516) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 6107586579) (lf 747687706351681572) (lf 6107586579) (lf 6107586579)) (node (lf 16712130791) (lf 7305793440084505690132) (lf 16712130791) (lf 16712130791))) (node (node (lf 385041) (lf 102263910105146) (lf 385041) (lf 385041)) (node (lf 1466419) (lf 1117009263874179124) (lf 1466419) (lf 1466419)) (node (lf 12765696389844703002650) (lf 6125039683181291503624) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3326231) (lf 828750302701420570) (lf 3326231) (lf 3326231))) (node (node (lf 3959644179) (lf 126453166162006) (lf 3959644179) (lf 3959644179)) (node (lf 12953559227) (lf 102260353335354) (lf 12953559227) (lf 12953559227)) (node (lf 1099004218327990436) (lf 8781559980984648679432) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3227973) (lf 8191264183819008819232) (lf 3227973) (lf 3227973))) (node (node (lf 12013887651) (lf 1116994970222805016) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1026940568519524424) (lf 55531042054213) (lf 55531042054213)) (node (lf 7315742821) (lf 8560199054298754662412) (lf 7315742821) (lf 7315742821)) (node (lf 3408249) (lf 8191327237512327004198) (lf 3408249) (lf 3408249)))) (node (node (node (lf 4630618117) (lf 105562444922932) (lf 4630618117) (lf 4630618117)) (node (lf 11068532859376786243596) (lf 1116987273641639980) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 121510599237781) (lf 5682227753418909384712) (lf 121510599237781) (lf 121510599237781)) (node (lf 1121531563521802424) (lf 6493974572352735019030) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1812111379) (lf 1116994971498381370) (lf 1812111379) (lf 1812111379)) (node (lf 34638307680279) (lf 7084387493895012302902) (lf 34638307680279) (lf 34638307680279)) (node (lf 1826911) (lf 8560027915313891016712) (lf 1826911) (lf 1826911)) (node (lf 3227943) (lf 7453250302382673575962) (lf 3227943) (lf 3227943))) (node (node (lf 156132798840852) (lf 1053967666459263076) (lf 156132798840852) (lf 156132798840852)) (node (lf 12953575607) (lf 1116994970223034426) (lf 12953575607) (lf 12953575607)) (node (lf 128108608643239) (lf 7453151215494289850380) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424597) (lf 7969759141945038684196) (lf 3424597) (lf 3424597))) (node (node (lf 125355869642884) (lf 116554004594712) (lf 125355869642884) (lf 125355869642884)) (node (lf 98531217785703672605851654) (lf 8634058127770183745620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040943847) (lf 6272586620770541846548) (lf 16040943847) (lf 16040943847)) (node (lf 9059893259) (lf 7969876242132420296752) (lf 9059893259) (lf 9059893259)))) (node (node (node (lf 188423) (lf 128651921014836) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 1026920777309929524) (lf 1433647) (lf 1433647)) (node (lf 103367511432038939215052822) (lf 6124985639985762959368) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16510730430) (lf 7305658333195195957270) (lf 16510730430) (lf 16510730430))) (node (node (lf 5704687637) (lf 1053947873035026443) (lf 5704687637) (lf 5704687637)) (node (lf 9076653869361651925158) (lf 100061330079798) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1859683) (lf 7453250292487068925960) (lf 1859683) (lf 1859683)) (node (lf 3211569) (lf 6493992592248802672672) (lf 3211569) (lf 3211569))) (node (node (lf 10805829783) (lf 94563771711512) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 954868679890862144) (lf 175926222913568) (lf 175926222913568)) (node (lf 7047274597) (lf 7453178237092054122508) (lf 7047274597) (lf 7047274597)) (node (lf 3440993) (lf 8560145024297365651492) (lf 3440993) (lf 3440993))) (node (node (lf 7046750245) (lf 1117019159478976536) (lf 7046750245) (lf 7046750245)) (node (lf 57730333745161) (lf 1117021358502264918) (lf 57730333745161) (lf 57730333745161)) (node (lf 1007667) (lf 7969714097152671875092) (lf 1007667) (lf 1007667)) (node (lf 9060286488) (lf 1044943977549987910) (lf 9060286488) (lf 9060286488)))) (node (node (node (lf 1138699) (lf 100061329932299) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 1026926274868150324) (lf 12819226795) (lf 12819226795)) (node (lf 48933972287513) (lf 7010438362724686807048) (lf 48933972287513) (lf 48933972287513)) (node (lf 3326217) (lf 1044936278686892054) (lf 3326217) (lf 3326217))) (node (node (lf 100066162565254) (lf 981901276328181844) (lf 100066162565254) (lf 100066162565254)) (node (lf 11585104751532957843482) (lf 8412697182392592056374) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 59930162520101) (lf 1044936277747367944) (lf 59930162520101) (lf 59930162520101)) (node (lf 3506491) (lf 828759099197227040) (lf 3506491) (lf 3506491))) (node (node (lf 1319070) (lf 864791188308672536) (lf 1319070) (lf 1319070)) (node (lf 1597507) (lf 8634103152771341254720) (lf 1597507) (lf 1597507)) (node (lf 61030076801099) (lf 7305658327697637818380) (lf 61030076801099) (lf 61030076801099)) (node (lf 3441003) (lf 891813892429758502) (lf 3441003) (lf 3441003))) (node (node (lf 58827831894059) (lf 819749695953223724) (lf 58827831894059) (lf 58827831894059)) (node (lf 1613965) (lf 1103463281961631756) (lf 1613965) (lf 1613965)) (node (lf 2007157) (lf 8560036929110215540756) (lf 2007157) (lf 2007157)) (node (lf 126453166161944) (lf 8560262138778398425162) (lf 126453166161944) (lf 126453166161944)))))) (node (node (node (node (node (lf 155659) (lf 94567060111404) (lf 155659) (lf 155659)) (node (lf 90068884532267569981440010) (lf 7822257251347178405932) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6375989323) (lf 747680009770287126) (lf 6375989323) (lf 6375989323)) (node (lf 2040053) (lf 8560054943508725055508) (lf 2040053) (lf 2040053))) (node (node (lf 1155211) (lf 1026920777309929483) (lf 1155211) (lf 1155211)) (node (lf 8781505959783715651750) (lf 5771952180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 66526426767385) (lf 8191029983444245594120) (lf 66526426767385) (lf 66526426767385)) (node (lf 3162383) (lf 7453376400973216923670) (lf 3162383) (lf 3162383))) (node (node (lf 18143619768329) (lf 1035944471856726100) (lf 18143619768329) (lf 18143619768329)) (node (lf 103916399648939) (lf 9150620988537844842550) (lf 103916399648939) (lf 103916399648939)) (node (lf 107598678076773038304280644) (lf 8560145008904202862600) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3309887) (lf 891813892027105312) (lf 3309887) (lf 3309887))) (node (node (lf 2617548835) (lf 1035927976698888216) (lf 2617548835) (lf 2617548835)) (node (lf 13356277955) (lf 116554004594760) (lf 13356277955) (lf 13356277955)) (node (lf 109412288167125515646877738) (lf 7453250294686092181516) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3309935) (lf 1071957877524906022) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1335435) (lf 1053936877918584843) (lf 1335435) (lf 1335435)) (node (lf 24741897609229) (lf 1053936877918814252) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569875) (lf 1103492970520854566) (lf 14698569875) (lf 14698569875)) (node (lf 2039929) (lf 8560262109091584475156) (lf 2039929) (lf 2039929))) (node (node (lf 1433735) (lf 102263910219834) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 136347495612468) (lf 12550856883) (lf 12550856883)) (node (lf 121510733373595) (lf 7453205256490795139080) (lf 121510733373595) (lf 121510733373595)) (node (lf 3195163) (lf 8560009910810986151962) (lf 3195163) (lf 3195163))) (node (node (lf 120409073901723) (lf 1026940568519524363) (lf 120409073901723) (lf 120409073901723)) (node (lf 35738356244535) (lf 1116994970222919738) (lf 35738356244535) (lf 35738356244535)) (node (lf 61029942616103) (lf 5534689831825006821388) (lf 61029942616103) (lf 61029942616103)) (node (lf 3260743) (lf 6494001601647080685604) (lf 3260743) (lf 3260743))) (node (node (lf 6778363941) (lf 1026926274868150296) (lf 6778363941) (lf 6778363941)) (node (lf 125908377182403) (lf 1053967664244621384) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076833871) (lf 6124994653782087483412) (lf 61030076833871) (lf 61030076833871)) (node (lf 3539321) (lf 909828291207708714) (lf 3539321) (lf 3539321)))) (node (node (node (lf 10000343173) (lf 116557561364532) (lf 10000343173) (lf 10000343173)) (node (lf 95119232770189) (lf 8634103141776224976940) (lf 95119232770189) (lf 95119232770189)) (node (lf 9002984002601856041108) (lf 6493884492663606050824) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1007725) (lf 7969714098252183502870) (lf 1007725) (lf 1007725))) (node (node (lf 14161191059) (lf 954868683447631936) (lf 14161191059) (lf 14161191059)) (node (lf 11437512780695877238806) (lf 8486340043499488362550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376054815) (lf 7231871349203642138632) (lf 6376054815) (lf 6376054815)) (node (lf 3522857) (lf 999900282681540634) (lf 3522857) (lf 3522857))) (node (node (lf 2214846491) (lf 1053968765970890854) (lf 2214846491) (lf 2214846491)) (node (lf 12819325111) (lf 8634103149472806371386) (lf 12819325111) (lf 12819325111)) (node (lf 127008828350631) (lf 5903633720499123699724) (lf 127008828350631) (lf 127008828350631)) (node (lf 3424599) (lf 7453277329477995986980) (lf 3424599) (lf 3424599))) (node (node (lf 6912663591) (lf 119852807929880) (lf 6912663591) (lf 6912663591)) (node (lf 15436669062) (lf 8634112170965712289876) (lf 15436669062) (lf 15436669062)) (node (lf 1958065) (lf 7453178241490100633620) (lf 1958065) (lf 1958065)) (node (lf 9328558104) (lf 8560199074089963962416) (lf 9328558104) (lf 9328558104)))) (node (node (node (lf 1368199) (lf 837769595309211702) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 102259413696564) (lf 3154468903) (lf 3154468903)) (node (lf 48934106603545) (lf 7969660047360073564168) (lf 48934106603545) (lf 48934106603545)) (node (lf 3227907) (lf 828755799991205910) (lf 3227907) (lf 3227907))) (node (node (lf 116558232961156) (lf 116557561364552) (lf 116558232961156) (lf 116558232961156)) (node (lf 136902151184567) (lf 1116992771199664182) (lf 136902151184567) (lf 136902151184567)) (node (lf 15772459235) (lf 7305703361494888349704) (lf 15772459235) (lf 15772459235)) (node (lf 3473717) (lf 8560027928508030550048) (lf 3473717) (lf 3473717))) (node (node (lf 14966579355) (lf 1116987273641295896) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 9150539929242110165056) (lf 106115691389089) (lf 106115691389089)) (node (lf 8121032805) (lf 828750301761896460) (lf 8121032805) (lf 8121032805)) (node (lf 3391845) (lf 8781695104366632828964) (lf 3391845) (lf 3391845))) (node (node (lf 7046832165) (lf 94562832252972) (lf 7046832165) (lf 7046832165)) (node (lf 99740291233317385788735498) (lf 9150621013826612281444) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023669) (lf 828752501322055700) (lf 2023669) (lf 2023669)) (node (lf 9060401176) (lf 1044957171689521246) (lf 9060401176) (lf 9060401176))))) (node (node (node (node (lf 548899) (lf 837764092583575563) (lf 548899) (lf 548899)) (node (lf 102815948431523) (lf 864785691287486508) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449862223) (lf 765696606900404250) (lf 7449862223) (lf 7449862223)) (node (lf 8121147495) (lf 7453277320681902964756) (lf 8121147495) (lf 8121147495))) (node (node (lf 1155085) (lf 1035927979182309430) (lf 1155085) (lf 1155085)) (node (lf 3288702993) (lf 128649974579252) (lf 3288702993) (lf 3288702993)) (node (lf 16644776148) (lf 6051225685288554807304) (lf 16644776148) (lf 16644776148)) (node (lf 3293455) (lf 8781559988681230073878) (lf 3293455) (lf 3293455))) (node (node (lf 48930482233365) (lf 1117009265149542484) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911211163) (lf 864793388808405050) (lf 105015911211163) (lf 105015911211163)) (node (lf 107598678076773038304034852) (lf 7453376393276635529224) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3408193) (lf 7305766425083811184672) (lf 3408193) (lf 3408193))) (node (node (lf 11208532131) (lf 102259413696536) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 1053958868151468104) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 7453277316283856453644) (lf 131407411765419) (lf 131407411765419)) (node (lf 3391859) (lf 7453376409769309945894) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1597603) (lf 100059182432267) (lf 1597603) (lf 1597603)) (node (lf 59926672416805) (lf 8412670155297269645356) (lf 59926672416805) (lf 59926672416805)) (node (lf 48933972254741) (lf 1103490773510832196) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988130267224) (lf 828747003898052630) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 2214731789) (lf 1026922978950807610) (lf 2214731789) (lf 2214731789)) (node (lf 12550824083) (lf 1117012562409111604) (lf 12550824083) (lf 12550824083)) (node (lf 999920078253867210) (lf 6125057697579801018376) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3375389) (lf 7305649328194964455450) (lf 3375389) (lf 3375389))) (node (node (lf 981886983952621706) (lf 1053962168901124186) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96111964126363120197550110) (lf 8486457139288823463994) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 61029808136231) (lf 6124985642184786214924) (lf 61029808136231) (lf 61029808136231)) (node (lf 3162443) (lf 7969741127546529169444) (lf 3162443) (lf 3162443))) (node (node (lf 125905692565667) (lf 116553870278680) (lf 125905692565667) (lf 125905692565667)) (node (lf 125908377182341) (lf 1117021358502264904) (lf 125908377182341) (lf 125908377182341)) (node (lf 1648378493358686254) (lf 7010438369321756573716) (lf 1648378493358686254) (lf 1648378493358686254)) (node (lf 3391869) (lf 882806693846089776) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074117765) (lf 119852807651339) (lf 11074117765) (lf 11074117765)) (node (lf 103915728511117) (lf 9150638997438796218412) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 7453115184498247565320) (lf 48934106488855) (lf 48934106488855)) (node (lf 1810621) (lf 6493992586751244533782) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 981890277923356683) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 864791189785149494) (lf 105015777091751) (lf 105015777091751)) (node (lf 14967062686) (lf 8191102041038283653128) (lf 14967062686) (lf 14967062686)) (node (lf 3309867) (lf 7453376403172240179226) (lf 3309867) (lf 3309867))) (node (node (lf 2080595991) (lf 1117021359777448042) (lf 2080595991) (lf 2080595991)) (node (lf 12819292319) (lf 954868679756546112) (lf 12819292319) (lf 12819292319)) (node (lf 8781695141208057757862) (lf 8559964867118130970636) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440987) (lf 882806693040783396) (lf 3440987) (lf 3440987))) (node (node (lf 819750800901554310) (lf 136347495612440) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 40136939708425) (lf 1053962166686400598) (lf 40136939708425) (lf 40136939708425)) (node (lf 958547) (lf 6272613642368306118676) (lf 958547) (lf 958547)) (node (lf 102258473893895) (lf 972881985465417790) (lf 102258473893895) (lf 102258473893895)))) (node (node (node (lf 4899086345) (lf 864791188308672523) (lf 4899086345) (lf 4899086345)) (node (lf 7449468967) (lf 1035930175722176564) (lf 7449468967) (lf 7449468967)) (node (lf 66526426882121) (lf 5682272789415183171592) (lf 66526426882121) (lf 66526426882121)) (node (lf 3514795) (lf 7969786155846221561878) (lf 3514795) (lf 3514795))) (node (node (lf 84023517438318590189256710) (lf 119856096297032) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16644513974) (lf 8486457137089800208438) (lf 16644513974) (lf 16644513974)) (node (lf 15504007363) (lf 8560081958509419560968) (lf 15504007363) (lf 15504007363)) (node (lf 3408183) (lf 7453232291282698944544) (lf 3408183) (lf 3408183))) (node (node (lf 8191210140627843104918) (lf 4832264216) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115557105825) (lf 1053947873035206720) (lf 106115557105825) (lf 106115557105825)) (node (lf 136904835916005) (lf 7969714092754625363980) (lf 136904835916005) (lf 136904835916005)) (node (lf 3539301) (lf 828759099599880230) (lf 3539301) (lf 3539301))) (node (node (lf 1333122666856742920) (lf 1026915279751774252) (lf 1333122666856742920) (lf 1333122666856742920)) (node (lf 1053962173196812426) (lf 1103464381204840456) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2023651) (lf 6272640663966070390804) (lf 2023651) (lf 2023651)) (node (lf 119852807421963) (lf 8560262132181328658494) (lf 119852807421963) (lf 119852807421963))))) (node (node (node (node (lf 1204357) (lf 94562832187403) (lf 1204357) (lf 1204357)) (node (lf 129205167022243) (lf 8412580083304722071596) (lf 129205167022243) (lf 129205167022243)) (node (lf 6107619411) (lf 1103492970118201376) (lf 6107619411) (lf 6107619411)) (node (lf 7986798647) (lf 909828289731313684) (lf 7986798647) (lf 7986798647))) (node (node (lf 11610988677) (lf 864793387331960843) (lf 11610988677) (lf 11610988677)) (node (lf 12953460911) (lf 1026937269984591924) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 7305604282303086018568) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227927) (lf 6125039693076896153626) (lf 3227927) (lf 3227927))) (node (node (lf 10330573015638421438472) (lf 125353654517846) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 855787295844155546) (lf 8633941019886220738618) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 128108474179749) (lf 8781541966586139164680) (lf 128108474179749) (lf 128108474179749)) (node (lf 3547567) (lf 8560172043696106668064) (lf 3547567) (lf 3547567))) (node (node (lf 11476983971) (lf 1026922976333217816) (lf 11476983971) (lf 11476983971)) (node (lf 15235375299) (lf 126450683002952) (lf 15235375299) (lf 15235375299)) (node (lf 130857655943338) (lf 1044936278015803404) (lf 130857655943338) (lf 130857655943338)) (node (lf 3539315) (lf 8191264187117543702566) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630585349) (lf 102263909990452) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786292772) (lf 981879282807259180) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 12544308436063486509076) (lf 1044953869060997208) (lf 12544308436063486509076) (lf 12544308436063486509076)) (node (lf 136904835801273) (lf 6051252714582900473878) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 3288604689) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 1053968763756265524) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 14832853205) (lf 7305649318299359805448) (lf 14832853205) (lf 14832853205)) (node (lf 3490077) (lf 7453232287984164061210) (lf 3490077) (lf 3490077))) (node (node (lf 2214813709) (lf 1035953265466703883) (lf 2214813709) (lf 2214813709)) (node (lf 106115691405487) (lf 1026922976333447226) (lf 106115691405487) (lf 106115691405487)) (node (lf 108203214782563847118569510) (lf 7010429357724455305228) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3342667) (lf 828755800930730020) (lf 3342667) (lf 3342667))) (node (node (lf 1026915284114751620) (lf 126450682888216) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 56630687899719) (lf 1117009263874195540) (lf 56630687899719) (lf 56630687899719)) (node (lf 16040943791) (lf 8559964871516177481748) (lf 16040943791) (lf 16040943791)) (node (lf 3506557) (lf 1044936280431722544) (lf 3506557) (lf 3506557)))) (node (node (node (lf 13221798021) (lf 126452897726516) (lf 13221798021) (lf 13221798021)) (node (lf 846773498580123788) (lf 954863182198259764) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 103367511432038939215151174) (lf 5682263782215928414216) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577716415) (lf 6494001593950499291158) (lf 16577716415) (lf 16577716415))) (node (node (lf 3556974613) (lf 1035933476472012864) (lf 3556974613) (lf 3556974613)) (node (lf 135802102669479) (lf 8633941017687197483062) (lf 135802102669479) (lf 135802102669479)) (node (lf 23623090208) (lf 828755799051681800) (lf 23623090208) (lf 23623090208)) (node (lf 3457325) (lf 8781559990880253329434) (lf 3457325) (lf 3457325))) (node (node (lf 6375596055) (lf 864785690750451736) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028272) (lf 1035933474257174592) (lf 175926223028272) (lf 175926223028272)) (node (lf 1908841) (lf 828747003226963980) (lf 1908841) (lf 1908841)) (node (lf 3318163) (lf 1044936279626416164) (lf 3318163) (lf 3318163))) (node (node (lf 8486322024707295297670) (lf 1053967664244621336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745221) (lf 1117018059967332438) (lf 57730333745221) (lf 57730333745221)) (node (lf 974899) (lf 7231844334202947633172) (lf 974899) (lf 974899)) (node (lf 105562176487448) (lf 1071964475802632260) (lf 105562176487448) (lf 105562176487448)))) (node (node (node (lf 9195012228) (lf 954863182198259723) (lf 9195012228) (lf 9195012228)) (node (lf 12819243183) (lf 954868679756480564) (lf 12819243183) (lf 12819243183)) (node (lf 8120901717) (lf 6272568599774962565128) (lf 8120901717) (lf 8120901717)) (node (lf 3211529) (lf 909828289865531414) (lf 3211529) (lf 3211529))) (node (node (lf 819742003734659206) (lf 136348502523976) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 34638576050203) (lf 1026920777310191670) (lf 34638576050203) (lf 34638576050203)) (node (lf 8634112179769926238370) (lf 909828288926007304) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3391803) (lf 7305676353091263610912) (lf 3391803) (lf 3391803))) (node (node (lf 532513) (lf 128649974415384) (lf 532513) (lf 532513)) (node (lf 869299194305052832) (lf 8634058116775067467840) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925227) (lf 7969732107153134878732) (lf 1925227) (lf 1925227)) (node (lf 3457383) (lf 8560081975002093977638) (lf 3457383) (lf 3457383))) (node (node (lf 32438613270563) (lf 7084369473998944649260) (lf 32438613270563) (lf 32438613270563)) (node (lf 13624713357) (lf 891787500862357512) (lf 13624713357) (lf 13624713357)) (node (lf 1859763) (lf 7305658332095684329492) (lf 1859763) (lf 1859763)) (node (lf 125353654517784) (lf 8781623064364780814404) (lf 125353654517784) (lf 125353654517784))))) (node (node (node (node (lf 1204359) (lf 981879286095626284) (lf 1204359) (lf 1204359)) (node (lf 8633913991695749628042) (lf 954857684640268332) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14698586323) (lf 1103492970386636836) (lf 14698586323) (lf 14698586323)) (node (lf 16712130743) (lf 8560172037099036901396) (lf 16712130743) (lf 16712130743))) (node (node (lf 81605370723245044590002182) (lf 954865381221548043) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 3691421747) (lf 119852807929908) (lf 3691421747) (lf 3691421747)) (node (lf 12765696389844702937114) (lf 6493974564656153624584) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3408153) (lf 7231844337501482516506) (lf 3408153) (lf 3408153))) (node (node (lf 6107389979) (lf 128652189450326) (lf 6107389979) (lf 6107389979)) (node (lf 12685107373) (lf 981886979388538938) (lf 12685107373) (lf 12685107373)) (node (lf 1099005867796758692) (lf 8191327221019652587528) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3342661) (lf 8560199065293870940192) (lf 3342661) (lf 3342661))) (node (node (lf 15235113123) (lf 105557948629016) (lf 15235113123) (lf 15235113123)) (node (lf 11953868501719538221060) (lf 1035947767908483144) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7315742765) (lf 8191327223218675843084) (lf 7315742765) (lf 7315742765)) (node (lf 3424633) (lf 8560262118987189125158) (lf 3424633) (lf 3424633)))) (node (node (node (lf 2483200005) (lf 9060286516) (lf 2483200005) (lf 2483200005)) (node (lf 97318390292645) (lf 8486484153190006341676) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307415701) (lf 5903588682303826657288) (lf 119311307415701) (lf 119311307415701)) (node (lf 1121530463204868280) (lf 828750302432985110) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 1812127763) (lf 105562176553024) (lf 1812127763) (lf 1812127763)) (node (lf 34638307581975) (lf 837769591081353270) (lf 34638307581975) (lf 34638307581975)) (node (lf 6376087639) (lf 6272640657369000624136) (lf 6376087639) (lf 6376087639)) (node (lf 3260711) (lf 7453277323980437848090) (lf 3260711) (lf 3260711))) (node (node (lf 156132798840844) (lf 1117018059967332359) (lf 156132798840844) (lf 156132798840844)) (node (lf 12953575599) (lf 8412697184591615311930) (lf 12953575599) (lf 12953575599)) (node (lf 131407277777095) (lf 7969660049559096819724) (lf 131407277777095) (lf 131407277777095)) (node (lf 3473749) (lf 828759099465662500) (lf 3473749) (lf 3473749))) (node (node (lf 3154436131) (lf 1026937269984591896) (lf 3154436131) (lf 3154436131)) (node (lf 98531217821735768226848774) (lf 9150566961834990714964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16040943791) (lf 6493947549655459119124) (lf 16040943791) (lf 16040943791)) (node (lf 119856096296967) (lf 7453376415266868084784) (lf 119856096296967) (lf 119856096296967)))) (node (node (node (lf 319495) (lf 128652189450292) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 1035927976698888244) (lf 3288719403) (lf 3288719403)) (node (lf 1777753) (lf 6493920521460625080328) (lf 1777753) (lf 1777753)) (node (lf 16510599358) (lf 7453232285785140805654) (lf 16510599358) (lf 16510599358))) (node (node (lf 10000416900) (lf 1116998269764829248) (lf 10000416900) (lf 10000416900)) (node (lf 9076653869361651925142) (lf 981884780365283382) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6913040483) (lf 8560054936911655288840) (lf 6913040483) (lf 6913040483)) (node (lf 3309873) (lf 828752502127362080) (lf 3309873) (lf 3309873))) (node (node (lf 12819112095) (lf 981879282806915096) (lf 12819112095) (lf 12819112095)) (node (lf 106115691421881) (lf 8043735284817523802176) (lf 106115691421881) (lf 106115691421881)) (node (lf 66527500755017) (lf 7969687071156861091852) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490145) (lf 7969885242734605287460) (lf 3490145) (lf 3490145))) (node (node (lf 3288653833) (lf 1117021358502264856) (lf 3288653833) (lf 3288653833)) (node (lf 99135754527523827993837576) (lf 9150612001129799385178) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 811091) (lf 8191075026037589147668) (lf 811091) (lf 811091)) (node (lf 9328721944) (lf 1071965575314260038) (lf 9328721944) (lf 9328721944)))) (node (node (node (lf 106507) (lf 100064886964278) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 1035933474257109044) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 7231799291609604079624) (lf 66526426865689) (lf 66526426865689)) (node (lf 3178765) (lf 7453340372176197894166) (lf 3178765) (lf 3178765))) (node (node (lf 819742003734659206) (lf 1026937269984591883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11585104749883086422042) (lf 9150566945342316298294) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 59930430971973) (lf 1071957875511640072) (lf 59930430971973) (lf 59930430971973)) (node (lf 3522875) (lf 7305703374689027883040) (lf 3522875) (lf 3522875))) (node (node (lf 12886220958) (lf 100060390408216) (lf 12886220958) (lf 12886220958)) (node (lf 4765294659) (lf 9150611986836148224064) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 7453232280287582666764) (lf 61030076604459) (lf 61030076604459)) (node (lf 3457387) (lf 909828290939273254) (lf 3457387) (lf 3457387))) (node (node (lf 58827831861283) (lf 8412535047308448284716) (lf 58827831861283) (lf 58827831861283)) (node (lf 1810573) (lf 1103490769752735756) (lf 1810573) (lf 1810573)) (node (lf 991349) (lf 8781397857995132813332) (lf 991349) (lf 991349)) (node (lf 128652189450264) (lf 8560289168072744091736) (lf 128652189450264) (lf 128652189450264)))))) (node (node (node (node (node (lf 548875) (lf 94561490010123) (lf 548875) (lf 548875)) (node (lf 96218878664867) (lf 8043618180232095678508) (lf 96218878664867) (lf 96218878664867)) (node (lf 7449731147) (lf 1103489670912180246) (lf 7449731147) (lf 7449731147)) (node (lf 2007269) (lf 828759098391920660) (lf 2007269) (lf 2007269))) (node (node (lf 1269899) (lf 1026920779927552054) (lf 1269899) (lf 1269899)) (node (lf 1450033) (lf 119852807815220) (lf 1450033) (lf 1450033)) (node (lf 16644776148) (lf 8559964864919107715080) (lf 16644776148) (lf 16644776148)) (node (lf 3211535) (lf 7969903249436533407766) (lf 3211535) (lf 3211535))) (node (node (lf 48930482233367) (lf 1053958868151468043) (lf 48930482233367) (lf 48930482233367)) (node (lf 103916399583387) (lf 9150639002936354357302) (lf 103916399583387) (lf 103916399583387)) (node (lf 107598678076773038304280612) (lf 7305793433487435923464) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3326271) (lf 909828290536620064) (lf 3326271) (lf 3326271))) (node (node (lf 2885984291) (lf 1053942375476805656) (lf 2885984291) (lf 2885984291)) (node (lf 13624713411) (lf 981901273039798344) (lf 13624713411) (lf 13624713411)) (node (lf 109412288176132714901618730) (lf 7969759128750899150860) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (node (lf 3342703) (lf 7453340380972290916390) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1597579) (lf 1116987273641295883) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 1116987273641525292) (lf 59926403964965) (lf 59926403964965)) (node (lf 981901281160872082) (lf 972868787232243750) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 13872496543863466164312) (lf 8781695095570539806740) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1433759) (lf 981886982408585274) (lf 1433759) (lf 1433759)) (node (lf 12282388643) (lf 1026940568519524404) (lf 12282388643) (lf 12282388643)) (node (lf 122610245066955) (lf 7969714090555602108424) (lf 122610245066955) (lf 122610245066955)) (node (lf 3244315) (lf 6272631660065350516762) (lf 3244315) (lf 3244315))) (node (node (lf 120409073868947) (lf 1035947770123173978) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244527) (lf 954865381355978810) (lf 35738356244527) (lf 35738356244527)) (node (lf 57731273252903) (lf 5682263784414951669772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3293511) (lf 828753601907441700) (lf 3293511) (lf 3293511))) (node (node (lf 6778429477) (lf 1035933474257109016) (lf 6778429477) (lf 6778429477)) (node (lf 15369674949) (lf 1117018059967332424) (lf 15369674949) (lf 15369674949)) (node (lf 61030076833839) (lf 6272568606372032331796) (lf 61030076833839) (lf 61030076833839)) (node (lf 3187075) (lf 1044936280029069354) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 9060401204) (lf 11074084997) (lf 11074084997)) (node (lf 103915460059277) (lf 9150611975841031946284) (lf 103915460059277) (lf 103915460059277)) (node (lf 9003002017000365523092) (lf 828739306377019400) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 208915397509228) (lf 8191075027137100775446) (lf 208915397509228) (lf 208915397509228))) (node (node (lf 10403111059) (lf 105562176667712) (lf 10403111059) (lf 10403111059)) (node (lf 11437512784544503480342) (lf 9150422830154240180278) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 52232909938767) (lf 7305658325498614562824) (lf 52232909938767) (lf 52232909938767)) (node (lf 3195179) (lf 7453340374375221149722) (lf 3195179) (lf 3195179))) (node (node (lf 2214846487) (lf 1117019160485757030) (lf 2214846487) (lf 2214846487)) (node (lf 12819325103) (lf 9150611983537613340730) (lf 12819325103) (lf 12819325103)) (node (lf 131407143297191) (lf 6051207673089068548108) (lf 131407143297191) (lf 131407143297191)) (node (lf 3490135) (lf 7969786163542802956324) (lf 3490135) (lf 3490135))) (node (node (lf 88859811120685952352403462) (lf 125351037157400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126457193447558) (lf 9150621005030519259220) (lf 126457193447558) (lf 126457193447558)) (node (lf 1908913) (lf 7969687075554907602964) (lf 1908913) (lf 1908913)) (node (lf 100064618266648) (lf 8191327243009885143088) (lf 100064618266648) (lf 100064618266648)))) (node (node (node (lf 1630343) (lf 837769590141796363) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 954865381221548084) (lf 4228243499) (lf 4228243499)) (node (lf 5973401673) (lf 8191020976244990836744) (lf 5973401673) (lf 5973401673)) (node (lf 3318163) (lf 7453250300183650320406) (lf 3318163) (lf 3318163))) (node (node (lf 14228299908) (lf 9060401224) (lf 14228299908) (lf 14228299908)) (node (lf 12886417590) (lf 954863182332723254) (lf 12886417590) (lf 12886417590)) (node (lf 15369789635) (lf 7453277314084833198088) (lf 15369789635) (lf 15369789635)) (node (lf 3506485) (lf 6494001599448057430048) (lf 3506485) (lf 3506485))) (node (node (lf 12819095703) (lf 100059182432280) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 981890277923536960) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258185) (lf 7231844329804901122060) (lf 7047258185) (lf 7047258185)) (node (lf 3424613) (lf 828755801064947750) (lf 3424613) (lf 3424613))) (node (node (lf 7046733833) (lf 954857684640104492) (lf 7046733833) (lf 7046733833)) (node (lf 14698504387) (lf 9150639028225121796196) (lf 14698504387) (lf 14698504387)) (node (lf 2007267) (lf 7453223277486374420500) (lf 2007267) (lf 2007267)) (node (lf 5771558923) (lf 1071984267011932264) (lf 5771558923) (lf 5771558923))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837764098019508268) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 7822284272944942678060) (lf 129205167038635) (lf 129205167038635)) (node (lf 1728595) (lf 1103492969715548186) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 7969786154746709934100) (lf 8121147479) (lf 8121147479))) (node (node (lf 3020038157) (lf 1053942377691824182) (lf 3020038157) (lf 3020038157)) (node (lf 11215908654132681342992) (lf 136347495497780) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 2031833) (lf 6125012661583527231496) (lf 2031833) (lf 2031833)) (node (lf 3326223) (lf 8560262110191096102934) (lf 3326223) (lf 3326223))) (node (node (lf 48929945329673) (lf 119852807929867) (lf 48929945329673) (lf 48929945329673)) (node (lf 102816351084699) (lf 8043645209526441345082) (lf 102816351084699) (lf 102816351084699)) (node (lf 128108474425541) (lf 7969885227341442498568) (lf 128108474425541) (lf 128108474425541)) (node (lf 3440961) (lf 7453340377673756033056) (lf 3440961) (lf 3440961))) (node (node (lf 11476967587) (lf 954865381221548056) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 1117009263874179144) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 7969786150348663422988) (lf 129207851638955) (lf 129207851638955)) (node (lf 3424627) (lf 7969885243834116915238) (lf 3424627) (lf 3424627)))) (node (node (node (lf 7158066364012550996100) (lf 100064886702132) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 8486457131592242069548) (lf 59926672416781) (lf 59926672416781)) (node (lf 12544308436063486623812) (lf 1103500669115629636) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 136905775456473) (lf 7231817313704694988822) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 3288473613) (lf 1035930175722176523) (lf 3288473613) (lf 3288473613)) (node (lf 837769598262853778) (lf 1035953265466703924) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 999920078253867162) (lf 6272631650169745866760) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3391773) (lf 7453223280784909303834) (lf 3391773) (lf 3391773))) (node (node (lf 981886983751221386) (lf 1117012562409111563) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 11732417495893935505438) (lf 8634031091878768312378) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 108203214782563847118798918) (lf 6272559594774731063308) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3195211) (lf 8560036937906308562980) (lf 3195211) (lf 3195211))) (node (node (lf 125905692565637) (lf 5771952152) (lf 125905692565637) (lf 125905692565637)) (node (lf 1026937276495052932) (lf 1026937269984608340) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 13503516619794991923246) (lf 7231799298206673846292) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3416479) (lf 891813893100847152) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221601413) (lf 119856096297012) (lf 13221601413) (lf 13221601413)) (node (lf 103915460010125) (lf 837769590141796404) (lf 103915460010125) (lf 103915460010125)) (node (lf 52232641470535) (lf 7969624018563054534664) (lf 52232641470535) (lf 52232641470535)) (node (lf 16376365244) (lf 828752501456273430) (lf 16376365244) (lf 16376365244))) (node (node (lf 14161240211) (lf 1026926277217255488) (lf 14161240211) (lf 14161240211)) (node (lf 105015777091735) (lf 8043645207327418089526) (lf 105015777091735) (lf 105015777091735)) (node (lf 6376071201) (lf 8560036922513145774088) (lf 6376071201) (lf 6376071201)) (node (lf 3326251) (lf 7969885237237047148570) (lf 3326251) (lf 3326251))) (node (node (lf 4228112411) (lf 94561490010136) (lf 4228112411) (lf 4228112411)) (node (lf 7084410014100092207262) (lf 105558888218688) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 9076843046387410583718) (lf 6051225687487578062860) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3490139) (lf 891813892295540772) (lf 3490139) (lf 3490139))) (node (node (lf 1035923583015338118) (lf 1026940568519524376) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 57730333745223) (lf 1117012562409111638) (lf 57730333745223) (lf 57730333745223)) (node (lf 1007735) (lf 6493974571253223391252) (lf 1007735) (lf 1007735)) (node (lf 102263641554968) (lf 1044939579503476798) (lf 102263641554968) (lf 102263641554968)))) (node (node (node (lf 4899151881) (lf 100064618414134) (lf 4899151881) (lf 4899151881)) (node (lf 7449600047) (lf 1053944574500094004) (lf 7449600047) (lf 7449600047)) (node (lf 48934106505241) (lf 5903633718300100444168) (lf 48934106505241) (lf 48934106505241)) (node (lf 3547567) (lf 8191147084731138834454) (lf 3547567) (lf 3547567))) (node (node (lf 84023517546408279848181766) (lf 125353654517832) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 136352328261814) (lf 8634031089679745056822) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007331) (lf 855785093397463048) (lf 15504007331) (lf 15504007331)) (node (lf 3424567) (lf 7969741125347505913888) (lf 3424567) (lf 3424567))) (node (node (lf 1318945) (lf 5771788312) (lf 1318945) (lf 1318945)) (node (lf 106115288670369) (lf 1116998268757917760) (lf 106115288670369) (lf 106115288670369)) (node (lf 16712016103) (lf 6493992581253686394892) (lf 16712016103) (lf 16712016103)) (node (lf 3359079) (lf 7305703377987562766374) (lf 3359079) (lf 3359079))) (node (node (lf 1333122667527831560) (lf 1035922479140732972) (lf 1333122667527831560) (lf 1333122667527831560)) (node (lf 1663173) (lf 675614719150833672) (lf 1663173) (lf 1663173)) (node (lf 2023635) (lf 6494001592850987663380) (lf 2023635) (lf 2023635)) (node (lf 119856096296984) (lf 7969885260326791331908) (lf 119856096296984) (lf 119856096296984))))) (node (node (node (node (lf 1335429) (lf 954857684640038923) (lf 1335429) (lf 1335429)) (node (lf 6862972516324592599178) (lf 8486367059599694495788) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5839151171) (lf 972865488697360416) (lf 5839151171) (lf 5839151171)) (node (lf 7986667575) (lf 972878684514615316) (lf 7986667575) (lf 7986667575))) (node (node (lf 94567463469188) (lf 864793392365174842) (lf 94567463469188) (lf 94567463469188)) (node (lf 12953460909) (lf 1035944469373550644) (lf 12953460909) (lf 12953460909)) (node (lf 50033349713947) (lf 7453178234893030866952) (lf 50033349713947) (lf 50033349713947)) (node (lf 3277079) (lf 6272613645666841002010) (lf 3277079) (lf 3277079))) (node (node (lf 1269787) (lf 126452897726550) (lf 1269787) (lf 1269787)) (node (lf 846779546229620890) (lf 9150449853951027707962) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1099005867797004484) (lf 8191264170624869285896) (lf 1099005867797004484) (lf 1099005867797004484)) (node (lf 3178821) (lf 7969885240535582031904) (lf 3178821) (lf 3178821))) (node (node (lf 12013854883) (lf 1035930175722176536) (lf 12013854883) (lf 12013854883)) (node (lf 8338874188302428700867) (lf 128649974693960) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 129207784521898) (lf 7453340366678639755276) (lf 129207784521898) (lf 129207784521898)) (node (lf 3252619) (lf 8560199068592405823526) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1409392645) (lf 105562176487476) (lf 1409392645) (lf 1409392645)) (node (lf 90673421184014633310388236) (lf 1026915279752052780) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 119311307530437) (lf 5460866824533992112136) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521933528) (lf 6125039690877872898070) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1204243) (lf 1116994971229945914) (lf 1204243) (lf 1204243)) (node (lf 1387172460461588500) (lf 1117019159478976564) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1810651) (lf 7453223270889304653832) (lf 1810651) (lf 1810651)) (node (lf 3522845) (lf 7969741122048971030554) (lf 3522845) (lf 3522845))) (node (node (lf 1812111373) (lf 1035953267949748324) (lf 1812111373) (lf 1812111373)) (node (lf 106115691405471) (lf 1035930175722405946) (lf 106115691405471) (lf 106115691405471)) (node (lf 108203214782563297027211302) (lf 7231790286609372577804) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3375445) (lf 7231889378995314442276) (lf 3375445) (lf 3375445))) (node (node (lf 125355399856260) (lf 128649974579224) (lf 125355399856260) (lf 125355399856260)) (node (lf 56630151012419) (lf 8412697198885266473044) (lf 56630151012419) (lf 56630151012419)) (node (lf 1958119) (lf 6051225691885624573972) (lf 1958119) (lf 1958119)) (node (lf 3539325) (lf 1071957878195994672) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 126450682724363) (lf 1105927) (lf 1105927)) (node (lf 846771849111306380) (lf 100061329932340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 103367511432038939215151126) (lf 5903624711100845686792) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16040845503) (lf 828753600967917590) (lf 16040845503) (lf 16040845503))) (node (node (lf 5704458261) (lf 1035933474257109003) (lf 5704458261) (lf 5704458261)) (node (lf 135802102669463) (lf 9150449851752004452406) (lf 135802102669463) (lf 135802102669463)) (node (lf 193520355442720) (lf 7010528434717234380808) (lf 193520355442720) (lf 193520355442720)) (node (lf 3506477) (lf 8560262112390119358490) (lf 3506477) (lf 3506477))) (node (node (lf 6375858207) (lf 94562832187416) (lf 6375858207) (lf 6375858207)) (node (lf 175926223028256) (lf 1053947873035092032) (lf 175926223028256) (lf 175926223028256)) (node (lf 66527500755045) (lf 7231817308207136849932) (lf 66527500755045) (lf 66527500755045)) (node (lf 3375457) (lf 1071957877390688292) (lf 3375457) (lf 3375457))) (node (node (lf 3288653861) (lf 1117018059967332376) (lf 3288653861) (lf 3288653861)) (node (lf 48933166948361) (lf 1053968763756265558) (lf 48933166948361) (lf 48933166948361)) (node (lf 1007715) (lf 7305631310497920057364) (lf 1007715) (lf 1007715)) (node (lf 105557411430411) (lf 972886383511928902) (lf 105557411430411) (lf 105557411430411)))) (node (node (node (lf 9195012228) (lf 954863185889493046) (lf 9195012228) (lf 9195012228)) (node (lf 16040468655) (lf 105558888153140) (lf 16040468655) (lf 16040468655)) (node (lf 5973385241) (lf 6493929528659879837704) (lf 5973385241) (lf 5973385241)) (node (lf 3227913) (lf 972878684648833046) (lf 3227913) (lf 3227913))) (node (node (lf 86871553228934) (lf 136348770959432) (lf 86871553228934) (lf 86871553228934)) (node (lf 11585104751532957909034) (lf 1035927976699150390) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1876069) (lf 972878683709308936) (lf 1876069) (lf 1876069)) (node (lf 3440955) (lf 7453250305681208459296) (lf 3440955) (lf 3440955))) (node (node (lf 4362346521) (lf 136347495333912) (lf 4362346521) (lf 4362346521)) (node (lf 869299194036617376) (lf 9150566950839874437184) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 61030211084363) (lf 6494001588452941152268) (lf 61030211084363) (lf 61030211084363)) (node (lf 3359083) (lf 855785095410728998) (lf 3359083) (lf 3359083))) (node (node (lf 58826892337187) (lf 819749695013699628) (lf 58826892337187) (lf 58826892337187)) (node (lf 14832722061) (lf 1103492968507588616) (lf 14832722061) (lf 14832722061)) (node (lf 1728691) (lf 7453232284685629177876) (lf 1728691) (lf 1728691)) (node (lf 126452897726488) (lf 8560262136579375169606) (lf 126452897726488) (lf 126452897726488))))) (node (node (node (node (lf 1335431) (lf 1035922481355735084) (lf 1335431) (lf 1335431)) (node (lf 1417261) (lf 94563771940908) (lf 1417261) (lf 1417261)) (node (lf 14295916739) (lf 101166210785318) (lf 14295916739) (lf 14295916739)) (node (lf 2023655) (lf 7969885233938512265236) (lf 2023655) (lf 2023655))) (node (node (lf 1302667) (lf 954865384912748602) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 125351037157428) (lf 3959857203) (lf 3959857203)) (node (lf 12765696388194831515674) (lf 828750301493461000) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3424537) (lf 7305631313796454940698) (lf 3424537) (lf 3424537))) (node (node (lf 85232590957989897410068490) (lf 136348502523990) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559213) (lf 1026922976333332538) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 8560262102494514708488) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8781559994178788212768) (lf 3162439) (lf 3162439))) (node (node (lf 8338730055520019054755) (lf 954868679756480536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1053962166686400584) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693613) (lf 8560262104693537964044) (lf 7315693613) (lf 7315693613)) (node (lf 3449251) (lf 828759099868315690) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630683653) (lf 4832264203) (lf 4630683653) (lf 4630683653)) (node (lf 103915728511147) (lf 8634058105779951190060) (lf 103915728511147) (lf 103915728511147)) (node (lf 121510330671253) (lf 6051162634893771505672) (lf 121510330671253) (lf 121510330671253)) (node (lf 1007723) (lf 7231844335302459260950) (lf 1007723) (lf 1007723))) (node (node (lf 10134659219) (lf 105557948629003) (lf 10134659219) (lf 10134659219)) (node (lf 11437260579116744491030) (lf 7822257256844736544822) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6376087631) (lf 6494001586253917896712) (lf 6376087631) (lf 6376087631)) (node (lf 3309863) (lf 8560081968405024210970) (lf 3309863) (lf 3309863))) (node (node (lf 156132396138508) (lf 1117018059967332363) (lf 156132396138508) (lf 156132396138508)) (node (lf 12953575583) (lf 8634058113476532584506) (lf 12953575583) (lf 12953575583)) (node (lf 131407277777063) (lf 8191020978444014092300) (lf 131407277777063) (lf 131407277777063)) (node (lf 3490133) (lf 7010555471708161441828) (lf 3490133) (lf 3490133))) (node (node (lf 3691307043) (lf 1035944469373550616) (lf 3691307043) (lf 3691307043)) (node (lf 98531217821735768159698950) (lf 8486529211176512684116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911023) (lf 828747003763834900) (lf 16040911023) (lf 16040911023)) (node (lf 94560952975371) (lf 7969885249331675054128) (lf 94560952975371) (lf 94560952975371)))) (node (node (node (lf 581639) (lf 136348502523956) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 1053942375476805684) (lf 3288719399) (lf 3288719399)) (node (lf 5973401685) (lf 828743704423596040) (lf 5973401685) (lf 5973401685)) (node (lf 15973728446) (lf 7969741119849947774998) (lf 15973728446) (lf 15973728446))) (node (node (lf 116558232961156) (lf 1116998268757737483) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076626847213796245654) (lf 1026920777310076982) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7181475939) (lf 828759097586614280) (lf 7181475939) (lf 7181475939)) (node (lf 3375413) (lf 7305649331493499338784) (lf 3375413) (lf 3375413))) (node (node (lf 14966595743) (lf 1026915279751708696) (lf 14966595743) (lf 14966595743)) (node (lf 106115691421873) (lf 8412670166292385923136) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121032807) (lf 6051252709085342334988) (lf 8121032807) (lf 8121032807)) (node (lf 3514795) (lf 8560181053094384680996) (lf 3514795) (lf 3514795))) (node (node (lf 7046832167) (lf 819749693805723692) (lf 7046832167) (lf 7046832167)) (node (lf 1663051) (lf 8634112174264247173210) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 8560009907512451268628) (lf 811059) (lf 811059)) (node (lf 116557292929048) (lf 1044946176573243466) (lf 116557292929048) (lf 116557292929048)))) (node (node (node (lf 221195) (lf 981884783385329718) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 1053947873035026484) (lf 12819226791) (lf 12819226791)) (node (lf 8120901705) (lf 7305586267904576503816) (lf 8120901705) (lf 8120901705)) (node (lf 3195149) (lf 7305793441184017317910) (lf 3195149) (lf 3195149))) (node (node (lf 18143619768341) (lf 1026937272601968724) (lf 18143619768341) (lf 18143619768341)) (node (lf 105016045559987) (lf 8486529194683838267446) (lf 105016045559987) (lf 105016045559987)) (node (lf 59930430971941) (lf 7305766411889671651336) (lf 59930430971941) (lf 59930430971941)) (node (lf 3211583) (lf 7453277327278972731424) (lf 3211583) (lf 3211583))) (node (node (lf 12886220958) (lf 954863182198259736) (lf 12886220958) (lf 12886220958)) (node (lf 5033730115) (lf 8634112159970596012096) (lf 5033730115) (lf 5033730115)) (node (lf 109412288176133265261609034) (lf 7969741114352389636108) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3506539) (lf 972878685722574886) (lf 3506539) (lf 3506539))) (node (node (lf 90067113590792198824411146) (lf 8633895976193365557292) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14832672909) (lf 720657312494387220) (lf 14832672909) (lf 14832672909)) (node (lf 958565) (lf 6494019607249497178132) (lf 958565) (lf 958565)) (node (lf 136348502523928) (lf 8781695132953935151192) (lf 136348502523928) (lf 136348502523928)))))))
set_option maxRecDepth 524288 in
private def p33051 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x449e08f91270409460618e8314a2ff16cc32f5127a24e1aa28bec2bd1cd6077464047058eaa1c128bdcfb122f3077467a51779efa45d615e8e748e6b1c2439a5173817203fc0755171810e0594054516f82b602a287ad0f50409405e0449016a2db125c80c5157810a02a2345c68b013901ce00f801700e5437686e8092a1f343e407a40778086018c03b468980b2027402c86890f2e1a548ab80eaa2d71c7c339516980ca150c1e2516787e609528b2c09d0e5e1a1a1f2c38107c91cbe3d4872ea2bb09c48ae50cb86de05e2391c09d219603b2342c09d0d0a1a243d387970ce61c8c03880030771458e03282730151458601880928d1b0274346915f8eaa1e142d6515d811202a2347c68f0139456e21e8490a2b315ac0db43e58afa0f928abc2b903994556342809ca29b453404e478d8f5e1e342f15153852e0dd28a8c2f50659453e02c803507b201c28a6c68b0e071e0c381514b843e0a6285cc00f013a42e433146cd8eaa1b3285dc08921754526028903e81f3018c07c514780c605a407b513f80c602fc89f471b8f2e1c6a8a2c1b3036e063c12a5143817e42a28a0c063227f056c07b47298e121ca289ed03f05c5437686e809ca277091489cc18f036144de343809ca26b0a5c12a50c7831a431a899c62505d944c6031816701e944be05e80ea83ff0bd40ff512d882a12f424d509f80ca427a895c08103fd44a6145835a8deb1ebc37a51278f061b2a892c635091d0f0603383850781448e02880dca243057c0be424b84960a62859c085049642ca88fc79d0e1d447688d897501ae2a6288dc0d501b6270288cc2730399445e31491158c8e1e6c3d787aca2271b94361c7890d85444605190d2a21f018c886c0bf01f119b6336873ea13f09cc84f510ba096134a3a5c7af0e951bce86686c88ce319c4379479d8f3e1e72884c68d01391ce63d78738a20f180c14f82b2a20b0a7c158510389ba44062ab9012a1ff17f414f82f90de61ee43cc8628a1fb02a487dc01300e943a630190e8a153018c0b390a8a1f3005403950f7808e01ca874c29f21d143d604e90b90d8d01e60308078a1e705ac05450f1831614b40e350ef8f2e1aea876c167059e03ea33bc7970ced03ee03180faa17f057485f50eb80b6027486580f0a1d30ac483e82f8a1cf1ee437950e58c060ac48488628a1c7011403a467f8f5219fa80cc5e30c8e40643c550e18a0e42b62f190ad0ec5437e3d486c6a1bb1a143d3867c812f021402180968cd31ca404e86690d1d436e344809ca1b31e5c39150d78702114c1df50d5808e01d2869c04500e5434604580a8a19f432c04e46dd8dba0272866c7970d29432e34a87970d111b76345854101d5199e33386dca19301340d850a3810a428a348c7a70d21429604e90a50ce5431e13f90c580ca0b340e650c38f061aa2860c04300e942fe1b28178a17b053407546a58f521a9285dc18f04391c7e3d3871ea1731ea434350b7809a42d60428096a167013404b50b1817e03d235ec6970f061af2857c6910f4e19ca856c7b90f1506ee04481ba87db022c1f646bf8cce1afa855c04300e51de63d78778a1530b3c07a50a78d7e0274333868c837709ec10d41b38366005c0dd412d810e04b2852c7a70d09428e0258096a14315542e4509f831a073284ec43d01c5426e00c802d0361012602480748f571eac3234131810e04c2378c5b70cb519be33786f0a0fb41f43795099832e06642fc466d8cda1e8a84bc17309a54256306855d0c4d424e08e813aa1231e6c370c7af0dc119ae3ce866b0e1e0d52847c28706a9423630983b508a9422e30e860505ca18ea834c60520d142260c9802ea10f117c83f508582ee0d5a338c6710e160d5a375c7b90dd5420e39c87af0eb142060ba8356a0ff05d426946e38dc60d5c335870ea0fb1ee436f507b856640ce32390330dc518ae2fe862aa0f312dc327507781d20b0a83ac29d20e70714160478f8f1e178a838c6b10e771e7c39d47498e921ee4356506f8c32196a350c66d0d4141b63a7875f0df541ae3dc8748a0d315bc31b5067893641962f1874d0f3e1e3a831c45520c31cdc3a1c7b90e85417e18983150556086282ed0570bf1416e35890598f3e1b8a14ac2950151415e014802b09e941560ce827d0431414e30b846b01d2115a828c27b042d198613c82188837104c20d839d001e1c5c3d38660a09f189c826c4d120971e743cf875a8a2f181c28b50498c021184208842ea08f063c1218216a08b0ce4189504381860372820c08b071a0fb281fc0bf01b940f606e8029036d40ee18e8316a07305a42665037863e193a2a0c7830d2d14e629c85410bf140d6323876720671e7c3d841938322064c2fc503180ce0f02817c15b02f140b60af84cca05728ec18e8b3aa053056c0bd5027814605f231ec6050c79409630286190c75408e053817ca043057c0bd501f80ce0e141e1407580c201d280ec64706aa1eb43d7870ca0371844241862aa0331ee43d5501784fa086a80ac195042d404e2fe86290a0e1e6c3b2c7af0ec9404611a86470daa1e243d944718bfa183c238862aa01f033c095500d8bfa15a423f862ca01717f4308862a8843107c210802ea013190c151832505ed401e0ca827903a9126632084bd082a1262802c46908fe2d3a801c46908fe2b6a800cb6f08ce2d62313c5fd0c4d) (ReplayFast.packedGroup 6 0x3ef468047b784be0bd40a783308d2b081410082f50446365a170c3b7013a1a5417047b5820a42f2170c2b91f723af40a78fa105ea099c0c582e08d2b43041db918b076e430434a809c8f67081434bd0df0dfd1a568c382b90316097c0ee8c9705ea053c170d18d04090b6616c85f105c10ede04e82b91d6a3e1c7b48f7105ea099c34a8d7d0446080c365870323120d441a983b68d2b3ad47c3814f1ed2099c17a8f71013a0ae48608cc90d2a3bb41a9832d0dfe437c34b46959d6a1a5472e815b029e0bd413381790d2e0d44365870306591a260328688898f055c26347b180fa437220dc61121fd106620c841a83ff02040ff43e581060f923d7c05f21e11ea620290d68f4f014481e479fa00a40023cbc14722e51e5603e91608f1f190c874478980a206c2038c05900e1161e31f85868b0718fc2c145858c7e16122c0c63f0b0115fe31f857e893b190424e45098bfe1422285c5ff0a15024e03e809284030204100411f80fe047a1ddc05f07750f8e04183e28773017c1dc43bf80be0efa1dec05f0779071e02e81c681e3016c07840ed80b603b2077c05b01dd03ae02d80ea87c3020c1f042b58c060ad2159c60305650ade30182b6886b180421a44338c0210ca218c60108610ac630182b0840b020410246298bfa18a217bc64305ed127e320849e8937190424d42fd8c860bf217dc64305f50be632182f88c5b17f4316442f8c0210ba101c081040514362ff850c8a0b17fc28245078bfe141a3c3c06321a51df63cf878e8ee71e7c3b947458f3e1d12377c79f0ddd1a7e3cf869e8ecf1e7c3b3475f8f5e1e52369c7af0da51abe3d786ae801f1e5c007472d8f4e455238ac7a70e591c4e38a87128dfb1c5437e46e98e2a1ba236cc7150db11b1638a86c48d6f1c5435b46a38e2a1a8a3aec75f0eb91d3e3af874e8e8f1d7c3a3473f8ebe1cfa395c75f0e551ad63af86b48eef1e243be47758f121dd23b4c7890ed119963dc86648edf1ee43bb47098f721dba2d0c7090b411e1638487868e3b1c2438e47558eaa1e12331c7a90cc51c663d487188c8f1edc32347ad8f6a191a3cac7ad0c8d1e4e3d986468f231ec432345e38f2a178a3c5c7930bc51e063c885e28ccb1e2c2f145a18f021682007c665001d198e331800ea3130bd40a78267065942f605e805b217944660329118a20b180c882512d8c8244b282ac08920a919860448660a0a30224828504380a2410a823c089208d14663038518839b01940e641d580ca07520e8c06503a1073e03281ce83a701940e9421d8112087210bc089042d086604482188437022410d50158112405231bc6050c6d110e304844281fb018c07e40f780c603da28ec6070a39146e303851a8893182422444458c121112220c6090881111e30484468c73181431c463b8c0a18ea807c087201d04ae043812a8253021c094412f810e04ba1e2c067078941a630d9068a30b0e34818500780ca401a8c1c283015145f6652914d826a3132886cc63026e3132858cd7d026e37da07ac15b00c642c204ec09d01ea3af48148eff0266443c70650f98dca1b563c486d481eb03d404e90f9229a44348a8c1dd192d4436031917d221a45428bec13303ba32928a8c1dd18c545360318eb51dda04cc8868df6a25f0c7c1285127a23629ba87cc09d21ef056c07d40f5813a43dc75e80771b1a43e407a9111826a3bfa07ac06302b603d287cc0bf026e383287bc09d224e018c87c80772222075c87b8eaea22344bc03180f522223762897c0bf1bb3376409a81331a7537666b581371bb143e6031815b21f1449e75a90291dda01dc363c1351af9027604e86c71f0e3ee47dec1d71cd743547ac46c78d8e3af47b88fa11cd601fc0a782f504d6062c15e918e8d8f43043638fbd03ae435479c4fbd8e023ef2864c1351c853ef686a81d71ca11c0638081d70f0701d40238eae8e030af40a9818b0102098417a918e8d8f018475a8d7d026e434c6fb46bb829e017415e912e8d4f0d4c147409d813a46221e1c01d00560f0a343c07f224d027604e86871ee23da475a826105ea053c3538eed06a604cc6fb86bb0d8e1ea437f832e8d77012c0408261040a080c0c18187043e06c479546a784c21a9c34b46a9a05a3e52353c6c70f521bfc35d4697810208141018183030e087c8648f2a8d2b02f40a780b300b20bd404082610d4e047c2638f950d2a04148108eec8d2b053c02c82f50102098489786970d2a1e0c3cb86cb0e02080c1459150898f131c07886990e0a0cc2263c4c7229a0cc2353c05901021a9c35487970f061a54365912f0406040410f90a31bed1a1e8be918304d601fc0a7868705ea062c10286c70f521bfc8a8917b06a20b9a343d18b1f4102768c4809d22fa3dc47b48cc91d6a35f4130808105ea02cc11182030d8e1ea436d81351dda1a1c130828e8d770984197868786a2060204ed185231201fc0a7809d1ee23da46648e5d1afa098417a80590446080c36486c70f2e1ea434a86ff225e45440828351076f0604776409d829e01fc02e826b2322339c7d08e6b1b1a0bd40c580bd015600c410286c90d8e1e5c3d486650d761a1c00781c7013a0dec1db851f1f7a0f1e03383c6a32309ac0a7807f23160bd40c5918f840a463636387a90dfe0cc28c5c1dd19b546267c38fb9230f077468051859d6a460e64b81dd1d79)) (q (ReplayFast.packedGroup 6 0x9d414c821f04021b3434087950b8e366a735c06302ce02a26f3c27503b2379c1b18e19a1663d426f3c1e10d8f092c2e38f6081bf080c06f809d0d8e00226d8c02901b91b1e0f085c71da51a561b4864e81bf080c00481d9013a037c3638f591f96365c735836f026e3864178869505cd1b1e04e80090406076406f826503160bd410286c9219a1aec3638d739bb236c48a48d73026a3b826d8d0c91a951b1e004826503160bd410286c9219a1aec365870321de19dc04e820303b2037c14880f5205e07847458e751a9600c417882e700e218d415c8e87038e0f441eb851f0d8d0a46148878321a530762b882f08f07056c86542919a9604dc6d840df81be09368598f5881bf09940c582f5040a1b2486686bb05221e0c8598ee1183a04cc6f380bf009642d406f824d1f711e0e0ad90b321963d42148d0b31ca1080e004809d04060a4464b87831c62408c7604783a21a018413a82650316020402e87830532087c10090df226e43f48bb8ed102d6438c8b95177881a3b562e28ed4a2e7371475080a9010a45be09c8d5aa1fb018413a815d21f944360a38ea1217e3b023c1c3631d810a463c18cf5052231347e2813519493f161b182e085230d8c1708bf7052209347d047b99f8a44da3c1c7b90f0540f600a80748f7340f43dc50a989ca145a3dcc08d0f7140f685f90e320791e0e3c190a8a1e316cc2ca50a9a1821ee2811c075002a42a23c1c15d04ea42fc3c18d929f8b0a6486f821f04011e0e03091568407002404e82031d8e325c8608d5b0f0643c47504783a182356c3c18e31205e3a061b78ec08f070af40a98fc504ca062c05c80eb0d26437c10082250f05080e004809d04061bfc0468265031604d46ec8ca51e1e0bd410286c9219a1aec3c38e428dff0234132818b026e1bfc680910d05ea081436486cb219a1c0c35d80f5205e320237fc6ff21c6386237fc26503160bd410286c90d96433438186bb0dfe40bc1b780f51c291bfe8718db08407027400482650316020402e82031d0235f437f8d01189a0bd404282050d92437c86691370d7632040318f97815205a468b840d0b8a346a37fc2650316430437f8d969d03080c004826503163a046808c4d05ea021410286c9219a1aec640806322dd3a0600482650316027403090c11b2e0bd410286c9219a1aec6a5815b205e02a43e9836d0629080e04e827704063a046808c4d05ea0a4412691729d031ee414980969afb053c0a28f0e8dff376417a8787040a352c36486a9a19a1aea148c097216a32940258e8084070274811829106de364c04b8cf48013027475a8f971afa002409a91511dd9002675a8f871ed20bd413390b119923e5c6be80ab013a04d409b8eed1bee00243548299043e3e6410146a99d6a35f404e81351dda0dbc7be40099f0e0164053800901ea05e2004cf87029e0bd4133807f0dfe1c0c35290df0d16081435480090926047a7ccc6cd0d021e5207ac35106de462415c80f522ed1aa613b8f99081a1aa28b9c3150b2a26627cbd0b1199202748598f2b03ce3e5a8aac16b069d45461b382e09f2f171c7cb5111849a193a858ceb52182438c85850f384ea43ca75ec16b230536362758596876f0df41dc409d813a0edc7d84ce782ce018c8c14c29805640c260ac4e50b2d0ede04e8ec1076e04d460a43b7813a364c1db809d218245e2168c1670f6d027604e82d118523af46c690bf222130a616883b71852339c8a88d5b21e304e47e2d0e31b89339e0ee8ce69ee30a7c17b4ce783ae339a77fc4b90885339e09a8c4d21aa35ca614c09d182a43c2168c09d218245547b88ebd19ce42fc77f81d903c23f147a2804d18520b448b9517d85621b848bdc70d06a945ce0998e0ca2ab430404e83b703ae07740ef8cb717ee325c68c804d182a0b448aa5161849e193a8aace81192d44f687387aaa1ff181432750f1a17e3a821dbc3b71d6943a622980f0a1bb1bf42f150d782d61332742ce85069d3a060998c62982b0edc04e81d703ba077c74090d7182a32947708f071e3a011c1688dd8a1af077c0ee81d721ae438c5fb8cb722f6346402882d0a1af42fc869cd93207b04dc70a4e8183ba3a0485f90c122f5401600f81b09f7312e43274eaf8cca1b7a742c2830cb13a068608ca48d8f3a0480f8e84876f02741db8eed0d8e3abc66481e91f2e078c7dc50018a2a0eba7dccfb91e551d1e3a3878a9f7b059c07d4fb9809a3df4612813305a237da7d0c3fd0c9d0b463d3904301ba144406285f905a218c41764eafa1821b1a380c6470e260d5a1c4c38b071217e21dbcf7d217e0272170c15d02f10a3e37586de813b02741db82e1051e3af47d08d8d1f72062c09b8e0d04ce0bd415c814f040a1b2c381832d06a2438c8bd8ce703b23d1417886958c3a0144821913c851f0b84380828f0d291b6e3d6875d09a11a566c28ef7026a3aea147c701076e097c170818b0d2a437c36d8eaf1d8e3a846ad8353015a088c1474eaf876e0b840ee87010f7245f2735c1351e1d1ee68718dd88d2b080434a82231ab51c061db870103ae077479c90d519b51ede05f80f68e030edc170809d05721c043db81d703ba3abc86a8c968f6f062c12f86950d961c0c0eb81dd0f6e39ac68047b7a3120d448174701876e0b8404e82b90f6e3b1c718870122a11ede0c5825f0d2a1b2c38181dd0f6e) (ReplayFast.packedGroup 6 0x20419182fb067222ba64bc20f0621173664b88d700fe020c3c186ad0d6e41ac25b89290c82127c2e68646992f1b2c64b88af19b70ce46524c978c861b2c03f8081192e0bec65bc323194b16cc32d4c9780fe020c37d86fd0e9e191c30085cd1206127c25a8928989b0a7c17e4c0f831e08625fbc08301021b1a48cc1a50471222e3ce877a8f73445431547b782de0dd2365c9190c322524234862111161b2c46b900b0f671e6c357878380fe01f43c0c17502791b2e48c8619129211a4310860b0bca01fc36589290dff44b4364874c8d97222c48c86cb115e0c6c32784b512061044315879b0e7210c406d88568d9701fc04082a305fa1bdc364c79d0c551b1e26f85848d77104c24f46a9802a06c2343c4b709651a0629887750f01131e17a8330887701440db42e182be02a216bc4eb0b210b46130835322121c14196403b815e00ec3d842cb806a0f341dd8291a2d601c2125c3cd07a23eea06fc01d02550276254900e80ef054c15e80ea8013027400480771ed21a0466d80df1dee042c0828e031cce07648a48f3881bf1b1c7d24077801201dc03580de84071a1c0c040df80ee037c1018c971d42018405690ab1ab5080e06f8077013a1aa48718ca5015a313402583fd21c62fdc07ad1112169037e07a80df0dfd03d606f8ec101be0a4467a40778406099402e80810012027416b80f500ee303c750810b020a3b046e28e31017e450c8a38ec71da205241658ecd0812442435f8ed304ca1ebc76a407781ea0b5c1018009013a0b8403b82d10496171c3c1424b820a345a0b6c43b091101de04e800904060b5c07a87b900ee0784125407785c2131c0b680bf00ee3b4c35d40779afa062c02e8f0f1e3601dc20685c51e3d131e3db84c68d7709940c582f5040a1b2c38186ba898f35f40c5805d0f6601dc26381050d91131e17a8265031601740408e43098e3c6a3dcc0f51afa0274004820305ae0b8465b81690f661ee408281691a2f171c0f08e8a996f1edc6be826503161ecc17a82050d961c0c3dc8171065d309624984cc8f73062c13282f5040a1b2c3818e43057a0cc23d9cf0f020a39f2170c5c705c2042c3c1c1e11e390b860f08e2281eb080c04e80f51d0205e4053815d02b6057c7638e311da245dc132818b00ba02040a987b881eb0274004820305ae0b8407a81808d933a2420685c51d1903d6132818b06ce0dbc07a8fca8d0f012c07384b90c121bca170c6c705c2056c6cd86c705c2056c7e5868702f10b861708e748d0f062c13282f5040a1b2c381814f06a20cb4814917485c3040470a42d78406002404e82d70d0e325c65282e119ea325c132818b0f06340413a83630b8e346414c82e70b8a087c15c8d1b0402149436490ef038d1e0e13281450316017417a80770f06081464086cb0e06453413280bf0f66018c0428f968f67029c07e82b906611e0e0c5826505ea08143658703057a1aee0b891888d0f438c3438ea11b8a43048b74687a182376216bc20304ca062c04e86bb21c6325c16b817904ca062c02e8081028605740ad815f1a02320468b82f5098f02f415e84c70d0d1aee35d86c719e91aee35d86c71d811aee363829085af0d9c68080f585ea1ecc07a4291a182434a101c009013a309475a90b1199201641018eed0162042c0828f7d1bee397405f9143228e3e1c7ca829108123e34165c0f920620b2c16b839187220e3c2fc42919dda051403b81871e5642cc6b942039efa037e363809c80ef020413382f521e9002604e800901be01dc1018cdb015636140ec90b31e71093686e82f68407438c03b82031d7501de06f809d00ee02c4055824d181e3a846ad83fd0de60602126c0df00ee02ac058809b001202741268d6b05221e0c0c582f5040a1b2486686bb227e352a148c2910f0745446cb429183160bd410286c9219a1aec14846c786de0602126c0df00ee02c4004809d049a07640f086c721663b82363c27506ce1b1a126c0df00ee02c4004809d049a42cc0ec8ee0849b01dc00480df013602740ec8e19049a062c17a82050d92433435d90b30f063942379c36d0c9d092e2e38fea80ef01dc03c8c9680ef037c004809d00ee1bcc12590e3189a02b46528fc519e9092e8608cf504ea0d8c1258cb703b63d82379c6f31bce45446c980ad1e0d379e85f8dd88de743048a882e080ef037c03b86f31bce438c62680ad1949379e03b800901be026c04e90c10316340417a82050d961c0c36490ef1bce02fc76981c723120d447ac8f618b8e34627acc1db0a4a32dc68d827704953b4e15c80f88de701dc04e800901be1bcc37fd0e319e91bce04d90e30f06379a03bc00901be026c04e80770d53376486082e080ef1bfc37986a91b2601dc67a46a983161aa46f346f383161e0c6f390c11b2e1bcc6a54de78316340464086f385ea1aec37982048d53364c04b821f04021b247e586a91ce90b8663181331949037e004809d01be379c7698fa504ea3aec1b181d91e72092c6c28363026a0b8477b4ed381be3e9406f8ebb0012379c04e81d91e7242cc6c28f59026a3b4c77b836f05e2410c173861d05c53d6679c90b31b0a3aec09b8e029da704d43c18ef69d0f012c81f4de781be336c340cebb21c6080e70190c1026e361206fc009013a080c34080de9b370d9c0be468184ca062c6f381e10d02171c7ef468186c6))) (q (q (ReplayFast.packedGroup 6 0x4cc6b0484b88ee1f2e209843088cb028401281cd232e11946d0884b0f960354417484b9b5a008c00980dd00ea027c42587c50fa61fbc08e8e29109e374c0bd8d509c53004c03a8025010e38ac63681c503b207843fd8e291c6615b40db4dd3857a07643c7484f810a021c6478c3b057a04e464983651915212e6d680d5106a213c08e8dd301d2212a6e9c08718da01bc4204da78546468a6d0c4651b5a008c00980dd014200940e691971b42369c8d287d29b5b022c04384b52339369e6d08023002603740508025039a01d48cb809f02f605cc6e94da188ca008c00980dd232e0214044808710d21f2c4178da1053e0acc37386a10d6a369c0b9811500de21c26d3c45d020e399c09d811d110511963f1907710d21f2c4178877053e0acc373873f08ca21f26d0cda71b420d946d647e3a34e1f1406d87e2a34f035c06a8844a0ef41dc011801301ba465c04480870fc6227c42282a305661b7c37588f92347185c0748da70585374e6e58c571b460af40ee8dd306c6373a83bd077106a0a7415986e70e7e039c45250778046004c06e80a1004a07348cb91a320ed36866d08d25026a368a83bd1a50546022404391a705661b7c83b8da701d20af4488811d1b71369e6d382f51b41469e043884f109604740748da0a0ef0a8c37590e705f20474488861720ed469615180870f8a1fbc159811d0dbe36846dc90e7057a0be28d1c0a1004a07340458087096e12cc20782a30046004c06e809f02f6468c15986e70e7e039c21884770fd1119620884650861468e00980750f8a11dc0b98ddb1b96315c31a81e11bbd418630b80e908ca035c22b906108614686218919f85663a9e37487409a9f021404480871a9e3a9c1118ea8a33b1074259519b802600940d85199810a022412b5197813e008c07e513d8c06218a6a8c085010e3a546dc81391aa130363218089010e0bf4606913ca32b16740fc82fd0b023a5e3bb86f89b77021404480871aa63a5c09c8dbaa327004c01281b68b9b17342c05191a2ea18a289ac085011244d28c7c11d12594636321875ea31720242ce885ca30f022c04490f0a21b190c88651778c2245da8bcc6f50dd94536374914ca2ef0b0c31591758cde1e928b9c08b011216742cf888f182a221a336c66d0861250e4a18790a2df39f4217515183621472755cd71026a3aaa8a6c7a50c5135b609b8d6ca15f09e40ca81ce81d7453c85780eaa29309cc86551438ba2177422a42318c061b843af8231056d44362ce81f90f5643f687382f6a1eb066c0ce85f8a1df12f4869c74b0eb2134a867c08104ba4422865c18d039d43261b78298a17f101c1c0852d077d42ce05e8722a163058c1868128a1570574054504384e208f4817c18f042d408e7c680a9010e0c5a148c291077118ee69e81091a490b1e173863a857f0afc2ea82c69fd7097c1318dfc9f9712541f04fc580a2038a7ddc57d07c53e5e13a82989f2b1d743d64f8d81123e1e13d80a89ed30fbc69d4f61817202f4693472380b61c8a7acc0550a2a06da79cc055005d3cae12e81870442080278fc40b0a460eea78dc161018e03f2787c147219e03ba783c163061a09ec1a74ef789a21d643ad87390f3a10d421883cb0ba6189a776d0590e1d3b8619982a506213b5626e850681cf104422f843081c3039c00a80e09da71abc3ac4ed18be6145a766c41d08813b1e13e90469d83136c2c8438d871a0f1a75ac5710c6d3a3635a87829d1718dc2f685189d1315c46b94e81853a1ba41584e7d8e7e1eb273ac5710a2d399e25a841d08852fde2cd8bf69cbb10742234e5189ca0fac28b85c10b2138c620e83a7088d38663c987770b091b463b786d09c2b0e9c28d4e038dee41648834de7841e40ea6cbc4bb095d34662318d190861364e27285909b0b12dc1f584ac9ad71d642684d4b89d200ba68cc73f0f4618aa68bc07f01061aec209874d12871cec21849358f3618aa494c4e909ce00ba481c2930151235e18e864e915f16e40544857a23e0d5a410c0db027d1fe6181864e8d97118c3dc45cd8eee1e4a2c1c5830df601f435a807f027a05cc3fc45838b9a235c3c186b50e221ab483581750b061ace19183568b07160c365807f0106197425d86b28b9b160c365807f0106345c32e84bb0b9a1ab483586b3893a12dc49445cd80fe01f409f885701b612e448145838b061b2c03f808301021acc45785cd126a166c2cf8943104216cc32c865b09760c8c17d86fb0d6a1d3c3c1849d11ae24a481b83eb0bce16422e6c6b3115e01fc04086070b9a208481b885711ae0a7c3c182fd1293439c35645cd8b061b2c03f8083010216744a184e50b66164432c85cd0cb51ace2c186cb0d6624d4303864f063a20842ce894309ca16cc2c983010cb51ace2c1859b0b3e250c41085b3063a083c32785e70b2517ee10785928b9b12ec19183eb05f624a437d874f0939160e68c85cd128618fc36580830102191c3d586b70dfa1dbc2c185a30cb6345c3c188d68b9b17346a588d71ad622bc359864f0bf618243028903129211d43c186b10d6e1e746bec6470b9e18aa359c07d01021e0c18e86b31042215c36a81a3047135ce27285189ad73464321807f010235aa6a5c07f0102352c457864310ae180c6ad4d6b90ae356e3d5829f21ce0bf26a5c6cb19b5346e88a86269a33180c42b4d1780fe) (ReplayFast.packedGroup 6 0x470e0ee81d91e79470603380650ac20ed47c951bf80ce01942db8550a37b019c03291bb89c6153a8dcc06700c233cc0ec8f4ea36b019c0308cf303ba3eba8d9c011003e06da3a3c6130e8e42328d8c571036d463e2e285c7231d468606c80e6a31f41bc30c83630c71163e03a8017039916362c6858f0a91462e2f985f7033d45ce1529151863a0c4a833c16101ed111600c8021004e00b421084448b3313ac2cc501b8a86432a7eacf0103ba3bca7d2c6210cb53d3613180af21b53cde25481309dc342640e645a987c616a43aa87329d8f125408f40f1829a02f40784ec5872a17e275cc01701b938a613281c68403017c29680830afa062c71482010d9e1e142d44e29851a38a42d44e79875a014428d4e6590ae18b2721c73b0e1d38e63c98e2d8eee15fa715c76f0dbd373618d8ee0937b373406a80db137937364b880d71529363603281cf004a02a26c1c641054604748334d4f893635163a4813c98230c6c3274c0d8b6e247630f8658922b1834313491189be1412486c5d30baa468247cc62106761972456c15d1f1910ae2ee842b0a1522962728c151d8e164243ec3eb080121a6272820b0b2508ee2cf81a5051608ea417c08b0112363240ecfd519fa0f347ee481b8c063732404ccc11ef20f347bd47e99ece3df42be8f848f7b07147c1478b8dc20ad226ad135001107d63c890590561002600481f5117617f4434880f1c5622943cd875f0c7e461c45a4329897613520fac009101e21a42328013004a23e430c86390ade22c42b888ad036a06940e28f2681231d0c22b40098f160a8c1948009012236b449888290116004c044802503ea253460a85951282171443181b9023a06a46a741f5905216740fc8dad12620474606411b8c2a138480c4091865200243c58465121a1ef441482a30116022447b847303ea024460a894d03f21fa439b811b21ce138417b894b0fdf0c8c378c61f0de11fa60098025085e0e648a8411b83f2180415186430e7a1cdc3bb90e70cca046c17b860b2369024647b890d1052009c009802512820ebc0da839b0121046e2d181f90b3a046c2c047bd8116021c20784130d0e24c20fac8290142022c04480250b8216544a681f9039a02240fa856b129607147b341f591ee24344148027002602240128941075e20220f9c22b1b05046e27085b7129502460d28f4c811f069428640098012023c23280911b5a046a048c009011e1194048811b813e021c48884cd12290246232882e8013022c04384bb001212dc2584009811e1194048891111f2022c04380890012125404f808723621fa2048c9111036022404381f9023a3ae2047c09f10fa13343c58465232e009c043903102f624743f780e91c5a0544045808500f6022408e811b103a1ef426181731c7235147218e4103e607d4047809112770e0485c47ef897a1fba48ec0871d8a247408e87ee923b03a473c4915823a3b1247dc5c10cb123e60508883804a073243ec4651b5a20be30c8639096e022c0428027002615c41d7840090170abc2fc478b8c86202c8b9878b110636b443b86010f5a1cfc43e80e701b620ba404c1b50736069479b47c19f2a134a3c5c11d0926202c8b98643013e021c266887d225a12f43a78c110f590cae39f878a86531f042fe864310120ca48b988770f5636b48358883023a44b443e432990121f042fe864308ca465c194859f0ebe1e6c195900b08d223e2195d19708ca1f0440485fd0c860ca42cf875f0f36191c37e82a31b5a0cac17c811d201611a4488432b864636b48cb84650f822024195809f01160224266865d0bda165a195c5fd0c860ca42cf87ab20d60a8c308832b1b5a23ec496918f225a247247dc6430b3e1eac3b782a3013e07e426f910d0b020c8c2d1888f899a197a195c6430b3e1eac0458087121207e426f8c0d0cca0474207868711f50ca630885fd0c86022c042807b0112021c44787ad0ebe1d743cd901b0c5611a4194891d182a2452194c2a303f2443475c8e651b063e941958329011e04d4859840509a9223e04580850112167449d8c15121212e41d3840090131f042fe864308ca11d4404888f0c2218ac3cd875f0b3a167c49dd1871275223e23a85fd22e61d7c3cd862b0c1e21f2438c5b10b91202623a88090e7e10a432180850046004c43880db01ca10c42e9862b1a6608c43cd48718116022460a84750bfa190c8d9918b0116022460a888f03f23e9c2b48870a367022c0448c150bfa190c2aa91b322e6223c3d5875f03f21dbc3cd86270ba2182c2ea8581221a46de2d191b58646196a8d9c08b011230542fe86432317402c3cd918b0ebd20262fe86430f461eb480591728f83465c40587c1101136fe6e88dbf026a34ca3e0c80b08ca465c6d6881d010e1f0408e8e2d01d2206a8d8c17b02e63a6a6d3c79b0dc2441a404c8090f820a8c01180130112021c40c80e301b20acc36f86eb1b4e206a8d7c2b3235b1ba43d2862aa357168c32d51a9810a004c0448025234f06dc12b51a5810a022412a51a38a0e46763b486e4a26b0c7c89a5077853a03541594e33853a0aca452d00b08d22292715c08b011216742cf88b5182a22b2714c7552211374e6e481351a55373681991049b77181c327446588ca0bb26d0c79b0dc244126b0c4df0a0d213e0448dbb109e04d409b8dcc909f36ec04280891a5e)) (q (ReplayFast.packedGroup 6 0xf4c2a8835922b615ec46a8f228af70f441ac855122b60f4c1fd8d9f01560fbc7fd8403010601947ce8ffd00c60f342bd8057020a1fdc1da852d23ca3ffc32b8fec8af73a3c8ad8e828aa30d6403288230aa20f341e983d11bf638741f78e2308060e048df8df31c4e09b429685a9128e15dc2bd8ef70c5a24043cd83a70eca14144994df380ca37ec6f6c5c503ba38426dec6e1056d1546411806700ca37d40f08e208a9b15442f6854c9047208c03280671bea36962e381dd1c15208e1e688230f613006826862c9047008400886090c0e0ebc60047b18b8e170403287b11be6077470447b18b8e0fbc1fd83f90c9e38343d88dff0146007418f812902fa07746e78d31026a36f23d8c0a300ca018c02b801d1bde36946fb8d2d01663fac20180311046087c18f87b1025205f40a681471d29208e0328dfd1bee029400f82170b2a37b4111857d10453836051806500c6015c18e831b02fa37fc6e58def1b4a37dc69680b1028e3fac20180310f6204d41118db9060e37b26ffcdff03ba384a6ffcdff03ba38326ffc52d04da102c052801f070216a42ba857d043207746ff51ef86b2478a8f6c3d11fb547160828f029fa33f441ec83cd1fb53f467e883d31fa540060108011200146d68e191c4a367019c0328f7b03c246d42e38fda9d3f14548d94d599ab23a7c09b8d689ab304e40998d58a3d7019c0318e410202375a8f4c4b701bd479e1f58590a3cb0af41358f0ea3c711fc233891ea37f187c8df51e1886e121a859c38107c134860a690b281bf028c06f48c780ca018466580571a42231c136868ca3bf007400880dca3bb1e6c8edc6e10561369e0d391049917369c3164c3d9876315c61b813518a930ee61d8c3d026e322a61dc139026630ea8eac1a90b3e14328e0c359091d46c6051817f19d9463e136825f19fa170c66f517d8dc6441a7fcc29d0b3a046a7e3c6190c71023e2cf808e86f30c7c14b837899db018c0308cec9f831d7484b4f9b8c3a0b9431c4f918b8641ba790c411085d3ad614e917c9c97113472542cb86fa0b2a737cf2903c63dba730c1d703b233a2478d19d0561231e03380611a4214b4687435986b2231c68886191cc218dc03280611996004400f85c711e1398673081d903ba18dc008801f0b8e15c40db8f469cc33ad473748c78c320d6475a88c7014605fc1ac80610022007c0db8e611a223c840ec81db03ae347c2e38ce89e43018c0308e53197204147714e619d2211ac7304e9180ca018c0308ccb1cbe041477748c78c3247041ac806500c60184008801f0c6e231c6888ccb1cbe15c40db8e6f1e5a0414777836f03c63dca737c7c300ca004400f81b70fe2069c7964e618022007c0db806500c601843f288471226069c65681091c95231e4638d119a2211ac24088e69a231f6c23387e4990b24040e28872918f0d640308011003e231c30c918f0c6e23c667481d7236232e2463c8c706b218140518011003e13344789079063e06c2478d18f03ba07647a348c786b2321446388f100ca3e6c0f081dd1ffa171c7e34c8586b2231c6428d109a3b1c641ce4d1191e2018c0328e6103c2077474885c71cdd3216463844d06b223c403280671f2207840ee8ff90b8e3f02478c06700c6018468e8c85089a3442463c359238201848ea8f211a3a23c446387e5014601840bb817f195123c60318061190a0b943f28879020e23c41b28ca89e430d648e091d51e420b9443c81c520d2245a790c8c71e421f94051806302ee05fc7234f2186b2231c051817f0fca05dc0848f20a3ab018c03280611f36333473081090fc947061ac90249ce7245c0e288789a4733dc0838c7899db33ac6768c5f00c60184681c0ff18f133b60318ceb00c2327a675cceb020a042c6d54ceb9ba2040471e4c67803a004407148f380c601846428ca901fe319a478c06300c2321415e8d0291ab028c0bd48cf83ae33b23c5c52718b50d66739845d0c6a0d64172806500c6233c8c785c90b4616cc2db88d500de21bc41e88f111e60a740e2861509c233ac7318f750a6204040f1878b0ee133ae051806500c607a472a810502f6474a46ad18f0b9216dc302806500c601846918ceb10de235463980e911cd348e051806500c2004400f8ced1a46333c32b81d7197606c418f817b06e933ae033806500c2004400f85611112235465f8cc703ca0f2c6568cc503620fe481b48d580c601840ef8ceb18ee195c15e8ce0919f1f1c3ed918f0b9216dc3fb81c523821f921acc35902ea05cc3ea4359814605fc30c806700ca01841ac88bd0faa01bc6518c9b1956149c2b388d5237a233a1acc4d70ec21c4c032806123b632ac77991d503ba0d628edc06500c2476c64d81df06b232728edc1e923a60d661ac85c523b30c8c83751d79936077c64e51d580ca01847ea8caaa3a707840f48ee6a3a30ce48e7c31b06e947367088c5d03c237ba8e5cea7220d46e60328063068a0a941714e738912186431c860501460074008856f0ae217042e384b90cb213348d9841d1ce6304406e8129088e0fbc2594e73a372028c030817f1ce6473c8e691cb118d473e03088f1238a14b48e18cfca39b39cc03083b511aa472e0bb91c980de327a739c06700c601847398cf3020a3c128dcc7f70fb61f948e283b52371471e3fb87db076a1f928e2c06500c233047b681e31e4d) (q (ReplayFast.packedGroup 6 0x15c00f872f0cfe198c63e83e3030a33542ba8cb30432087c11e8093015e337a0dfc1bd00c208040328cc100c631e45f983fb188e097c1f78139193e02e403b80ed19de11342298cf719f20d648168487083a1a1c3d89078837b097c03383d3037a02ac0df8fd107f636520dfc1bd016602ac12f83cd0b8e3eb41fd8d88837b097c1e6806700ca06f45fe8fd0837b06f42e38e9f236906f612f83d3037a0fbc7ef41bd84be0f4c10080651f0607747da81d91eaa018c73d80b90066015c0418403070206f434980771f9e06fc7858797028e338c0e090da837f028c6cd41bd80c639ec0328f83014a015c3318c7d037e06f47d386dd047a051c0a982991e160d9c7e74c6389764702609c15508a603b25fecf790b8e07747d6432d982204a212fc8d504be08040338bfd1e0a35ec77e832d00ce304c1fe8c62865b019c6b480631c8202e40328eeb01a647ac05280a3003a356409482f31bda3c340a9826b057a01dc34c81d90e0a3b7c19683510532087c11e8d8b1de937b600e80a302520bcc052806706c642c477a914b1b1701940338eeb031609940558f99225535ee12f8bfd00ce01940ee8eea9a2304e41004c7f814600740088feb216930b68f4864e97fb097c10080a300ce007463f8c2d17fa193c25b812b1ab1338e86680b90f2e06fc0074bfd80ce04e45fe4c2d80ce0fec1fe864f0c12181461683d71863121c6184c7f84be0804033806518fe338c68885c700ce077409c8d8a99c731fc100806700ca338c688c1391af5338e12f8067236607740ec81e119c63f0c1248f5e99c7193432580671a22338c7a14c7f84be31fc1004da583b23d0a688c0112009338e0528695053131fe00890b50266028c0338065003a093c18e81291d5a0764759425f80c2019c100825f11aa328c09c8c4b00c2019c00890b5043e31fc6718cd898ff0184033806318fe051c05c80ff01da1a4c86f8065198e028c00e8265031644ac179812902663252671c011216a01940338061198e338c1208cb51a17075c6724ce3802244ea63ec0810316198a3d8c0a3003a0c0c094425f84be08023d4c5170b5317cc223443b874e31aa1eec6270b520f7212fc06700c23444687848f06b212ec244806318fe034c25c88d5194603fc25e87eb083a12b41f784468403019c030843b1c161ea43d882011b4a019c032806300c2449412f8cc518fa342c229852703be338c2e2854d122d097e8928061003a00441e580dd18d108063d887a90876019c032806300c2015c5f98cf3198231e467884091c220554229837d0b82171c8c7881d19be14b41df872904be311c1fe83f30c9e33d477b8201048e335212fc07d04be02bc3474da5a3be31823d8c06700ca1ec46d28ff49b5f03746eb4da59b5e0f643d8806723be36947104db58456024a6d7c7b10f52019c8ef8e1a98d7138c28b4c678f4218b23d8c7b107a60f343d48e0b00c6319c6358105224a3a0a635d12511aa3c52633c0631ce223548e247b188761ea41e687b118ab114c3f247b180c6477c6d747a99c160074008909d00c2319c74883990876018c3d4845318a60f4c3d88db48f5310ec6338e9107321ea41e987b118a9318e052869522220a6262ac7a9081201940318dfb1b6a0fbc1fd81551c4635041c08c55217e37b262ac0ab010601946fd80a500ae007c39090d90e5e19fc86d83e30f2a09942ba821f043238123d4c0610812028c032806300ae00746298c5b1bfa0fbc1fd815518c630dc1c08c6b18d2149c3d487210e5e0f84249849502563152635c06100ca316c02b85c10b8e31ac62e90bf21b23d326ffc7a50c59319e705843b0976319c1f7848907f210dc25683fb01be23546ff4fff8dd20ada7f8c3d1079233c270fc60f0c55382e7058e1f1fe20f447ff91df03ba383a7ffc06523be37e2705c06700ca382c7fad1df1be9382e70f80671fea477c7054ff583ba3fc27f9c62921220aca7f8d1df1fe1341e1e783d51a0d3fc60308d1118c9387e033806123be387c6308c65079e171c6344e1fa3be387c1e983d10b8e389270fc0671c3e0f6c2e38e209fdf3fcc7f783db1fe13fce1eb83d91fed3fb61e683d307a23fca286c59f03520adc8ce850c9fd70c740944fbf9a260f246854ef7802242d274ac6190c6d3a4601080110c12181c1d74e7f8c4246e2713d1430a5d384e8d6910698cf10f46334e1199f60f2c6784e0d8baa0aca704c79b0dc238ca6ffc0671b87370c6eb81351a7137b66f68e269bfb01f40418c3707ea318a6fbc6270cca1e626f9c44d0fc910ee030843b06b247bc8ef848f18c9300639290d90a82436c00280ec9267137c2cd8506919f138c28c472b919e333a2d4c72b0f4515ee0ba88dc887747042bd85550b520f44600843a8fef1cbc35c455189ba141221dc5a907a20f342bd855106b2019400f8933128e1fdc6f988230a2a10ea6f9c5c11fe924ce032801f0ad610ec411c82303b2078c2e38f7290473cb40ee85c71e8d1fde1ac83d10a5a1ffc46a8e908b530d648f1857b00ce01947c785c703ba3efa2bdd1bf0aa2019c2bd85a907b60f643fb882311aa3c5a411c35900ce456c46a8f108fef0f641ac806700c6208c8ad8e7f020a1fda411c3db00ce01940f08f8e8fef1ffc2ae87f68b530d648f1806706b2123c7fb457b86b20f341e983d10af6123c7f9457b87a2) (ReplayFast.packedGroup 6 0x183c23486c90e1d390e0ba80db06ae390c0734e099c12402a7d3c7410dd238ca7ccc85720153e561d58f4d835e146a79bd05905653c3e2fe860115353c360ac80a89dfb41647194ef783420ada77ac05b1e1d3b1e37e82fc9c3318fc70c483d80ae20f2759c17313493a5e06d8e69886a3a9c15b4e3f80ae238a71dc5ff1c51382e3018e289bdb05d409d441b822e12dc0f8808b07be39a471d83ef1bda3acc2f285ed0c9e0c7c121851b1d22382c71f86030de2188474b8e29177e2cac5758bc31712157420d4e97965e2f045e48b8d15de158c20d4e83975e119c5c44e3f8c062d7c5b18e3f1615382e6f98a9515322a0c53a8a9b0bfe05d42cd847f0f2d37b67348ea31d2e0fbc741808b1c76045c25b81f11d8e17942f6864f063e08fc1218e6f0a3637b42448e0b1d3e1804239845f17262e5c71f8b1a9c17382c06d8df91c1e075c6f44e0b88e6117c5a74ded9dea39ec30086f10c42382c6f64ef58c02187430d8ded1dbe382e0ba8df309b21e5c3ac86f51c153b7e239845f150937b66fe8dec9d8f022c759ce3b0cb93ab613e85c89d47065413c821c9d3f036c0ba8dda9d2f005c00a821d014e04a2748c6190cb93a0e06080e49cf711cc23a845f173139c6239845f135d106e192841a9cdf05640be4e69896e0c741868e598c9e179432e4e419d2e161a71fc59b1ab538ee13d90b102c638be00e80a89c372a5454c8df30bfe386a714c63f1c37166c70d4e23886238862f082b29ab7190c6ad4e1b89be3862708d1150c59382e702859b14d6402452d4e0594de402452f4dfd94fe166c53d4df38c8618fc5374c2b85d230aa6f6c60114fe298c53b8a7d14a218fc1518411023536d623487b89b4b11d423b89769b3b05d43cb441b8c86106a6cdd1d31fa91ef62af87bc898f099c2634c558bea31525f6c08517d900e601c8db49b173fb47f74d7b82a23b1a43ec4b710f935b613a90aa989f104483041ff84ce07fa1f2c40307c91ebe13487ae832f065c627467f82ca19fa6b4c0c720cd1e5605587949abb0c6c8224bf382ca2fca04ec1650139162e2c590549a9b09e480a4d49870e111a6a3c4af0bee0c5a688c07f0102313267cc27d015133c682d82b299df17c41884ced835208e2671c18d039931fe15282da98fb0cec7d24c6d8ab606942cf8ed48d0b09cc0e94291805200540db40018d0a0004003829098ab0c4c18c831d20a9313e16481d0987306340e84c2d831638a20dfc1bf1ada3a8a603c62309c615225feca8901b62e225f9c0cf1e6d2fb603091829227107425748d58a7a0f1a330c1950cc1208e73781dd1b49207627883e90b2112360c681d484bf083c128420184e6073a027c04f2169037e14e901880af018c030805704be123406f820111aa31ba100c3cd1046018c46a83f91c7d037e246805704be08041e6881d1226193c03184b701be0fe46a481351c5d244e1fe8823879a207432742018402015c031806117e6015c246806100c62fb47d0448d80ae097c100806300c2235441183cd18de1234030806317e631ba411c8d500c6018402b825f0402208c4898c6e97e704e461c491380c2015c03182011a22123461c482387a6018c46a8823122639242e38e9f1c76078c71a491380c60fec1e9891302723532489c06307f601942e38e9f122607640f18e549227018c09c8d469047018c0328e591d06171c0ee8e68903b018c7488c06891b31fc0998c6c80af080402b8101103901de25c844680af123403b820100ae097c40e80ff091e018431a88d517e60f2c650481d80ee097c40e848e891b01dc02b912509191eee209842e891b01dc02b825f0402208c3dd8101091a244c247448d804200441d78bfd237a18cc2464bfd80ca01845f98bfd0a4e235464d4bfd9202036442a491386b2114c1d389130ace2fce03088d51955231e39c875909b1208e03b848f040203fc12f881d98aa0d623ddc25f237e471a3d8c66b0c591e5e7ca84d88cff12ac09543b38362146a1b3c6090497181424341c187e2193a0dfc1390266357203bc20100ee040412f8c55037e01dc100810106b21ffa0dfc25f00ee0f4410083d30c5a1e8c3ae81bf1fda0fec6cf813909b106fe03b825f079a0f4403285c7037e092c0ee8f8a837f097c03b83d107a618b43d1875d0402034c05183fb0382399c26681bf08a6367409c84d6838301948008822837f080403b81010fc901de100807704be040c6f9407784be01dc0df83b30fc906fe03b8061040223543dd8ca704be06fc68f83cb1a120fec09c8c4e837f051c03085c719d202d42e088c6837b1364049c75d0e2101de030820101fe235465340578402034c02b88d519d9015e0de81bf00ae1a643aa825f00c238440328cc100ce17048c7881d081614b42d6405780c206f40e080651982018c63c8201017201dc6778bf30146024c623805707e2193c1b0817c81270ff404941c180c206f412f81bf1fe233dc100806318f202e464f814701da114c8e040938c9e0d84813405784be01840de8cf50806020c10081bf19e200fc1be8e1100c631e405c806519822fcc02b808d01261004326918f0b8e30b466f8c91015e053489b41bf8402018403181bd18f202e40328cc117e6097c1fd8c47006e0fbc1fc8cf508060e04049869300ee06fc677814d19221ec4327409380fa01940308cc1014a))))) (q (q (q (ReplayFast.packedGroup 6 0x2acc2ac8ab6a44f18043af879b08ea1ee480592258c1a297271dd22515662adc71d81751daa08841ad522588ea18b2911c63f13e627b44f789df0b3647ea910c48920d1352e28e85190756352a847c323211d487e2cf87930ed231b290ec59b1b39486e2348a289f4f3e9c0734fed88223fb471952198ae2187490bc4890c6d45be300916ea23f447c8055215949a47c450c521381b63fbc23c8ba4a423467c8d0520f834e0ada906c79120b248323dbc2950f6d48360d182b6a41718fc300859d0c8e1adc3c8905901b60adc15985df1c3207c411282211042407408b83230631140615b82b30bc2175421985010c5140ce719859d206548260b88974a40f17dc18c520588f2402a901c2871c1548060b89128a3ff186432c51fd8c7e180c71c87910b46416432c861915e247d451951fb8c2a17fc2ab91169c5b38b437251f99c6627f2252c31b094947de31f8aaf156613843c986190eee19642d1857ea37318348dc51f5835247ce14e82b09d8b0e4c7624fff9ffe191a8f8c31b21fd0ece0168019076547be2f4864e9d033a0432351eb8dd20ad28f4c31b054a0ccc18943b3872a0e1c1d951e588ea474e06d8feea31f0a748e94bb3a31e2eca8f1c4751fdd477e2ab89149fdf24347f751dd8646197a8e9c1a10561471e271856b0a3147162128127095d39660d38ed4894b0ce472c865d094a47062f88d5ca37b023412c51b98aae18a28dac6e70dd21cfc32385d9086546ce1a291ad8c4219728d3ce210865463e2368b8c9f9f15bc7e751838c061ee273ece7d086938ee5598e3b157108361f8820c99df33bc32e51678b361d7a6a3c5a31c7108366a3831d041a459c0b19182a2cf0c748b383109a8f0c741068d4723070c5c8b3c5eb11ad351e6a3812b00560fb25dfcbbf0c8d456e18881630255351e25b8d470c0e235a6a3c20d063a351c1f98011003e469a8a5c63f09be166c89dd0350a0d447e14e91dc9a8f083418e808b096e351c092890322cd38e631f84df0b3638e24a4c9491a21445683880e6a22312e41f78441083e10741f650fda20e0acc14e8ac2a1bb42443164d49811600bc06e8d48a17f11fc858c4831365412e269904b0c4d427618f90fea0fb17f42ff8ab2a0cf18ac830cfd10f453e661928f98a0ab12e430488d691eb015c47a504580ae22f26dac60f1b69024e049835a9ad71d2c6b5500581a60aca010c02107d91b1e2cd86c6847f00ac00c80e2841b08fc10690049fd718fc270860d0f1a3faa80ac3ed072a0e1c28b5005a00a087413d827d0cbd403632e862114bd40260ce818f0a31401601683eca003036c7f74ff5853a3abc7194ff182c2031c0954fef8c56388e3cd86e10e72388a7f6cea708613fae3cd86289c1b1d7c3c8879b20b238343144fdf8ada138c7e74fd582ea0502635c56d18d53f3e30d85489f5b1b7c1584e71838a0b12720c4771ce1386e6de879a9c1705d41ad4e0581b638125dfc7132101083611f820d07e22efa702c1751c663136776835a977f0fb4010808b12060c741a48e5896630d6c88f86288d930fc487f420d847e083418e83f304b21b24596c60703812c9e2088fce8d930f741f6441ba0d61d5a1eec019036d09362f2864e8487313483e9104847f12dc20d84af081e17a42f785f31f5a093425b83e707be40dc75181f1181a193c32e8659078e08fc12183230b461b2470d8e0b177e146c28c83990aaa15c45938e4107ba38147b843dd965a2c64598861308fe0ed441183dc9c83180c31f8b0b16ca2d8414f8f710c1e3902593c6030c7e2c9c5da8bb1053e3dc43068e4189c243725dfc6030c7e2cac7208fd5177d386e5488a9709c2184c70d85870a321dec2aa877315060ed429746c995322cbc5d98bc50c06190c14f8f710c261bdc364877d09ba2f04217c5710a31093620d842f0499390e14f832a8eff063c28d442f9f5a12dc25785f30bde17a420783df0efe40dc0f88c0d0c9e197432c82430646168c2174e2981b6039a217ce290a3614641cc85550ae2390c22f842f0e7a1cdc39f877721ce1e8c2c38f710ba213843138b489c87390c06d84329c871cf439b877721ce161c7b884e1166d38a63008e291fbe390c720cb3517a23dc42708e409fbf18fc5b48b1116f23f5614f8f7109c2184c86e477f87be12dc257840f0bd217bc2f98fad0efd36961cd90488eff40dc0f88c0d0c9e197432c82430646168c3bf851b0a320e642b88fd51b4a10ba7eac73d0e6e1ddc87385870bbe138417b8a6c8eff07c43008e2914f62a7c557817508be13842c3877f1fa31d7426c424d88363eb425b824d095d381637a870d2101231e22f80db02ea231c07340a5814a00ba126ce050be617bc2f4840f04993f3e06d8d18849b12dc81b81f10c9e197432c8243064616dc126851b0a3215c41cc8fcf01b634642198b4b0e6e0a7c87e4fcf96da2e5c5ed900d223e4202126c601049a390c3008bd31672036c321829f05ee1bdc37e90590e76191c15a85030865093658a8b6d16f62dfc321829f0c2613741264e058be617bc2f4840f154612dc81b8a7f0c9e197432c824308be16dc55a86131c0a146c28c83990ae210bc5468ab90e7e1e8c84a4e0590b618040f88ab109ba38141a68f8c9c0b29bc6f98e0514be1bdc151877c9f5b12dc25785e911ad34663078d188d932d8c5e48bb32102) (ReplayFast.packedGroup 6 0x103c2f09004a307183c2369182a49717bc21b8636a493068c158454fa062153a923c0d3235d40168028446a48b064c0d85243854a0d141895241854a0d14188523f834647ca91ec6112305440e3209102a4771d7c91cc70d06b548de0ba922b028148d611582b6a4671154918c7450e993cde79b85cf0bb646ba916d0130f36177c8ed4e1b8baa23c23fcce1b0c59037e06f87f9004144460b9813a8ff31fe4888522b8c061ac435b90590c8e176c1595229a33a3b52913c46908fe2e5a90ac59f2429444606f8d49891e4442010c02109720fb4016802b00320e4c6a447f981be182420e84b5095e18643fc522384e6172290ac1a91a8d13be31184ef0bf1484e0378114a4170c5c189827b04313cde2fe8f36a0c3182425c8c10a08317f43dc4d1b8bfa346a598c175166140762fa83108aff41643b382b50afe142a678c29d01aa33c409f4f37a3061e442ea8f368ff31fe432e4ff989c615ac28b4eb582ea418271fd1850a9938e622e8d9c978b1384252476f8b363ad2364c7ad0d6a37b22bfc39901a6111a1cac4b5083a0bfe02a820d80a2111a06fc2ff0ede037c2bf8a9905fe2f045e2820d146206a42cf8603177619041f68393072a47f43644bc581be15fc5e0820d1462167c60691b31789351e3018e808d933a04577457f85fe083473a857f0d92351c106857f01be0bfc1ef8ff90b463a4419186030c7e38e45af8a2d0b3a0a2c80e46c986361b226a3c0df0afe0bfc54a85ff20820f7c1f683951c7e351c7e74e3f81be15fc17f8a950b3617fc31283df1c7e3fe28fec605054a18742fc477f8efe0862741c5f10a9d222e2ce875e900b1054514457f85fe1dbc2bf80df05fe08348d983df100a2f0c2cd91fc900b46cc606880507be18447fc85a311161674301863f230638e4741466b8cd618a281ac2a5063140062348bb09c5b10545da457f81be2a6c17f8a9307be303454b857f0ede2a522bfd1b90f361d2c24c8a9081bf0bfc3b782ff0042022c91682ff181a46cc2bf820d1c5a180481a900117d22c1c5f18a4d09ba185432084130b3e037a800c2ff0afe30348d9820d1c5a3034800860d0c1e2f5a800c475200147e62cf875ea06b47945f34e2d95562ac44f88ab9156a297c320859f23f537f62088bce8aff0bfc2bf876f841a39d22bfd1b3181a0f7c1068dfd0c3219642d18e2d0c0238e431f860101b640d42ce87ab0c8e1dbc374857f1c66138457f503581b6180451b841123f138b630c86590b461894606860107be488a6fecdfd05fe08348d98c0d0c020f7c7fc85a31c72036c8f28e2d0b3a291a7fcc021011648ac32f4dfd85fe08346fe831b0672197c67785b91ff20fb26fec20d1bf9244681a89108e4f1d54393520581b210c23bfc4e90efd40662af8ab489f313e480c51018dd244028fbc7670e1d46d602a83aea207104c8b74935853a1e3449a51018baa0ac2824c0d91fdd3fe601682189fdb06a48a54eb58b3a285273ac3b307d92f165188a9917822f145778bc9035218548814e3f8b4647da71dd19f0869346630e82e505b512961da855d08da129217fc2ff096e2de491385b9011638fc0544b79824a0d2425789398bde1972445ca2d146628bc2cd84df2372222c2bf480595e227e45758aed0aae167426f81a90c1a404a17fc4b7244e16e42d1820d01160bfc40289392366346406d91e5160e2eb471d8bda927346cc6068a8d1546216c52f8ab508c2185c1da8b79157242542ae87a10eea071429a48059272201271dc4611fd91296252862a927312dc91385a3236630341ef8d191272167406d863f0c02191c3c887930dd21cec3bb8e330afe1774270843115ee118c5824d1981b6181c32785711d223a54181845d095e17cc28c851703420e64734493981b624e4524ce330dce1ba439f87a51492104468c843108c2289a524ca3b240a287a49cc0db140227dc23c8fee900b12dc60692270b72168c8d9808b07be20142ce863f0c021e443c9879d0e761ddc2bf84db09c22a845458a5d209248141cc8e75156d20168d98c0d100a27bc4ef89e513d213841da893916f227ca49cc615240a1574252c7a10eea14ba17fc20d1c760f7c25282ff01b6180425b91b3011624e47fc86251d2243fc18184af081e292490a859f03520adc8da839b16ad2926748832301b618046068a49220206a4905828b1d69482e30082b7236a0e6c571510181b618044ff8e33236a0e6c5124a498c8a167c52489ff1feb137430a8ff4a06718348804ff981b618047fc859f23ca2c1c71991b507362eb27fcd1e3149924e625b92270b72484c49c8be716f348a474842ff8c0212dc91385a3236630348198e9121fe0bfc18184af081e482c31f8e39142a2de47fc8ad0a41746cc60680db0c0238e490591f98c7e47e452189fd0dbe1384917c29d0c2a1992716cbe5160613847168e32a067180471c9032a44f197c32c85ef0bca1fe425750338c7e036c30091e5148e40cc5814e3ba36630340458e3b1562216c52f8ab5244e48b6748922b868e48a61a480a8a44f137430a89f10b3e2ae42ab81a5202538ee3008c0d07be38ec31286190cb2168c911c9ed23ef38e48fb49ed8b3616744f64e3b894a37f68d98c0d07be18fc3008e3b150229ec6fe8a7d08ea1d7c3cd91de9c77488c300863f0b3a1e443b3875f0f361c3471d9227151e)) (q (ReplayFast.packedGroup 6 0x414c72d80e90f85414e9a6934f0c4220ac42384690c1618ac3cc86eb20a6178422882c4a0a7211c305934d08d21884415862b0f321d0c82987c2a69f1884415861f038a21529a6c61911e90cb625a84af01460074196534b8c860a7c3325349998214b4679466d8cda189a9a3c2a3064a0b029a2c5b31b254d0e14b85c8992f0c7464b45a98b52146a9a0c54725e9131e0a784c6a67f03fc99f52b18b364ac25f6c16b17d9097e18e825e807302bc01c4ecd896a3b3283ec60320f9046e31f811a8dbb016c36e42d182920b42600c05b18014cfe0a393109a4301fc690533d808e422291ac231246931366269106846319141178231247148d63af87910e1a416491a835aa3f317fc8fc4e7d8c0239f28cfd1a1053e467a276c4ed20614cee30c865905063a422dfc61f0b7e196a964cc0d0b6e1bc42b592c8a673036c8835337a1264cd682d910690af215c314533381aa46ba838c41301ae10c48389092a6630dc4997c27705c14cb619f833d0151497618d925ca657385c67b81011ced4ca62c98d4d0aa54c9e042808b080138b6043808b096534266c58d091c5a347a992c5ef0be20342991c4e7074a145a052c0a101494c1e2fa85ed05b949ee983927aa64313a40d68518a013402410e413182b204c26adc25704b20a4c10e4d0383f2356a11ac1f9046933ae6758c9f1a06317a715c1f925fe38ac2c04fa3874a107c2234f3b874e3fe279ac5b10b25363e0438089062d07ce7cf81f31e69361e0b583129aeb35d47d18d8f044a3d1a6bacd75044208ac6c34d759aea088c79d531f81420a6298ec27104ee164a98dc4e5238e16c48218592a63307e417b52f789ca146497b931780aa145a438c56b10e14c5623a927ca627029c14c52a18bea0644950501183f24042354c0290d514c0623a93009b67320c6ed8c65020a36ca2d5c32f0b561e143834005800a1cb2988c0b901d94c3e14b825899074c34641810b1c894c3607f8101194d4c2e13d821ca5f74bec4f9530788fe4c1a371c6e305613c3e3018f0ea61309fc0e752f989ca364c2cb818f25f138b61e58d0e9bfb38b46fe8bbca60f2b6423a8ae4a60b188c97885f8a60700cc0384cdf99be4b6a0f5c1a303d54c0623f8b18a5ff068c88252fd819617e297dca7103f22ae297cc5970b6a085a97bc4e50b2e44e428c52f1854e4bda7f5c5fd1fd5337e9788cdea5ef0aa401752f58502073a979cf7f1ea6076467b52f183c6075c6604fb59f6a07747c1527ba4f62bc2949cfcd1f660d4c78451c39c824a4a66fcf6d2386337a000c05f00014bbe02980e2a5db030c06285f8a5d7032c17152e985520b6a971d2e31eda078466f52e78dc64412972c425095d4b8e0ef81e919814b8632985f8a43728d4510846f12b911e690d847908c6287a5d9c47517654b7e5a78ac901d2267296eca4b03522ada7a8cf351eae15f47a852db99663c9c0ee8f3ca5b34b2c37852d7868a1bc296ac41308222d9a957c2e70c714a5e94b87aa847731b4957823aa5a70d1c2dc865a900b104c4024e2d882638b2927c347249e0c4291ec29d25a648f26dac5fd1b694b4e22e92d3088507d62ff81f4a5a7034c83d4e1b9c36141a968c3a1088d4ace2cf92b29dab155c76a45d58bfe1752633cc670a0d02460488798a56717fc0d487910ece416415b82b101a6177c9598446a59f05dc0748e3c8dff11a437f4457882a115a966c59f0b3629322eac1a90ba94b2e2db8c0d259343cc2e452c7a0d61ee2633c76918cd24d63088934a58b167c2cd8a30a5871d0c3cc52c182ee329c0808e4488af185c07484bd08ad4afe30d856f0c714af694b86de88af115c24d52bb899a3a4295cc4891d294ade1738fc6a56b0a7430b877ca1a711ac86984989cdb040473652b38732142a958c4df0b0135860d38d60922318fc48852af8db21db26b0d1f3233a3582478c8f11ac13bb68428eed05654ab615b92ab8dc21a72918c1c50a61115e91884569d8b3b141f641f5835207d2954c5591da94a9e25d86b31d21283e5078fed8bfe3fb2952c391078d452e2ff914aa33f03648cf52a38096038a950c51700aa06c2949d293170a11ac4d646ff8c1e1bfa94fc5a3097647fa94ec27d111d4a6e06580f8a3b3168c8ec5299a462126294bd06b09354a560bb87c0a527119c24089baa523105425e9052909703648cf884aa51f0b34188528d805200b4213521181b24842928c33924a14a2e25d84d0a5130a7483d5287831e494a824c47d20911b2e30786caa50b12ec32e52838be2196a940c17706b54136826862aa4ff03644dc47b98826126a2eacd7d0dd20ac42ed85d50f7149f62af8569171549ee2398ae4a4f30a7430882c0833f4984188401f803e067c10880a8a4ef39ec93189c308d62ed293ac0d91c2d49ce2fe875ea4e311a45424d6ba25a12f46b5526f8c8218fc555526d8c22183c52b526ba4d625b42358a84a4d71204233896ea4d3120c234896e9c2317f4708526786260c540449260a4cb021c0448314a4c7120c234847f135d498615582ad005d497e274819ea4a30c5418980890be2494283dc60320f547068e0924ca4bb0ce41b9525b8646197292cc6410c7e2f8a92bc6410c7e2dd26bec7a51af949561f68400a4a709c410c52518672417c18a924f84fa196a2c5c3110b1617e2926c3390cb93886710849aa00b) (q (ReplayFast.packedGroup 6 0x4d1a6c0d32d0cb9359e25c84489aaf355c09b81331acd355e6ab81391d39348e6918d2c9acb40c400c80749aab34f46e381351bb5354e6e081351ba9348e6dc81351b9532a66b281331aa9321609b8e9a9907068c0d28ab298c7318c52d81a313f9318e0d381a513bd211602392449033211440c81a911fd220e44180a897df07746c049479a4604440828e7680af251c0888056928f32e40838c70926b0f447a1492783a6073c16a909881db02f4076491fa5da037248bd0f5042d244e87a9050920300c403842f985460be247ac165025123ce0b480fa91d7020403f8d5291c731f40044195832a09e40e648dd881a134245ec3eb0d0d22de14081d291332264453c5d11c3522669168628912312f426948898c0624d243cc5b70a9121ce02a81b890df0a3c8f9486b839606c2432c31b062a3c341ba485f863e454a42ad06d0935211e74a845d107b1d7c3e0870d254d20de03492e31f6920c629685251fb520ae0ac808701511ffe1c0840300be020c0a6868f226e1cd486f83e1023a44aa3f8d09903a11fae0cb83c7254a00b416a81d08fbf100c1c083b88fb7086c10b819d0b211f561b0864e8f9f05548744537821604146d444d789ca164a261c537114e0b12161c5b30b910afe418870c82ff16cc2c94063896a244a008c0110fd5015e0828e5280230afc02b801106b23a5425d88fa80230b0c03184c3002203a416180570572028c0bf82eb0faa05d478444c380220b0c03180e90ffe015c03284c309ae0ce4439857b9efe0af47e642c388d215ea031c05700220ae403182ed1ced015e008848f107a1f6c07482bf06b212ec32e8323097a185c02b829d05861bb437786f50e721c3c8d088e311d612d420e84af022e113c44c924d210a22f23e3d1070f873a9c07344c38022387c3d1875d09861342033c323250900460518011099a12ec1ac806702fe123c3e187c71cfe135a3e1c06300c211ac64187c31cfe20f447a846b00ae21e444c47c385d621ac0bb8f0880cf004425d80a3099a015c033886f06b239fc26b846b0f86211c42f47c39cfe135c15f806500c60cec171829b0f8622dc30783828f8739fc26b88f508d6028c031806110f205ec64144d78f861ffc3ef87ce80cf318c008c057002223e443740118fb605cc26b80a302fe1f6c0338061003a00443f88453194604046d747f189ae028c0bf882b0fb61fc403180611c7a31bc0f082f10c6a3922415c06700ca018c71b84531dd51fc623580a310ca1fc441588f9106e05fc0bb885490cb0afc444924d11f22192444c46b0146018c030801d002205fc06e8db290ab019c03188908fe311ac44482bf0146019c03180610fe221540bf8c8310f223740bb88919c8a114c78b48798c1e384a42ac06300c223e432e889106ca183c6418e128fe3015c74883230fe24114845886e8fe30a7c051806300c20d44776817f25811f7e14f86430c0611a43078e1f1c261e6c06986e10e72399c88287df034210443658f210f1a140c1cc84db0a361fc226bc35909ae1ffc3e384691c3e23e43d188550fa9135e1ac80a300ca018426b88f3112223e473f88dd02fe21e445b817701a6313465481dd1de123ce235884689af11ac1ac885f1056387c47c87a3106e1d740bb84d691cf189424748a788a21992450c4eb0bf521e6051806302fe237447981771bba0404723487385720bb23f2d05b02750afe30c82bf0fca0afc48f857b88d61ffa15fc2bf10e621e42bd8359114e188444880a300c62282453c8730af60d6448f457b90e615ec30c891e91431ffc0bf82eb259d15ee30c88730c420afc30f894705d2224403388a10af6409c78248a180ca018c22981c51cad222603380631fae114c73b487f9fc23f5c2938f7e90f3186446e4873857e21cc3ea88370c4a182c310886b05d60a7492391b090e705d4305906690ab1d7483f484788e23f043d148318dea113a196c62b0f361ce471442bfa69a1f9415f832c88b30474896432d8c16413215fc2bf269a1164196481f81b638ca3f5c05711cd116622c87e588d2120c3f244598c42182c315879b0e7211643f5881f0f8e20c41c1481f81d21f6e02b87da8fd721e43f284c5853a0e0a22cc6210c1617c4051801d0256357422c829f098a0e0c3f244c5897a21fc261c4bd01d21faa22cc8a1097a229a227c29f05f10e0e2419332865b0afc9a6860b0c3e18841968879122e0a74739855f23220b12196c6210c3e12ec15f934d0bfa182c23484c5097a130c2278889124e0a7470f91770f361e6437086eb058a0e0c208832d12010e0e1a8884704d61d0c02b806300c21164332838307761c94381832f220a4bfc0ec81d7103e0a5c63b484780c601845f781d90561113e9a68469057e182c227862b0f321bac423829d1ce1211e30584690c4218ac3cc874308b20ed443748318c42179414f88650636193c25a8e2910e5113e25e86210c3e12ec033806500c610442278e5b10620cb4642483180ce018c0328e5b0c42071443f432d8bca17bc19642bf908e414c9a684bb08d2182c31587a10f321dd43758831269e1884415861f10aa182c16282bf0bbe0c8c32f85a30abe14c2418c60b0c3e2154310882b0976114c0e284690c561e6437587a10eea4d44191833910624d4e15182c0a6a3197c2d1855f0a69414e310882b108e019c0328063269e) (ReplayFast.packedGroup 6 0xa640d8878b1d523d0c6b78f331e8a073c16982cd08060e040558031105e393481a8f3f116a053405e880f04ce07dc85c48d9813e22366d684cc9107220c41b82e68f170284009802505321e2a441c5551f8d20de2aa8f9b111a13523c5c1b10ea707840f481e71e491a5e201893a803702bc0f381e903c202840098089004a021c3c588bb111a006c81a8945053206c479282cd1e79006e05781e103ce1e2c45d888d0142027c00d8013004a155444182e9106e3c9c14c81b70d2e1d4a446c3391a291e2e05781e703d21e2a24dc41509351e2e3c588e102ea0d6c38686e1220a218a3c5c78b129a44f4446859d226a20a2446c78b129a190c89a9011105121660ba923a8f17022460a89410ab632a44a540fd854a363a057c0fd015e027c01180130aaa24dc7cd90fb02f203743c5885911b21fec06a888c8f17004c01180dd004a02840e7878a916322c42b0889a928b022404382a5207524de07e894b0ac223da3c5c085010e30ec3c581fa90df444c88240fd81fa02bc2aa85b7180d1ffe2e28c06815f03f42aa80af0ffe009488c8696869f028404f834f0de11ffe05780fd0aaa1ffc437488d82e2315a437c0a100260224012808705323a7426a835f062e06c42fa85188fff1ffc26a83391a191ffe3a986190aaa4aba3a9c0850112224c4a582e910c618540e28753053a343418e832304ae0b040d0886e8ea7028404f834f004a075444988e11176252c1928db8815f43ec05741fb9ab2370a057c0af0ffe1d4c19c81fa8ea70214044875283f7004c0128555036207ec95b88288fff028404f84d5069d1a5e30f91ba83f702140448c4303f630fc1108c4483f7088c1128cb0815f03f460a808b010a02240438555111a43ec49b8893129a23845f88697232e22ec62583251926335c6248d0119c231ec0fd81f903fa02bc3ff4697982a02844a2869697e303f460a894d0c7e238444980a1011200940438555129607545f88bf511760c6468688630bea20a428c859d03423a025facc4b064a149c6614bf197ea149c5f84937926e03f2625c089010e336467f8c94928b338c46749378aaa3a5449b85f30a2e10dc2444937813e022c04386872575223604280891a2a002418f82548ea70c7412a47278142027c004834e8d2f153404480870632315474140fda1f603f2167c089010e132207ec089010e03f416784c9868a40d2167c0fd19a6312c39393550a46149c15c80a1010a004c0448025010e15547e381cf036e32b465e8c8f188233440c38225059e330c263869703fd0b3e167865718e6132466647278142004c0448025010e155449b894b11623e6c46c81cf036e21640d39105191a32bc65686e105ea077c8bd40fd99a6312c050802503aa022c044875301fa33248628cd10a4643c44a240fd813e022c01180890a4e24dc44690c301fa159c3fd80e918ea3204644826508060e042be85af0e4e3c7a861c52712351d4e3a985271236149c446809f004603f43fd80e903be171463b47538046027c050802503aa1d4c07e8c728ea7028401281d50116332420180851882021c6478089197a017c04f807b017a05342648ccd0cae330c13382f5099a124c08f90c30d1602bc2e28cbe8993021c647814d011633241c0840308a61254264912b0ea5460604580890b2d431665e857d19a13a7626a8d158112021c18a4cd399a61bc2686c089010e460218ac31b0629334e2aa8d0d19a63f1c4a6808b0112335467a85b70afa33f2669c5550b6e028401290c50a99310e6218caf0456334a686c61f09d63a72625c55526a6312c30f85b71a1933fe17a8cfe9a1b022466c808b1a1a34542a4857d09d62532625c087192a0214625809f0aaa4d447cd8179026a328a9a8c0a1004a0734663801326a14d562ad8940a6a702840098025039e331c9a8c1db036e32d29a7c02d00560aba9a6c48f1d9916a625c83a70b5135862cd8d60a68f00ac21188f58d0e23d42564e718aca39c260ac089011630527a6c3ad1e994cc627481ad1c2909061208096a3b7259c06d897e8bbf1d948ed85df0a114b8e255902ca59f181430492769a3b347433a514d8c2245348f952c18bbe0ac2942c1a30c0e18240d38a2ca2d745ac3ef48998b3e2262923c20f1b9948c60a99310a45b2e3c93f8a8ea363037c25649118b3624428d0c61110ad45de4bb81a913ad454e4b780db137544ae39783e0a1d338b4266506d853e419e0fc82fca0c712e487f50538c2a48c2813c5b3204d41162b890279bba17227e6c8b70d0a17227e4c15f02b247027dac3391d2241bc18d8fb49f830c3c04e858a8a630a7430a81c5249214c438486de9f6b4cc492e4f35834a24ca1c9c393094e0fb2786d2ed005d3bc6069910708ba4372776c33906e13bae19182f6913306a444c4e9d8b76152274dc11d0f1d39fe13f82cd1dc139ce2b792d89ce3069c44c4e5b89720e9c2204d8782ca361a729c61f0b76152a724c4b70959391e0e293528e57391c3958cba9c8f391c0ee81d91e91391e79781e31ee90a8615082b29c6f3cbc0ee8cba9c37182425a864e9bbb47fc879906e9bb7014c2204dc79e421044831467f841e0c5418885f5019a19fc2cb4ca989d63cd2642cdc7190a32a2060c0c1018a12ba6e5c5b105ad33e60448cf89b8f04e46544db99f92149c7bb4daf84fa08726d4c615038a)))) (q (q (ReplayFast.packedGroup 6 0x2c36e826f04d223fc69a4001986e050c0538bfb0d12079c0f48d3f1a5634cc6988ce321960b4c16682c905720b546928d35000234a40ac90c91a4e3d8411e90bd195234bc34982f50d4a35ec08f8d3b09263b12344c16902d6057c69280011a5116b669581e703c624ea2a2c5451a7a18ec088815b1a5115162a28d41224a34ca2a2cd33014e078469685451a4a0b4c5f84545820a34a402d806b0a89151e22983bc8a8b057469a826f02be34fc20681591a4e01fc0a180a70d161a3c38187850b5a147c0e990af0572131e2638d2e800700046a08c37014e000c15c8ce301d734ac0f180a38b8e34c2001c0011a8230dc0588d3517f6000c69581e31a6234cc2e18d43014634e42a187ea8147050c137840b0146114c69f81651a4e3d8403f86dc8147300477a8081000b001c69783bf0a3e42ba001c0011a8230dc05880a7031a406c8658d390a3e14fc6a1840b05963d6469b4001986e02c469a8143014e00146a180a303ce34ac67191490a8e0ae428f8d3907a6000469f81651a4e3d843da80eb0d36150469b87290cf201c400183bb08063da2051c0a3186d001661b8005014707a46984005986e02c43448d2702ca34fc2068c071a6a050c05380a3013e01645fd81e71a5634cc0c68ce30002452415c82d5059234e42a285f9019e0e2469b914f01d600143394547814e151c86540018162050c1e984530812000413782611a8617146984689980e30dc44b8d39081630fc3444897986e225c61fc18d187d225e6038c370d12101c44b4689817a01fc0a180a70d11301e61b826904de098c6978d351a62301c61fc1e71a5530ae15c81cc980f427c1a1904297eb01d461b48ff91fe34ba5f8c1cd005203e249dc93b1a612fbe28f82791a5e09cc69882811a86016c12d915f219d03c60e386bd01e1256606492fc928b34ec1c68d389283171c6a0493b8b86350249bc08104ce436a1c8c39120610e261c48f38921334cc1698d24920b0b4c69948ff832a22d61668d329163075c0ee88831a55227e2e08d40912f461469d4883a1aa30da43cd0d51a5521de701844e906f18fc41b4853990a36fa427cf09193e042471e484b8212043c0888da2901f0c74407483b9076035406b89e69077256406d894e906f19043218b3e906b1814615482f82c6034240cc72318020ee600583b8901f40ec0b183108ffb1ff44078c4503be3102407c1e103d235da3fecd9117de31423fdc165094604b23facd9b23ae32aa3ecd2a103651d4e03c86828e570f3478a4179a39a05e463481dd1bf51b6e066812882f305e40ef8c5a8d071cac36d87530d061cac36d875319611b6e39581e503ce076c65f468383be32b22b1d31d0b6a1722049c1770126134a1acd1870b66409c8ff84bb06b114de00980250db514060ba909289ff138c2db861f0a6e1522114c0db0a01038e2f985ef10f1006e07187d90036189404280230026021c3e280dd090606fc114885308fb1ffc24842298aca006a0dfc1bf1aa9038e00d80e304521ffc3fa85630fb908a606a801b0026008c06e87d908fa213c04287fb02e63cdc694822909fe1684341879500ea315a27fc013004a13dc27f81b71b911fee06a8835003511f6931801a81c7004c01180e3106e1f643f1801b0bfa0224427882f1076203c2ab847d19521ff431f85790ebe1eb483d87910f361cfc14f829d20b2140444f8877056e251440c447d8ff611f4482483b810e1f6404280130046038c3f18d55003618942454837906e006c3ec80130046038c60a87e30bfa155441d87fd921211f43fe483b905e213c31f85790f5a41ec3c8873f0bc20a7c14e9059056e068428e83990866227c1678876906f006c3ec87e3182a20dc7f78908906f004c01180e30fc620d6417884f0af23cda417c08b010a021c6ec8dc4901f1fd423e88fe8fff12e41d393268fb3027c0bd478b853e212a36dc1b1238d19a625d88f88b3312f436d453787823fe20fbc0270046109a0bcc1e103d237ba00dc0272062006a07ec08b01121662057c5f10bea1522018c31f0636002200dc0af013e0214011801301120094043801b106e220c0f0803103ee469412b81b702f2037429b80fd0fc6348a07ec1e1110618742aa8837006207dc8d2809f02f2004c01180dd004a02240428257036e14dc6a880fd237622c40438dad03f604741e988ec8a6f028401285550ffe073a0fbc883106e028414c81e703d20164045808500f6004c0448025010e06c43c58f3d1e8a3aa47a18d6f1e66073c16982cd08060e041e980ab0a3e393479f83bb029a099c334403183ce07a4441861d106e02840098089004a021c2aa8639006207dc14c81b10f163aa479982cd05ea3cfa0fbc61d0aaa18e40f481e1013e02140118013010e03740bc81f7049214dc3ec87c502e2373c6b181371d311f660f4801300460374042808703f60f4c3ee817101aa373a29bc09f02f2004c01180dd010a021c41d87d901aa348c6e782d30a6d07de04f81790026008c06e81e7010a021c0fb883b0fb203546e98db683ef004c01180dd03ce021404381f70f8a05c46af8e93026e37220fbc1e70026008c06e8085010e07ec1e987dd02e203546e4403183ce07a404f8023002600c44a28897106a1f4c06e817902e203546e782491b9100c60f381e900b20284045808500f6004c0448025010e) (ReplayFast.packedGroup 6 0xb72067c947109d032e14f859b035241b40fc8ced026e0ad205bc20f0b2d028e01784f3042a01b61f5859680d717d42f682da80cb0a0c855400786fe3eea001d2771c2d000605b806b016e01e461b800103d23502000c0a300f230dc00080650502350c05b81e31a5634cc892806c800301941408d4304f234bc040827f1a6a096c05b81c9000634ec1f78d3706fa0002001cd431a5e02041c080018a3e102c0038079186e0164001800103c634ac7ac8d37079a0eec86c80f721b6054c692406580ca02dc0038079186e01640008bfb21a234ec04180cb1a72100c1c081e903c6350444f8d2b1a66350c86590c719c60b4c16482d504c6147c29d8d351a4a17e40a990db21b20eec1e883cd1a7a34dc31a91e08197019400080a9004e006c6a08543078d02de6988941003601e461b800103c20812057d099039d028e8b48d3880db102c131800700da34bc040806b1a7a0f448638c391a6a0b4c692863b089a054c40c406da15e01ae4588d2c803b139428d400d870a2352001cbfb005630a469c800d1a4e03340678003081610242018d431a7e34ec25583ed0b12001632885f88007028c69680051a7e30a469c80010006001c2a28d310b1e09dc13884cd1a8634bc2968c2d0fee01b2001c0031a4a001469f800d1a4e0074011806b028e054c6948d3505c20cf4737406b814634b40358d350a8a09d44588d3080d7000c69280a31a5a0af403580051a7e0034693801d22e101ae0578d31014601ac69640af814634b46148d390006349402d826d04ee09c46a18d2f0a5a02048538c2c8147001469f854504f234bc1408d43010209b41398d31000e000c692805b04fe34d40a9868f0e6a01b400084cc80db00346938c291a72124c25583e51a7500160368d2d000a09fc2a240059a6a30a469c80b70006349405187cf0d361ca4866806d1a5a0554229805b04da02bc8758937000902be0038d3104e61512051c06d1a5a07fc69880070572000c6928155005207445f781cc80db01ac6988c291a7201b46a1852d0a8a30a469c80031a4a02dc13882751a5e34d415e83c30f9d01b603580a31a6101ae00a806a801b01b40068d43014700740118001022101b66988545000e00346a180a31a5a000c692814d185234e405b802b050609f469a8d2f057a0bd403682d1023e100c2498d3b0b7a0fb2006c0a31a5a000c6928545015e34c4003814f001a30dc15e80eb1a6902be2a28c291a72028c69680031a4a053405b800104e209d46978d3503160bd415e80f10f5e34fc35c86a5184a047a006cc291a72102c0018d25029a09b403f805b0d1e1ca488486bf014634b429680b70dba071c0068185077634ac0378882814700a405180af000e080469840af814602bc01480d104f209fc1398d2f1a6a34c406582d081a3028c2a340af985234e400e80230002102c6a182810151028e01480a304fe22d40e640a3815e350406880070145034628f8d35015e350429d853f01a230a469c8d430816000c692814d00fe016c136801d004600048848705098e02a2168c0031a4a01fc0a6826d00b6442438282f523120b441a881811a51131e13c84c681a330a469c8d430816000c692814d00fe016c13680b700560ae40ff8d31000e065489b91091a5e1a943aa82f5023e124c2c983ed1a7615f42d740af800630a408b8555015e0a042a240afa64a02bc2a485f301a103ae13a80ea8b1f000c692801d004600048798d3522c60af469643c38d7a30b2102d1631a5907fe13980291855032e15c81d080db1aac38286cd03160af40ff828b2311000e2a280031a860a04696801504ee34c4035c1dd17e9000e2a280cb01922fec2c78d3104e634b40358079186e07846a080030a7234e2035c2050a8a163c69882731a5a01740638d2704ea34d41388d2f05ea032418c806d00fe09b42d69137078634e42968079186e01ac4cb4205818e349c2a2858f1a6209d469a82711a5e0bd41398d2d031601b413680b70056437c3528205023e15d42be849307da34ea2c7c8b11a5a34cc169858e829f075c43c406d8a8a031c693801d004605140a78d291a6a01e46b6827f186e01b469845ad8816101c4a2458f800203ea2a3c029039d151600e8023000202a21ded1510cc20c62136c0010046096c71741618cb217b42c840f184da114c29680f0822309dc05440ef8162044403840038762168c2e3854c8003000400140eb83ba34c2036c1dd1a5900060008d2d00da35040ee80a280db00040f08d2c801743d410e40078166000e03c8c368003029c00380010b1e000c4844007800634940538007186e01d400b89050399001e0018d25014e15146a18d330b5a0b4c6714003814e000c15c8079186e00042a2810500de350c69485ad02b2057c0c690cb1ec234fc9a0851f1a721f3c22984090d361ca41de4003814e073400b818d000601d461b85450b5a350a001c0a7039a005c03a8001814e30dc0008d410006432c07540038002350461b80590286147c29f85431a8634e420580031a4a059c0b0815b1a6a349c694826f00fe02c434640038002350429f8d430a8634e42058c370016001c69f816b02be000a005c0011a82029c0e6818d1a5634cc005856f05d1002e61b8d3303c634c41b783630007000c69440079a72114c6a1851f02860ae4077869b0e52151c1df806d000e)) (q (ReplayFast.packedGroup 6 0x31e44b44a6781aa035c533413b82761ac4356905920d6388265fd1cb0f9524ee06d922b127532be65780d701aa2a6a657c9c301b625da656c32505f132766ef8c5703d2373a64ac6db20ba04a2649c29f191f069c4784c8d9366166c4db4c898b362e32642c17514f5320699a893a98f7474c5654c7981b603544c74b2b9dfa1ac2135c81f1655099e13582671ecd31d63258f4d123d31ae178881898a33a9c15a4c4d822e365a625c5f10bd617dc00544558c1e105425e862725861152624d26520bd0b4e15482d289ff15ac27f4c4587ce4d1a33fc31d0cfd08d62ce823495632ac43784aab814e2aaa621c4032165216e2f3885a988312e49684c3f89d6394a480c0ab120130de14b912e91d701f44754c2d88be35aa615c06126791b2e30086ca803f0aac00f48f18b3623c25bcc5fd1af9129630784a49573180c95a4ab58b3e33b2558d1bf25952aae19e929c9547040c9864a8d863e4c3a53fc31b24a129be2658b7889df0a9c2774a5f870a0e3c22349f18bfa180c55649758956071a0a6c0512111014e06e80e100a63b32076c14d01d9217625583ec90b717b42fa92a48a6b09fc0e9452f82e605d44d4445b88b615540de8ab910b6217496c901888b706f455c8aa30c1e11a422d853514fe412c25d852f14de399429a8a7f06460c94806452f8a6a29fc0de8ab908b62a8c234860f209612ec31387a30eba224455591b301be297c8d083230cba17bc724445b8a6a482453f41bd837a2ac430c8535030225d42b88a7f02ea18dc5518a8d091201bc1d393230a3a31ac1e390d5156a0ed465141bd92ea14d453f817513e22a8c22d84bb1d220c8c0de835688b7216c42e8e73156a18644f8853514fe41fc3ad87450ee62a3426e861310b621741da8559211a116c297841501d2168c5558a5f1f4a1964265834b01512fee2b38617076a13740e2853297e317dc2f7924d0952357234bc6151c8d18ce2b88f9a8a6b18cc558885b10ba4b2455a8535208a31f455c8a5f0c1a07142af86290f421e643ba86eb0e862a3423f8bf10cbe2a8c25d83b50d2d2fc619183391c8e29ba29ac85d10b618cc55892c9156a2a8c3098bf10b462a341e283b517f62ae42ae90950f421e643ba83730a6a12ec47c81c514bd2fee42e885b0c662ac49648ab50ae23e6c7e6894114bd18ce31989f197e22a8a319c633157230ac6068ab523be1e8c3ae84d90c662ae46158c0d156a477c3cd876509ba23e452f8aa30c1e17fc0b78bfb18da27c25fdcbfb10be1d5419c8a6e98572a8c3198ab910b621746168c2b13e230dc0b7932d10bd30de25d8633157230045514c2d897649bc6f984cb06360ce414a837502de3002615c59f0c662ae4551860f0aca346a54cc79d23bd18ce5518a9910b621747da8c2b156a25d454c82e514be071407486330c32493496988f303a6397a319c97505ca297c0748c2b156a07142ad8a990c6a18cc92692d311e6074c7314a99953230ae42d885d1ce52a6655a8a990c262a8a54ccab51856297c5468df3185a2a641cd8aa3076a19a46e34c2d8bfe418c18f921f13e130ae5518a6f05462ad426e8df30bfe30ac18f90ff17f61df43a68459096e2aaa5fdc41117f530ae55a84dd13e207142ad8c6d0ec61c2429983b5151930a62db8c7c984b1834603c5570b3e346a600d10b1c3d2fee54c84150a862aaa5fac61b1fbe46ec467828119c52fce08b84b297e311ac4ba4bef98da47dc89440918122189a4dfc11d252d251e2718e14928b13742ac852e928315840e28f9282230c7c088443581b610d249dc0db027524de8dc918d0f352426283919d10f1241625b83e70746100247fc59b0b3e286246ac4cb02c122d62ff86011711032606482ae91630964129831d1b5d228625c8440913f0dac0c048978d523f12441c1c501d20b12089c0e9022521e614f82b486570cac073484f996e0d5a40cc2dd05be09fc05741059dd2395c0828cc08fef09fc0ea47eba1263b4c448437186e219723e7c6110f6b17f488b47af86720dc4926478d834e1b723c2c31b1dd91d5632182a30f191b7630187930c8e1da437486dc8e07167c0d487650dc21b76960850680db01b42f988bc8d9b11a470f46bf9e4e3d2c15e8e4e8d7b1044307866c89eb080427a90571d711ae626e86130bc5166623385988d5714fc45b46a58aae183487243738c261d0c3848e2686e30dcc1b8932f0cb51a5e30991430a651a3e094812f02ca12b2003c407000d1a36046822303e51a2e13f91548d131a2406b80db12e51a264df80d5152d18ee2d98c7c8b5f3a1432e45ad82ee2c222c7c4051f95162604186968a93027c0be45478f22175c28245458a2e42a427392548a870c7c70d411381aa044c9558e3284af165c1fa8256840b069c10282b68a77187c30c857289e70fac87844c788ea346a205c40b098e32740ec8ee6898f078c0eb8c9a88173b6c64c81dd1db10f961868bf28787190c82043bb82d61bc216dc20f063a095a16acaa713d631b455442d3a3d2373419980c7215e0b8a168c5b111410b262da80a884f30ea403b42718bae404a136c17101aa3132102d19d0a110806015801901b907fe23a9000839312f486941c782ca13320c2d32b030a36ac0878c78830b04240818c5e829f17bc2fb82dc823f180c6814111852e0dc2078c31b025103ae30e80d19ad2) (q (ReplayFast.packedGroup 6 0x5c46c840a3802222f409380a290fb12d471847a1a10241fc19184bb22fd1756272817e8a8f12d46d6841d0a8e0b122e5c63f174a2eb419484b500a6399c22e86090b56191446b8a250baa116a2a3c0110f361d943ce8447073218242d5863f0c8a172c2aa8547174a3e8c1d6850f24c217e2029c3290f421864069805308ba10f45f8804b10fa03a25f8c3290f42014c22e85ab0c32034c20e80dd024e22f4074c0e90c7e176c5ab89b71d26116a029c329096a10742d580e917e20fac259812700a52fc60c0863f136e2e5c297846b182d1e86194848f0f421edc074863f0302305c1f5852e8f430ca425a841d0b5612cc093848f00a51c3e31f864508b63cdc5d646efa4fe2e3a2dec4b707d61654180864e8653190431f8b9f01d22d442de870f0eb62fc4377832306a60ca48bf46ef8b7a1c3c32080e921022d422dec0110f42155432085bd11da16ac2ed85cf0f3a1bbc3148ba120de39cc1918345173a41cc56e4bf18c8203a47058b508f43190431f8b9f0b7a03a45a885cf0c8a0b0c1ac828717422e442348b79209a1c4c25d91dd06a916f6320863f0b662e7a2d6c3470b7a196a074c64101d218fc5cf85ad0b561e842f885ed0ca2357446ec9750b211e8632080e90c7e2e7c66d85aa81d316ac19c87a101d11ede6bd8d6e8f4316cc7538ca481d300443d085ad099612ec2d583391a2a0c6c31f85cf01d22eb491387b7209503a6008863f172e16ac19c8d151f6a26dc23582e50c7e26dc5cb8ae301f603a4604863518151e862d583390de215542d685ab17e218fc3d086050c323e6c3f888f311ba2e5c5d48ae3136e07140748c0491bb15541ac47a1802215542d684cb0b560ce468a863f0f422eb414a82c28f4300442aa85ad099612ec2d583391a2a0c6c14a837502de0b0c31f8b97244e30022d6c5ab2366470478d83390cbe3a4431f85b3172e2eb49138ae3091e26dc0748c088b57190c2d68b090c7e2c8c44d8b1b184e2c942348ea90c3e2c842af8643113618fc59185ad1612309c5928b1b08d23aa430f8b210c762af474c85db0b9e175c31387a10f321e8c3ba86eb0eba071482982c104de23740a485aa9d5300442d985cf194a196419f84bb052a0b0c2aa904e984f004432185ad161218fc591863b157a2c6c2d9889b06b239cc8378ea916420cf40e281d3184e18d46114ea988d6263274cc0110c8616b4584863f16463a64592861911364cb46524e998c8618fc5918641163a16cc74c8ea78bda479a74cc0110c8618fc59185ad16122c6c2d9889b194a196419f82951d3215541614e998b9e12ec234904a8b5b190c2d68a649d0b1d6483f45ad8c8616b458c8e85164a18642ed898d01b211dc749cd3f056534c639f80e7163516b6321898d0b5a190c7428b250c3233842358b1a8b5b19043218b1d0bb61b844c682b301a6399c22e86431d0a2c941a8863f164616b474984bb1a613a4e3218e85164a186431f8b2309a61d843898cb721093a163208643163a176c2e7862523ca2c644c68483235e034c741c48f1ccd24762dd891c9d030e84450495992b203da1bec37d073939de0698ff28cdb173c2ec866c9cdb068488f4e639fae3dfc72ec52d1fc5395620887549bdf036c7d34de385da0dda62ecdef18ba07646f14e5386760b8a727c4b51cb939267368e0e9c8f076472a47fd8fea04e43fe4e4581d2391271ec46b1c8938be14e92109a530a74694411b8b3a046a04cc09900e115ee2bd8e769c4338847a74e279e9e3c9c710c52d1ead37de2088df68db3078c66540cb8ec61db487386d90dd2032a70fc41d201d38766998d1a922f17e418789168f5f0c6c19c92650f5d38367068be50ace2eaa706c5610ab62e9a625c27b1895380e1ef84989be742bc63f47a99e7a18d47a342c5874e12e43d4428f851e0b120c6c4e9031a14626efc3251c8e45d467f4dd99e2a3b2c0998e1c9b2b15f47d84d719b2a04e47854221844235c26e9c31d0621373e210844696bb10545ae4dc98bf2370e2128423005d36fe7e292ef0a3536e630181a723d61ae26dbc31d041e09526d5c60301b63ffa185c16306161b6a284c4dd034e14226d0cda10c4d368e3048fb89b370ce418d831080c3451c171404580c201147864d978352206a6c8ca1f12ae27dc08989e49afb3f9c4188f829af7498c23589b89aef083c26b4d6fa4c627342408b989adb17c42fa854a9ac74b34523859d17cd357e0d38da70ab648a26acc3730eae13426aac3910aa514262ad85089aa3396c2f98e149a87119c20a84bd0e8d35062d986589a7f1b846704d3d81aa140269dc11d19024ce426792c70dbd34e675387ca9a6b05cc69a4d3782ea04743384d3588ee41c2699c6410c8629a2531ca79023a298a698c5b323fd24462ff89109a5f05940964501a66a1402338c3250ce232b2696c17301aa441c9558d2b8902484a694c6111fe5349e2fe8e0c9a4b19743ae8d23897641fa3dcc7b9083641fa686c55f0ad22a2a681cab11515340606a899c99ff18342af862899c31d64386817719c24212676cf531f66075c7bf4ce180ce134a15fc2bf06ad33661788f0898a703544c64107820e314a66bc08504a5334e0e790af04e6094a668c01924a933362b2856916a5320608e80db1901332608e92bd220d215642a82f89987293c06d8abe98f3036c65f4a6794ce) (ReplayFast.packedGroup 6 0x420c448466582ea22422e5c053181a46cc5d58ff515c9131e4f28b27143d08a6029875f0f221e6c82c873b04521b2c542445f8aaa2ac470643c381b6035c4b6434f897a3002195c3c3096e131c195834f1712172c541845f0b3e427450e445fa442357c5c5434f878612dc1a784c70656172c45a8665244242745bc86b908be2b6c5cb8b95150a179e2ad8d6088bf117c2f38a8a88bf184c26e841100a6156c22f829f034e438222fc4dd00a627945298c6d054642b21a7c8830b950cae1958b890b960f0c45a805304162e342cd879120b2369c541432b878612dc19585cb0786131c45a8665188a40c41a7845f172e2e542ad914b034e2a121a7c5b70ade1bc41a7854d059a3f1a22fc4110f72117c5ab8b5509be184c029866f1c8629ca3dcc41100a6166c5d4845b053e036c6dc445f88be1d660298d9c8ccb082c1e1432b9726004426388ef1ce62e8c2e586130cca2e94270832a8ccb004426388ef0cca39cc5d186130786172c2d991ff0942164426d832a8ccb2e4c00885cb098e23bc3328ba51ce62e8c27086130657104445a805315122ff414f832a8ccb0f0c22f841116a61ee425d907f0eb21ce45fe8430898f0f0c2638b8904162e342cd87ee8bcf036c3e344c78786082c2e588b500a649dc2f384c717322eb4208859b245a250a263c05315c6137c2cd87910f561e748ef84c709e74794542420b802216cc8c383eb09e61f6c46a820b0151131e30786650036131a332c0530822183c33284c7053e155468147db8b660fac27991e70fb617b413d8ca48fdf2e3c0298db51709154e8c285528f7316cc8bf86590bde17b431084af1e0e05fa215c59f00a61e448b78e7d0ece104421581a915091e3e0b880d522f91dae4f28e29143d19be53980db01ce2d3a334c1771365172e00883c311362c7c58c85cb0cd212dc84e8e731406299459080db18da34c43b5466996122c6453288c71635172e59288bd16310f0e00888b500a60f0c33787eb09aa39cc3c787b9170e2e2456c8b8b0b9619a23dcc78f078619bc3f588b50f72220a3c7c78f16311fae7cd85c118f91ee600884d51ce61ee45438add173a069c06d84dd0ab624246b0859f173e151c51047b98f72104c02986691516036c69d8cbe8f7334d44be478f80220f0c33788b500a6226c58f8b1d1ce6104c5908a650d4a2af435cc48921151a960d384dd053a48bc7d6466f80220f0c30c866f170e2c644728b891ce62e2c08e8a83053e069c2ad88f10f1e32dc5c6466f878619bc3528a8701b61f1c5c846a58022014c20986a516a623045398e7301b60a7c5aa8db9169d1a9608e817519023b7c3dc466f8022186444d8b1f16122994739817501b62c840d3855b056e452c3708b230e1a213a334c4dd054618540e2855b1b064a7c340434f80220d3c73944f99b4e1ba435c43c3878613e45c38b1917122e3c50e8a83023a06a414f86a50f1e1fbc5c544f9a4ee0f0c3f588b500a613e45cd8ba11442167c3c8879d23be2e742db8c7d20162b7227cc3c30cde21e445a87eb078619bc209888909f2245c31d8b790cd113e620980530546184463c89e50b3e387427c9102922f014c4fb859f23f219a44df879b0b6612ec8ef891690f32e9c5138a8f0dde06a443c488995122ff465f466f963e2c94501859f0ba739c453243c38fd622d42a392770cde2e345c38b1917122e3c2cd86690ba60f0a337c7eb24ee151c45a8053111219bc5cd8ba1173e166c3d687910eba1e748ef8b9d25163032337c66f18f22a3a337c5e7116a104c2a386690b36474c22d466980a619bc33489be8bcf49dc6044547802244d42d985e7206e0fc499685470b2119be0298791137e1e7425d91df181a2b845d484df0cdd30265d391d3151122263f588b5163a49dc2098b25163e014c604859b164616cc31d85e7157a299481b83f11d822222604c41300a6250c06d8a648fd71fac58c8b87023a2e3c37f8b84922f303432c862115c11fae48b87eb1742479454347eba4ee1fac5a7811d18591fae6048a8f0dde2e640ba87ea981304748f287b98f7212f454245e78022461c2d985e50bce329432c817f02d63e1a602c21d1b5e09ec32d4bf1974e47945444beb8aaa2ac45ce4b798b3e166c5124ae388b6474c5d64917964a22f65329049131921e669c887891072a244d9919f17251c3e8c2932887530ea4161466f854618443be45cb882a2e122d6c573058516ae00885b30586461c0b0859121e6151e2f68ca4875300443108fa521e619621c5c55515610ca600888bd1b0a0fac1868ebd0b29028e107901d016d014e31f83290146014c0de4387896e235a029c0530c7e0ca45c685db172e48444db43298b56028c30c8605065203a62d980e88147014c31f80a3175a2ecc31f80a300a62e3422d80db0e1d0b162d991e68147014c93b8053090e16ac2d98beb0652028c2f680e98b7a3292051c5b323ce0ca2029c329096a1074029844707520044194841d096a014c2238dad0c1216ac31f80a301d23e8c9308387175a1864162850f0bf10e1e074863f136e0ca40298e6708ba176c2e7864516f218ac33785470c42187c5718b9711062ea2074c63f136e0ca40298e6708ba116c2e5861901aa03a2051c5ab0652182420e8dad096a014c2238e6711ae028c1c3838b0966123c30c85ad122e43c2506ca0d12ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x58c031441b8a0e18642a8841b00a62d3c5a88a7316aa340420a829f1b71106e20d8a8713622e446d3846b1a7d106e2ff805308360a7c69e89b508be26ba20dca8524d6199420d84588aa32c245328c53131a2c6c0d3846b1a7e0ada283cc0d11b22b8a27ccb4f14e6044c4ce441988322af2238c4cd0b5d117e20a84f8883317fc0298b1b163a299459084150d490be6020861916a62c7c5448b93136603542358b8c83fb0ce418d862111f207f463e42d38b6632948bf85f10bda2374189404188e203a48308041174e23dc2388b25107a289c2cf8a8f05a60be45d684df0196117c28342f9964a18ec1058ae5174204745cc84bd082a0be4191885485f31bc45d584dd0546185c2ff8053082a360c2f184bb22fe2eb20fecfc11b990106238804106362e8a020c47101d2179c020859f03fa1e7c5bc87db144107f62f380410b3e20f4501811d0dfe287a020c5e70bfa11c40298041067623e437884bb0f5a1d7c3ae879b0f6e425c8ef89b4808301042f385fd08e203a402982f908321eac8738551054607f490a8a87083a12d42ab845b09be07e470c82fd0ba70f7c5f9455780a64854308870f24e2301c54541fd944212d40fe455180a62b7452989f7083a12d4959441980a62c7455e8a65083a12d491e42f989aa03a40298543163a2b743e788c117d507f602989e51442107491e40418bce17f423880530ba60be431d833b11f231f437884bb0b4610ac08e87ab0f2626fc83590e70ed217742f0849d05fa020c020919508b62ea40d48ed4808317744098a25144607f42ab855108320104283442b98fa16e419d88f9226a10aa17cc5d30bce17f4029883d023a2a643d590e705f20c8c37891fb1517014c545921514452a660298a531b2e27da2e9c5d30bcd1c3e2d9861f09d61c3c6e545e389be07e42f1483d81d211c43cfc31f1b45179e5448b1f1726183c14f89b30bce4cca238c79f08e226e23cfc79f08e22a645d1831d107a167c4ab4ba39b4603a254cc83d08e239c44b6483d88e226ca3cfc83d16a62c245d1859b16ae082c5a7879f17162d4422c8b5515321d325d1ce7114e52e2e6068937877613321a7c469069d231e190864e918317f449b483d88e226cc4b68e71191a082c4d881750f6e0d3c4d745bd8abe2e8a238c181107a11c45d38b5902e217fc5ac80530f6e123c78482eb0c420d142de8ca50b362eb2238c83d030203a4238817309062302238c171107a060407487b7091e3c241758621068a46cc65284bb118e368c238831d16f1231e6008b929183123c5a78c01069e12ec5a891b3096a29bc463483d80a623045d38b59164a2a3c06a829f0f1e41ec191883d0b363e942d98bac91832e944608b0914e603542418e13191618342aa8b8a974b05c40c087b7091e33625c6cd3f220d1c066a2849e88e317fc02981710ebe1c043cd832308e246e43788b9497172ac45aa45e39d8e178a5c4c1f9256123962478f08822705cc235811288af047422b48c7933a2d3c96f80fb1c7922d656d84bd15b920f65928b59064a2b9202bc0570f0a3b8c0848e348f0b015c64c476b936625b44be8d61136d1d6619d87278e4e22f2337d02d0cb9179e8588ba68b7b1d7c67042d385a62a3a2c5c46917290cae2f985f71aa90b4e0d48a2681d30cac07483391a2a0b4c30c8b2305ca1bc4652858b17122a0c56c8b8b0bce2e322c5c0e906560c6c19c8d1505a641bc7488619194a2c8c17292d30c0a162c0d98a7f02ca3f0414a837502de172c72084891aea36422c5c3391a2a3a4430c92d308570b8442f42d3865603a419c86f108563f24169925c88570cac07483390de2345416982950f090b4e19c82ed0c420a946e688f905a642bc03042ad899a49320dec09d02560ab42c540e9865603a45c48b4d037a11742158e9520d215545c58a83034e05d48a58bef171a1ae450e442ba4ee06f60748b4d1712239419588b5037a18145418ae3171605d42158555034e2fbc8a58a1d171a0c7483c8ba48857014c1ac8c89108d08a62cd883c837b03a45a68b8906562e3c75a900b23be2b6496b8b8a81d306f430c860501d223045a9832b116a014c5398ae316aa069c2ad914b16ae16cc65285bd068a2d4456484130d4906f60748b5923ca29ca074d1c304521814195861925a622d446381bd096e235c537842b01d22de2215c4b700a61e4439d876b08560e6499380a8837b2e943ac859b172e06f45cf80db02ea19bc0734665950a19945434ba58c3216cc65291ff06921332463cb93118e2a22008c0111b9d2e6e0088dc8964f00446e147af80221eba0a6c01102992c8e0088fb486e300441b84ae3802239ca164c01105910e26008838880cb0044032494380224c12494c0111251245e0088d809207004496448f180223772477c011208923560088cf8833f00440cf48bd80224cb2415c011105522be00888ae90cb004443248ad80224bc2444c01124c1220e008926690f300446a5484f802222b23f7c01122b91ee60088f8c8ddf004481146cb8022240a2e5c01122ad0b8600882e089e7004475e44c7802243ca14ac011052902a600880a8805f0044017442180221082114c32b116a2fc411484f3173108a693b841104522a3c37780e70b961ce425d8e84845308a42cf859b15c6131c35cc5b30bf6083c2fa85ed21e240ec4ba86588cdf) (ReplayFast.packedGroup 6 0x16a2539c3b50a65255631282ef030229cc5ad895497e301cc0e84beba3e62d5c71949558c22189c3cd86e10c7e25544f18ba98b3a38424aad23f12a929ce0c0862505de2d6c5d490d503421844313879b0dc2189417791f3030225ac539817323912ea631282ef238e2e8c07084911c2e1a240e28f7f174f074480386850332094c1fd851a974b0d6c14381d704a206547744ba38c4a123c6a84b91838a29f24d2c9a50c4a0bbc0c08b5b82ea23924d2c38b0c22189c3cd86e117222d6c4d24b918716166c31f8e1096f3069c0d289e292ab38cc06a895496bb0f3467d4b5ba0ee29ea5abc1a101a616a25a9c3b508a913e683b845a8243008c0904343868613e2590c60326951d6619c87588b7b16f47064b1f8c1a377a22ac46908a909c62e7827081470c740514b09896e3112493c4e7124d0c261848c4a9603107c6204af58c064632570c6032469173631f85cc81d70b9407545998c821662432cd1510c9162602f8588803f009400f4adf8ada2fd2138c64504e11a36143868c9533180c917481b8c86206a0cfd265033d2a5e0ba8eb295171214545432b8bde0caa545c46d13412a260808e8e8ddf0d241a386ee94cb2d745ad4a53868e16fa512c47508d22b9a511c47514a92836307861115e9280e2fb85f11dc235b24f6c6110c1a2bfa494c125096612c42fb8d86896704942594121863a00ac00a819f1106082409080a891ff037c25848c18c224892223c60d088d21e623a8a96903311d457647938f2627f42cd89fe8f2716742cf8b008edf23fc3b78b7a8ed74b14516859d1781131631f859d0f21111e307861115ed0e2e1c58d0d0ad20e2c46084470c2213122a7c0db1c75152e209811a888f02fc2af8ae0837b05940de443b9fae0f4c67b43ad8aaa10ea08fc59d023d0e2e00d838a874b059414a41cb814e133205fc3ad0c42152c30386250036155440c8447264206bc99181cb115a00bc21085f9123e144c49480bf1c9e1daa0e5c4e30036155499185170a9e072c1d244479032152c1d686210aaa1aa495084470ed7006c2a5890311820eb42aa932321aa1884312848f24c61e4c178818110f21daa3c9c01b1206188419d88f920721e4a4dfc3a70a39111e25a85af0a26111a40cc3ad0a960e9c40c49278746145a41ed0af124d0186310806111f10e1627191bb070a153a1d6c83d0036152c481834b0c42181c1d6851300aa0e8c45685f910aa0d2c31085550cba26fc2138029123e4baa4dfc01b1367132c05443ad8696006c1d68855869a02a21d6c34b0036240c310865d0aaa21540b483ac928705a4171483d8036152c4818d0d0c4a121c2a589430036240c2aa931524fa146441e89b3017e230417892749367189400d854b12061554274891f0bea17cc30389289287155400d89030a3213a448f85f50696188419d88f905c6018407980a8925318847298c6a875b006c054434b869616e47d243a5874a0eb2484c3a70a2d20662aa851c82cf17b42fa85f30c0e206405f80f7014e059c4844927839e09cc128455386ba193a1d6c4e3075a154a223c5552646181c00d85170be617b4223491f839e4bd4911490989d2073c0354879921202fc06e8051123d1e4e00d85550f26145c02a88ad10f20b8a3c9c5f50f25247e00d85550a3a14641d689288f8317d43e0490999ee385c0858f0891bb4354024851c9183157c2b489b4916b0e9c7688e5a90f3063497a93430361215628e85170bea17b43c9c4e90f260b8a41ec01b0aaa204e28e83a310f11f0695085188f570de400d855500cb4d0c03281108ed70b7c3b582dc8f274bd48a485c88ed706349844669863e0fe46dd4665a0ae4bb21d4c5b30751152e2a585bc836b00b400c81b48837190c20d414f829e02ba2f3c4f5123d16f62b285690b79152e614854a8bc7123c6b345af8c1210742fc45078a0e00ba2a9c6090842250a2a6c34b01510d061a083430151152e31282f1091e498c2a940d1854a31fc06883bc89db1534276854a8aa706047848ccd0aca15a4334455193da116a283cddb0885111e0a6844688bf05ac05444579ad20b8a20dc63f16890b5e20880db18a210c2114c4b9206d04ee0ca8e3e81d3154c16b4041808208a43f580e9008208a409d831b1c361864156c339194a4934156902d02ca217c53f413b81d2010411486190c12135422b81b30276107422f82950a0e1fc42f3807919bd1066457906e827716bc07480410aa2141c20c813b0bce3f1c2aa876b0bc6106a2f3c0e90082141c11484570b5e418c0d9836906ba0dac83788b700f21a0c205855502e61daa2f1cd6102262e5a2d7c0410452135430c8557917a329222bc04101d208a418f906288372a14543896d24d6115a09dca5315ba25f445a80d5023a05cc09d422980821864074822925a6106c1a291b30de2329427c82a5068a186430492bb083a47f482b80f705c6249c16e44f9854a05a40b283bd05c5106e27c80410c3206cc163845d0aa2283420d818105ce06940ba8edc8aa32b7c4d98a8902262e4a27cc22920aa03a220dc4f915910be625e87c0845303a402086190c120be4283841b083a117c2a8820b192a018c25d822914e62d546808b5709ba156c0d3859b121108a602080530452069c6d386e70eba41fc40d859b191a11ac5cb42298bfe014c935845b02ea08a222fc4cb1d22)) (q (ReplayFast.packedGroup 6 0x116a23cca2308f21c3e44c91e5146111e62ff84f713f2184410588990e1e11e44868627140a20143cd49f984162ba43208a250e1e24344fc8c2515d9288e22d8a230c22082c699870f1b92167c40c4a2393be288c527859f0c8638426edc6e112fe0c7c8f28da315dd365e19180b785da0442051c3eb016e028c2f9832893f324344fc4ae9a3ca2ba2693c4690f41097e64b908f04bd140e06d82b70a06469a63dc3451b2d03a6654819501d1173e3d1847f1fa1165e69385cf0bb63fca184c3a718f5066e0cd830881e70aa407944f189e2165a20fc41f1d01375e2408fd09a8719046a14061867601820fec1fd23d1155e8c385568d4b180c3524d4b8026352a2eec5dd1c2119fe107867f19dd375619c820910be3f242e54dcf93d21bfc4f54dc993be27844f789e913ce0a8c26e8dc884e309c43da81a50c8227aa6e4c5fd08c637da2e8d1910d2d09c613885d10f6906660cc859288af021c04584b086270a9422b83129b870a2c5984dc18c420c741a28df3248136e6321863f165d36d62088b209b3b10545904c0381c218fc88e8c029b2f16cc7d24d95a5d2451c16c4371867618841b84ac18c82190c5604d9185460bf2486c0db121a388c3134d8d86360ce41694d8ba47e424467f4d8388fe27926c0c4e11d5d33de7a98cf703c63eca6bdd0dd103d095e18e820f04ad35be0b280a89adb068c8a649f793ee207c4f24d57a15e4a3a6aac5c107de364a6a9c5c90ac60a62079c62101e5352e04f80a11b1a01d43414d458b82309a048c60f012134f61458a408b5b1b2c2d64d058b6e35522a6c34d0a9903ce1a680f305c50af615e8d049a17208c6858cc681d316cc30f84eb01d134ee1519066993307e488691b70b9930fe61f8be6900b28b45158a2f100a326240cc8191c2134d687a8c048b7f0cf42df481990321ed248ec61f0b76247432d833f099934c60d28c809a3f034c02640fb9f7a03ec0ad885e9a2b05d43384483890611a44c84d0d959a116455d487d90fa2be43098b0490fb185430b8bd8809b21f40264d0983a231ac0c64d0782ea2df20bfc1d1032a06640bf4941876a250217cc17505f1340e1f588a4987f156c5f4468b8d1630fa680c6410c86264a091c4cb02464b9267dc0e7179d33e614391bc99ab2ed45e383b5171d322e2d98cd519492ff66458be68fef47fc86b906e85bb188416e91470cb900066ab8d53000107560ea87f717f933d6321863f169506ee80b81bb0cb5336666c89aa99b723cc32e412d825a058c0b2865c99b3266c192898899ab455432c4ccda1464952662c013075f009c1d79326995b32b48c045d18ba23202656c5f31c591a2e2dd861f123a1a2c32d48198c1a184440c4c9989ba1d52646c17313550c4605382190622058c18b4c8b968e07e4523497b993e322c78147cf819e25ea1cbc5f7072d17763e785dc99170f347824c8982ea2672640c5ff227525ee949857b12f5269e0ba89a68b2f0fa42cb4a7394e61fa2544ce251512347a139c2731dc120be1e881fa850717241418ce7105e02a2613cd091b16341c61347fd8ffa05e261ec1fb187a0f346ab8001190204d46e04c819baa0f346eb4c5998b2075c62d416789c6059a10ec21d04a904ee2d88dcb027632a260bc4e90a350af664382bd199d0de660b8fe080cb01941bc4c6b832a1aac26b47b798d61eda63dc8a10ffe108263ccc4106ed31ae9318c0a98cf12e420041099efe042472b4c53998e0f24662452598a614942938fdc98a73dec2918f8498a332a426b85728db31b647308cb903ba3d1a36ccf730db23cb2626cc4d03ba3922626cdf90202397a032d13500c929ce62681dd14e531367cf8d951f6d31166228cca9897111c68d4c459f160f347c74c41814e05ea616c23d250d309e6c58fbe982f47b467d4c0b8902119c4e643978bea0e5a384c7090e6d30267ee8f850a4e3f9a16fd30905bd1b0636081ee809b16a43ff83a709723e8c92a804d00224cc485a4485890a11b44e34c07854a2c244564c018c1a183c5b54bc58c1e2f125fec2810cb52fd68828ac08bbb11d457544338bba10ca5f9c5a9074e4cc40d78010974b43046604ad583424532184c5f11b5e0c2432d4a7399ea33f42be8cd494d713845394a65a0fe31346f649a99f3229aa4d2c325195a04cc8d049878eea14ca4aad2d514c9222e31f888a922318fc2fe916689f30e644884115a4c60452177c1ad0a3504561c5895505de261c56a862d0f4a1c4c3d186a10f361b840b89281022a116a177c95507161844313879b0dc213e4177898512c50bbe4aa84f913520e2c30886270f321bac3cd86e105de266419289a508b50bbe18e838b0c22189c3cd86e10c4a0bbc4aa84f91352116c8f981a10f4a1c4c2978181174913e64aa838b0c22189c3cd86e109f1261691f845a92ff069c8f94955871618fc4aa8bf512fe2ea44a8497f871625545fa862d0f361b845f989830c0e259c8e9897f09720e9c7fc9005130a3fac14f88d712f12fce5f9896697eb0e2c5fe895517ea18b43d287130f461a843cd86e12402277c0b89281022b035408a82b697fb2fd44aa838b13ea294406a81a30ff12fd65fa862505de06040b888e4822b078c08a4bf592aa0e2c5288c7b01aa322c82a8aba97e7137c2cd81a718cd269630891f30cd6075c93c4955934a0e2c4aa4b5b8342) (q (ReplayFast.packedGroup 6 0x2dc30a83230ba11b0e06a8173266d07ae6588b9303d615542b88b990d8635b450f46c399622e4c0f58571173215543648b4f15aa1c3a0f5c6c9169e0ce447481eb10be4d0c7e488ae83d732c45c986c9169e0ce46508b9511d2287c0e2923f0dca1b0c5c2828703d6157c5cc88ef1d220d64457816514fd2e1618d8339058617241ba8a7f0b7220aa4d7c6c9169e32c45c98297194218cc2b88fcd135e237406a8179213a2bb625c80e08d930d446588b93194223a457686c9143e344c5c28175198e2e642b8932317664adc6c1c57126420d2c46e8181039e1fd407986ca998f32c45c98ca1172a33fc3cd86e11b46013418e80d3198d355e30c8571255d344e6588b93085247945cc8d0b8ae24ae2674c2b30bc24812364caed172e1b2458d8ce5851608d2364cce515da2e5c2ce80530d922e140d18daa8d932bb431091b306860d147d282a50c06014c4d780d5099a1b242d7811718a933965768b970b3a32c45c983510c06014c08a8b990ae205d44234cc7a20e2c6a576c5b319622e4c26b81f119422e5447488ef17322bb458d829f19fe2c7c3cd8adb0dea3bac7d24aed99622e4c47488ef1732135c6508b951aee085450f8aed1b162b6a65ac2a50627355c1894cb189ee0102651c4eb1b9646147e74ca191d2240c0204235834608d487c92fe990f32c47a183d11e8d31de0d781ad005d2226173861d05e11f66444831883230c843ec8318819306440644c71a086172262bcc5718de344c0ef8cc698df07a40ee8f9298af3f0c67281e11edd313686a80490a352de602f80830806436a50acb7914f6068c50a4c2782ee211a516ca2d03462a525d3cbe1038a2bf24acc3c7184d0f2e62683cb07b2328a407c3c5160a2b942b08af9076a0c7c1748fdb0ae6203c1248c391f5e3dec86a81dd19e5203e5728af9063e0ba48e38b050ac20ed41e291c71e9e3f6c4078ba71ef5203e0eb85c71f5d13c618e8607014613946bb820f1f2a13c40cf88891bce203c80792e08e3f180c7ff469182d22562204c53d07890ee6348871f08a610241dc8c1295474a340c9482398ee208c55181d71a1611346394aa3996a113463848239046078c0ee8e4a909705740af8e90820f36cc42581071546043463741079096041c62b4c779b0611347268e4718ed313678883d3194123c62e288f0951305e45448c4d0206043c63b81df18e531366268ccb03be33a2544ca890206043c6434195832a1a141294311862204ac9054d839a163d0a699c535116e41ba100c201078d34c63db848f03023c24646c1751919012e02588a69a1b0aa482e4cd78c420cec6ca88f8990345dc4b244f589ea17e263fcf7b08123e0261ad30925ea41ba612c64d049e10025d9d321005e06bc40942ef89d20bba210c5f31e9a1082489c4b7213923d661a8d1a85af068c16b42f98c820be2253c6070c4216cc65285d50cb2364c1a683451226129c266486b896e0fac47a462389c217321c2c6231ff215ac8e3838500aa21aa576c621194a17541a2905090e713948f3485b90b6407c28b420d837221cc1064ae9839e4a340574acf87460eac456458d8aaa16f43118ca90b1a372a531d2d71b8128c622e8a648283416c0a04a2581b62f22511c0db178d285e877912c829f036c51940f781ee053a2c6d1850b1928460d3914a86e30c7c1b84a09834e116a16cc1a7034a27aa0a7c61d0c0a053c16c4a05834a069c4a742018402297a153c029054e0b724ffc11d155903de4ac905701ed03ae152833301d647a24fdc201160127e626688f893eb132c47c46c787361b1a4f1c6430c7e26624d2c59f13491cf62e582548d8f0ed43098f211b8e1cf425d87750d8e19624d2c1a9190123061528345192d229e85a8c66913304cc8964805854e00a4310909900c10346310834501a11b1e2d189448b1711fc2c543e985223f121d0c4b909e20e841f48245080119fe2d98ca508be19622d6c33318fd15960448cd687bb44145044329805a0f7216dc59f1a6108a62b2822884e30c7410782db012a13c404288890dde067a114c229022a189427b8271230e0ca418e867f05a20d242d64329845204541058b8b088e0ca4314879b0f461e9437086f50eba1c4c36388051c66269424187a0900b08a408a820b1716111c31487a50e261e8c3ae90030f411b1e114811504162e2c22386290f361d2c370897f1a1a2b3a194c229022a082c5c58447065218a43d187a50eba1c4c93487a0865329e453186ff14ed09c6114811504162e2c13883290d8e18a2194c229022a13dc020832908fe1e9438987a30eba08a408a820b0f4217fc4fa8a13142e284414e84dd1a850ca63d287130f461d744f18d830f4109c6114811504162e2c2cf8899118209c2105d1870b66082c8f385f30bda0ca465246c7900a49b223cc6250ae508a62b2847924da229c11445d38ba61b1a453c59b0c7e1ed2402c60f0c2220144fd470f986e375454644798452166c73842298e1e182411484788e1f11e42a388a70e1e1e6a453cbb30c591c3e23c870f0a8e376a387c4790a8e116a23cc4790e1e229c44c89ff034e4532453d0610012155c2d985ef0bda182c2c888bd22fe12ec1f788a108ba4132402c1a90b3e229a387c47920c2116c10585571a66182c93486270f3647e44f089eb023a373a23cc479100a363438748059b1a) (ReplayFast.packedGroup 6 0x42940774035806a0fec7bc437d818e3df41bf80dd1be200fc1ce87170e2a0f8424981331fe23ac201ac0c71efa020c0878f7f000e3ddc0a4826f006a0dee0a28cc0806b01641eb80b1214a00d2003c10f1efe031c7be80dd1be2080c7bc803f085a0dfc0038cc107ae347401a400781ba37c47c080071f0a2fb4088400781ba080c7c0816b0f7205bc00384c7010e02144294007818e3df47b3857d1ef23db486a8f271e56001c367414582860dea087c1451f02043c06e8df10406202409c837ba18235e2101c0dd040637c20a2cf8101ba37c40a2820387f604420a2c14502b702b40588ba51af105160638f7d021e3dec20183811ef2080c06e8df100be020c0a2913704b6088c042815a844703740888df084071c6406e8df1007e07a6658839e82ab055446a415b815205560b28ab6821f037481883c502b612dc52f92bf090d031e06e8df1018e3ba41f9811081ff043c0a340c781fe03746f88b0500fa03746f88039018e395c05c92e31f020554415825b230a3dec63f84530e4602ac03c8cc082f7304c229869b0e520eda063c0c7228105b68b5807082b724dc1e2414381ba292a088c1391af1043e2298a82821703746f8815f02ca2adc7744035806a03ba084c0491ef104167c282631ed904065b5855b16d1037606e80e081ff0fcc6bc40dd81ba03fc7bd83c1184222842f785f7072103fe06e841f1efe04047bc8ecd01fd04061d380dd1efe012466083d100810376214803921c610f46608f79006a03740808f7b10120df438e867b120201c46bc80b304063db2080c9fb206103767bc90e319823ba406e83d910123e0c247856f078903fe8188f7b079207ac226844b1cae40e47c040dd816200d401c80710cea1c641be839d1ef60dec818403981fe3ba403c8cc1020a01e466080ff1dd205ec0ad8e57020237c40ae8181188204246bc8c21022205b43798c111eda03743ca803904463c9c8178f6681bb03fc774817b02ba3ddc610818100f233040ad8e57020237c40b686f31eda09848108f81028604246bc80ab00b201f433e872d03d210347c185c11f09031607080dd018a1102084c0ff1dd205ec8608cc100b20fec7bc80ff1dd2050c0ac815f02ba056c7588f811eee395c03f81011be2080c7b683f3016609847be837f080a45942c741059efe0424087913f1be103fe0828cc10216395c07f90e31be1042e6b4810b028f3ac40998df0821704143c38cc0820b01a40b78105021635e46b48146821701a40b7810b1be23a1c0824b05826e3ac255bc1331d6100361eb83db07a23de47c1800d1ef51cce8af8732828f04d47584145828a051c7588a839ad2395a525c1391be1288e30c91ff22aa196a4edd09b0d52109a4d3c6f720b248fa4a5c61b0c6d0f0e1e189ad01aa2a0a49dcdeb18d207646fd488382e6269a300c6870ba7462c59345ad822a2e0c583832516950cde30085d30b5a2d2419b870d841e175219bc94b156e288c19b8b8102ea174c30085ad16920c7449d81a1035e0adc37386e10d6a1c347ea8ded06b60d5c0468117050e0c8c12a9173110642bc174823f1be243540ee8c5e9277252c55b8a23066e2e040ba85d3178e16b45a4831d175611cc49d87410ec21f2c21884d317c2103c25d84b7236124ee0ba87130d6e0d6c67c8fd48c032f944a58bc70ba60cdc5c085ad16922adc511860117d22304582881f1c0a1b9c14386b51b6e02347ea46019296288c19b8b8102ea2f1c30085d30b5a2d2431f859b177e4a2449d8323160a045c8b9494b8ba616b482a8b488ba70cdc5c08a4b0516174c94089da8ba7292c55b81a30e1a1b8459682b68b5b2adc58d8baa8aff107443543378ba62d242bf833512960cdc054457f8afe16b405b4b4f896e36ea2e9c57f063e174c6d18bc68ba72adc06d87c717b115fe2e99061169216b45828b4f17ca15fc5f0811d17562f642338d6a969f174c83083a71b462d3c72890a9003a170426b8aab208d2d3e5a7808d0ba60e9c6a48c66969f2adc2d68b050282276a2bfca4b0b3e12e42bf820b17d1050606a907702e60502596c0d513b510ce39f84328ba72f642d68b05156e2f1c71789da8aff292c0fc8ab7053a107426f92dd0afe1bdc3bd85d31a7516b655b8bab0b5a2d2458dcd2d13b5172e751834b033623e460281bb05c605a40c785cb151916b63108dcd066642bc2d64a1788d6285a06cc0d91cd12b6e4de8229195d2b565c380db150d2a1606d8af09047208c36c4a1f88de42324d7c0171b61000e2488002829f053c4f9470fa48e139438785910b824bda387c31b165916b638785ac91d3069c18847358622320c0d389f28623320c523402d805600b418840078e6a001a3d7c64722021ed212bc4e504ae0072147c29d038a0a3c91f46c981b211dc67086e10e7233a20f5ca850d922d3c0f58adb18fa168c19d862119422e5431d8b9709c223a408887af143e174458d48e98d922d3c6588b9303d62b6c3198b99017e32845ca860d0c762e5c27088f9097631f42d1833b0c421c3c58d85d1143e217c0b7926320951c3e18d8cb48ba3167471541eb83d62e642e88a1f1942362c5ca41eb99622e4c2e88a1f03d62c6c15c8ca1172a23a447785710b4616cc2dc88b720122e5c0e284e103f208d446e853103d232f22e8c6c9169e26bc5cc81eb16360ae46508b950716)))) (q (q (ReplayFast.packedGroup 6 0x35452a403b823a41fc0ba8781097e13041ab835b064e08bc01d40b982ea399431683231a4a1e8a003c7c5000e017c2db8973017225b42b085a3069617040548e95069a11748d6896f09760ed46ac40b9800e18843e2834b0cfe116c02f85b712e613842d1897712da12944b7400781721f1407a8977045225c4481800712e6259c17681c5001a074c29a8c78800f1f1407a8977045225c4481897312ce03bc17581150b6620741e38c6b038a001a07ac0b90f8a2b8c07a896d12e6259c7e68079038a15847ba8ccf12de0f141da8c6e81eb259c3e28ae312e634cc0e2800d05ce170406ec8bd20dd02e63e280dd0b8602e44b380f515c641bc4b98d33038a00341b182e681eb02e44b387c512ee08a44b889030d0a0bb44b980ed838a003205cc0dd0b86155414380b918fa3e944bb896b064649a43d840dd81da02e406e897681df08a408a89710b560fbc85440ed92ce1f1455889731f9a071400688f105d903763e28ab112e6183431080bf0752116c27086290f361e943bc871301ba0a5c47c8c7d129e22bc2d1859d068616040fc896881bb480c4b540b98f8a23c205ac4e30a2e0f0456f40b39832211a058c0b1076a26e40b88b58816327340b88b6e81574c4c3f7409ba69233f204ccfcd1e5d01c6803868504a1017e1a588551f49016e1a5867e80b30a5c18f833b11f218841a5863b10be057c2e5873c80873c6c479929b095d00fe5718d32807b0f5c80f8f408073257c0d18970806b074c30f8ee080670f1c9a792a48057379470381e318bd006619b868903fe385a007c83118110036007800720620e3c1e2800d1ef201e466080dd07b20f5c7c18f7f00ee0162007c0072062006406e8df100f2330401c8c21001e4c0c48080b31af23db41fe80f4801f031c7be800d1ef20dfc06e8df100f2330401986750e3207a2006c3c1000f001c77490291ef6001c7748e57001a114c8108f80801b00340638f7d1ef6003c349872f1886124c0158f81092a3ac40038ee902b240f4095402b9ef6031c7be83810806395c01f83bf001e1a4c39783e309c2310c24986990e0a00340038ee902be00d446a8f6700b6195c7bb803d1d6204ac697801500560c6c0cf403d86a2168c0638f7d01ba37c460f8c23092e462409b8615057635e434080430f5642d201acf7b018e3df41c084031cae00fc1df800f0d261cbc1f184e118861a64382800d01ba37c405c805f0106307c6118f850fd2169c295857721aa3c9c01e8663031200d48b68eb080b7001c8908ee8806b017c0638f7d010603746f880b9070200f43318183000e3ba40af84030e5e0f8c2ba8c43092600d47bb815302fa0d4419782f3207a04c201ac30d2615003e0638f7d1ef6395c1c08403001a03746f880b900be001c77480830072304c07692311f023ac47bb90d51e4e00f401a83e30e62003c0c3884f1ecd00d604384f3018e30842ba8034807f03746f880b9018e3df41c084030072308439087250e5e15041f18c1301da48c42ba8f811d623ddc04384f3006b1fa41f2830d0caa34d2006ce571ef6031c7be80dd1be200e4660803300b6003401a87de801b016c01f8cc11cae031c7be8f7b08060f4c7c180dd1be202e40038ee9018e3df4041803918420fec1fc800d1af202ac3918d2102a63ac47bb87d51cdd016e01f8cc11cae031c7be8f7b0806001c77484531f02016c1da83d3205a3e0c24985c1001a310c3998f8480b73dec0038ee9018e3df401c902d09260fec6218d790e6219dc480403f81ba37c466080331cae02e40638f7d1ef60e0420180071dd200e47bc880902f63e04816849318861cc438d81e8806b1c9439485410cf60264988400781ba37c40888203006a3dec00390c1101100d602d8070800f00d4003814b018e3df40ad8b7921b200fc3ef405b818e3084818838f003200ac1fe805a80e303740a3405b8d1e235c85a40598ade121a01ac059006a330401f8d651ef500fe00380dd01fd00d61018f79007e0f6401a403f840602d406e8f79000e00fc7bd90311602122201fc03901ba37c401f809b00e219cc0638f7d080a0ec416583b91cae016c7b685c50a4a00d202cc09b01ba37c41018f79007e031c7be803900b2395c0588cc101de3dec404816c81df096c81883c503d6009c1ec8e6b1f063ddc29e826f1f0902d600384cf1efd02c602c8e5700b63db40588f6704d217147c240b180b2395c02d8f6d01ba37c409c82411af1016e130825d04c63ddc7b38f850112339a02cc0dd1be24cfc1bd85410cf2026c1018f790072453c01acf83001b171c2e08104800f031c7be800708063dec00683c11ef1003608780c71efa001c2018f7b080e3e140068f7f01ba37c40a28cc1006603bc33a8719085a0dfc1ce400d9efe0f047bc83d500b1001e01a8f85021e3dfc003800d1982042401a8f85021e3dfc00383c907aa3dec02cc4091f05001e01a8f85000e3ddc0a4810f1efe3e040638f7d010603746f8805b198200cc058805904ce042c46a405b806a3e140038f771f0203746f880b500b6050c0aa826680b7043c7bf80dd1be2016c02f8e571ef60f047bc842d06f902d605a822282873e0401a8f85000e3ddc0a480c71efa020c06e8df12212199c0a18d79010a010c09990b51d62087c0b280a904ee1a9c7b642238b8a3db202cc059073d00d601a8222873f) (ReplayFast.packedGroup 6 0xbc464481810f6e2392186c5fd23ca222c4d6879f12ad0c1e23086c6860b1e6c37082b701a60e9c2f143038b6647fc30c8ca502d6082c266430189ca24220fcc3cb03f10bae69c8e3285bf17a419542678b62099a0cacc3903290b4600787da845f1ffc11742cb888e21f20dec1bd1a5d0b2630f8d048507118c35e422d871630fa033c0db08260474664806710ed08ae115822d246d09f606a9110812711ac30184bd19c24a5404986e1045a4412104c5fd0f5d019614b833323d237348e78209105500ae0158d7280174d0c0328297226a0c7c30389271b462ecc33482ed01c24274854851707fa17cc2fa85ed04aa0a0c13e812100150aee0d08e9a850b0b941b8428189d616c48f38b8a803f0b4400f427787de0072139c45b0c7e459a137c5a300bd09a619d8d1884cf13ac2b78d5284c7181c2d981c18382364a07bc34b0c32181419d863b13ea03da130c0ed066d0976303903684b72e248db93188483249c5d9416785e2059a117c4b917e5088e0d3828b0e061b0205ac56d01690846370897e84070bc416f41ff8e563c620fccf191e2a0f3465541e9834e2f720d8c29f158d042e0858a00833f4a649484191813e27e426a418fa3660d0c457865a8313069c4eb41878c06001a0c1ce6d1c2905ee00783ec82db40941b28e9082b711740aac8b51aa20e9c28884491cf203120a9cda3097231d45f9414b8b62328a0a4c8af0996245a0a3c56d1295034617880d0828b18ec1144143a1ee3ef41ba4135a36604548e883390b86197a093cbad076a2f6a092c3c30d120ed48a9410f935a24344b640ffa62e146206fc515072e31da063c8e3263d02c65738a91247e28a2051ca8514c101ce27085d080db183c6d0402b98e2135a00fd31b10e1005e2928d7c801f028c25b800f036636ec105801701be23fc25683031271005e00780a3096e06cc00f80170c0e304402a81b1004a082c53788af015223bc1a5811505d234c200fc4b7001e028c0d98dbb0c0e3044105909b011621741c9801f0a2215ac2b8802b054a18842fc402b822a30e4174833700da0714063401f803e050c0c8401f831e041200bd0b70801003e10584b7002e181c60880a3003e003c09391c7022a021c4098571066e0ba403681c5001a0744039802a80db045456b8b0714c22804301828b02ea222c91c402b85d21a140e884e91c2a36fc657802a801f12dc00b86071822007c08a91c711fe02c41748337001e043c2f985ed09ce01b43f883c701fe0032087d1c7096e181c608811501620cdc17485190a360e8c1d583c70b8203fc006900703a614d405087d881ff0764710400f802e007c25b8607182223fc05882e901fe448400740ffa38e12dc3038c11022a02c419b841d074e385403c8687230a305c03681d1013502c62b8842f0a3a17cc035c3ef0d0d003e25b88ff002e181c608801f05d201ac0588017096e181c608801f05d2003c62640b1993e324409a8c46801f471c25b8905078e181c6088115066e17cc2f6806d0fe2003400785c724ee121c676406b802e471c25b860718220454035833680db195c62a406b8146005c04b8c9f096e181c60891c7078a02c4679402fa4320bc200fc06d096e005c3038c11003e4c9c28d851d06823074035401f854a12dc00b8dbb07de0e8c1d5801f1c5a1a1c183812724be00ba00fc4b7002e36ec1f783a3075603fc05185ef0be612a41a1801f09920d2c10c40ff88ae471425884ad005e0c1c8c5406d802e471c85784c9024a021c022c34b0151005e25b801700da051408783e701be217407f8c11008a052c0a380df0726054c89083f30291054e07f81530be2186c29a831882a73b8413987f1050215bc2e4414b808a12dc00b806d021e037c1f3885d01fe304405181450296045401f87348297005c036810f01be0f9c42e8145028f0d0481a4045808a005c036810f01be0f9c42e81450152051c2e085c7068e0a120a4c2e91d563b720a3c143063217c496941438cae131c2e44131a5060c62022c01700da043c25b80df07ce217407f816b206a0e4c05383190be23b8415585f501460514608931302be0fcc17380c70262214c0a1804525b504c676e81d71df5043e00b8145096e04c40538125021e117c2584145896e0442098c0a914a602a400b806d014604c201cca050071050e0ba8a1482630d2c96985f10a7618646cd82e90b7a045439a8f5480db12dc1f58cad00da165409282c88223004c6d683ae821f049490384b2821706945814109883e141a07fc64b0bd60c5a00bc10b060a192c07f83eb01be042400b83eb07260fbc25b84411c9e4d342b7862f09e9005e085831b0602192c07f83eb01be0e4c08480a30cc2043c053816902be4c4c10c90f5002e01d4098857309de0442098c61d0c5e18c48e187ce821f0424087853b25a504461748cde821712dc07f83eb0146042c32785eb2416084406f8d87021f0224054410b8956037a084c0a301fe0fac0828211011226cc06f41058432494c75640ff896e03fc327830709620c0408284cb11a9041634385ef0cb503fe2f484b7096617942f5864b0112493c05440a3814612dc18e864f1b7646a449480ff041202a207fc5eb063a1bbc6e940a381460c7425b84ab0c9e0c742f58d8722a21ee418b40a3896e115c05180df096e0c748f784ac81eb3ef466d40ef81ae)) (q (ReplayFast.packedGroup 6 0x49dc6f4408f8092359a02bcff71f1e0784687403982e600e2019c079211603e44798033000e015c810810680af2bb40628033000e422c07c808f01f606cc479902100ad03ee0aa80e081f303e425b90ff204a0d7474840f9818a4094019800708d6023c84580f9221e03844d787891aa2438c02b836f1882073436c405788d6015c63181731c8903e60628033000e11ac07c90c102da1864926812d037d03e68128033000e03e48768e90811f00cc845909d0972023c03c80fb01c2001c07cc16d020d023e812909d0972038418f8033000e422c4799021020e0cbc1b18108806700cc081808f018a422c8e180f9021a41a409b8de90d120f0c1da83c51eb904de0d1883b1c1e078c0eb8c6517e237e2086ce95204a0d8c7c840f9a04a422c302909b03661aa486a814701f204341b78695020e026c2b883f912b1043684d81b3028e0f1c8458c3921aa1aa407c8571026d00ce081808f21160c7c01990d5021a18dc150861b078e30e414b8143026f315c0bc8a89024904362b88033011e43541949031065246d48c980411a8a0372019c03321822a32084cf911d2900ce18f91991226040c047803320420a5c45e83748067409401981471d1618c40629025211603d474883c51a660d8c4114033818a409484586050212186407a924d1d2224741b18d330066208a084c619204a422c31b85551d2247fc1b186ab03ba26f40778d612239040e070808f811e26bc081830900a23542081c08f0f4e40944d780c52116443c25c834f083e418423281030bde18dc81890690b8e07444114103a04a12e41a780c52116443c30288a10212030c0818695104641a40e841038c0a407c30d85390c6d023e83084b90892110c9258555213a0e9c1cc80c52116409494d840f1cce0d3c6d1836b020e02cc6808039220a1b9436f876920d6040c0478459139d023e352808f20d22582081c983011e2542062d069018903be07791da818b0f148458103130203140e28d3303d6043403c832c821b040c003908b1302043471986e50ed203140e283990a12271c699804903d604dc09c8c5b07a237d209cc0e1087e056a09bcdf9074e0382086c0c52116040c4c081c5000e034c06d89bb060a04346b383fb068235fc09c81371dde3adc0ac81fe8683401c61c8685032a35d44ad4305878e407c222410da04a040c069800701b626ec733810d06ca40b4748410d83d6034c00380db137601e4182810d07f6359a182c0d3000e036c4dd81ff02c705940b18e90821b034c4178c3a820707ac062908b00de0d041b881c500f2034c845810303a2074c01480f90609040e665810d0206326c87b8c7286e3035452b434183d601bc0629025211601e41a089af03a20dc40e28a57090205cc1008ca70d3a0dbc3708ef70db10dc60f5848119950d06037848118c90c166208106840305cc69540c5a04a422c57b81eb139201bc1a08aa120ee1b943b480d50c0a12e4100834f06e2443c1bd80c500a2354484e83050c9e227c3c2437b89722a844e480d507320e9c5e885670a1a427451c437189722a846b38c6518c20e641d383cf213a2f448ea8a38869f0124871844886832a844e480d503d603845d8847b00f23192182c1a706090cbe86090d504b10cb66228c5307ae0f447c4432b87f243fa06bc0d7000d0c9e2b985b118a10c5e18f8180860b068c51b418f868a0b3c0c741e58c420c749218345248246cc0b288d50cb5077e4fd8ccc83bb317462c81e303ba37820edc1df03b63b9c0f28ef283b7076c0eb8f0083bf3b6c76c81df1dc9079e30c847083b3079c0ed81d919b9079e7b581e719790c0e1ff864e81b30e6c06c42a1924e0ca20ffce1f1dfd06ae26e89a4817b18dc444863c816b226444840b38356262c0ba81810fa6024405e8999016a02cc4ca8a11000d02ce4f18ae311de15c42dc892720122374059809b078e3be4655857903fe0fbc78e41ab8fa602445718997017a266427080b5000e28444ca88ef0b460c5a05ec303012102d604d80b50ac2265a05ac0bd132a0eb404d80bd132a02442b09219016a265a05ec567013502464cd8007064e26440488995000e123c4cd8d5103420c1436640919336001c241848f04522644366879b064e1f443e680911326399c06981a71b79024605f82b90d9a1e6c3a586e1093212f437f834f082a11540488381217a02f43498133056e0a840d58662864f2644307898f26020cb218bc63312f2265c04d800b0ac214c44a9430d89ba25fc0d3855b2345081600784b913f601341d38ccc830f0314224413b81b6043e0d382b7040a10cc373409b82760c344dc80bf030e26dc02084e50136385493b810e8137435418b830d05e226e405f899d0082061c4db87dd0b6617544818fa51b2642bc4da8323071a003404d860d03ba19aa18bc13b030e18ec4db413b861a01040c389b712fa0bb409d856b18d603b44da413b861a0bb44be89b9030e26dc02084e51ae6158c09d8ce30f7a26d2186c187136e01042b88358830f061c2d1830d0fba23bc020418780820c343ee8903030e255c00585711f8e0b9c1208c891b05002e2b88f9b0015061e1868619030e1f7448189b509c215c42ba821f062e267400385d1131a2e1492683a514fd0c5e1a8859d061a15c40298c89108d0c3600389b907161f740208903136a1834314879b061a) (q (ReplayFast.packedGroup 6 0x33fc2c1402d81ce1e6c01680650dea01fc2a1813d0ef21b4c03e808117ee04142cf891880ff1de437a86af01062fdc06b807f00fa051422d8821120d020e0078082827b418404140658f361de43a586f501ae01940418bf7028a04fa041c8511a2222aa032c0d700fe020c18d806517ee051449586bb1b46241a032c31b00fe020c49286bb1b4623f2016c13d00ca003c18d8da30f3600b43a586e10d5e05e40c1918f0c0e30440cfc3fd1519060e03f807d104221d20b6c3b302f500b606b86250636020c04083391b1a29fc9318da3090e00b467789751f5100b618d86071822363453f800f010601f41878aab005a1dfc0bd818280cb0ccc8f48dcd054a1c3c18d860701ae1894041807d18220194330816d001e368c7f8802d05c605ec2f691c30922146c0c1c3ff1b3105b66e68c2d02da303a09ec79b030604f402c88330dc21abc03f807d101a07240d182b701a616a40cf41c9901a1d2c37086d300fe020c03e8081034208e4158859d0bc222cc24f92f907d622a209ec79b0dea3444357807f00fa04dc09e419f904222720c1c6f50dc201fc0408183033e34446c8882c833f2034419923f10cd060e30387790dea01fc041808104ba060c2f984db0bda139469a813f0b0e168c32c87fb11d60fdc75d417980fe020c0bc41838dea01fc0408183105a364441941838dea344437086af00fe01f443391f31042068470a889c82f3210c35d884c827f116c68888b2820b035c0a2882481ef498c31640e780fe020441c80e7020a090c44a80f718f6236a07bc0f71022020441c807f020a090c44a800f119a190406b80e7017e167410440f79072020403f81050486225400788cd01ee41544614105834220e408281a711a1041641c80d723ca230c3128947074e16a43eb818113f622fc1e390e302e603ae178897a81cf20e406b8229022a21b446884e5117e479423f81831185035e06b80e70fae03ac06a883881d7039c06b87d700fe01f409f86b10d3e080445f40e781ce03ac40380eb01ce1e0c0ba86b10d3e1efc06a8d2b102903ae0cf81a102f2039c04080eb0ae23a248e3842f0a3a13a40248105123e0762075c19f034601f4075858304762142075c0e702f2035c133845b10a20a2c075419f851601f404082331d1a1b5a0a0c4bd0932105430983b508ce48ca073c0e701ae01f40cf81c9119a1e0c35690e71a2222a40f2888102821fb20e4c0d700fe01f40e488c9097a10546a781730fad07260bc807f01061e0c0ba86ad0d6a41ac38892a70939067e03f808300fa213441c884902ea105438040f780fe020c03e80f681cf039c0cf817901ae20cc41c831d0f0605d470d86b510861c4435981c881cf067c06b807f00fa039c0eb8895063a386c461882101b62caa0ebc17901ce067c30280d700fe020c3c181750d621adc35a90590ec21c44719881f06ae034c1918e91097641fc22e8e67113a235c25184a122423a82073c1790c32067c30280d701ce12d446b88a3112a1e0c35780b308d63382073c19f01ae075c44a889d0f06036c358873b01ce228a0ebc1790c0a035c18e88d7036e21b443a878301b61ac439d80e710f506de92184a32365067e0cf807f01021e0c35690e71a220bec19181b683931e0c35b87611d2212ec8438848836f05e43c186b70ec23a4425d884920fe11ac003419f81ae01fc41c8d110df61ad413e87d682f3035c46f807f0f061ab48358179036e24ba0bcc0d711be1e0c35690e7033e05e20dbd12d1241069630e8cb481ef1aec3a4882081d7167403e8081034a2fdc368823681af03dc06b80eb1001067e688886081d705cc07b80d7125e020c0e4892081af01fc07580d7033e06dc3f087e7225a1d4437e8d1120c21f420dbc19f010601fc0db849d0976126403e88f903ad06de03f87510d6e09f20cfc07f0106001c424883f082a12f4896819f0e9a20b43a282e5143e4afc2c140d78066117468b80d70066117406d8d1681d7243c3f6884d00fe03ac0db88a881d721343f680eb022622020ebc14110f507362e1837682f3003c45c40f780fe01f407b886102f222e468886f90df61b5435a8821027e242c0698e4f039a182425a9037104d073603e8081156a0e9c49f417986362484430807f00fa386c48580db222a208207bc17900fe01f4040800702e604f435690e7039a20cc17e82fb05460a6c191882d04d241bc7cd82e50a7e18cc07b41cd8c320c6c075924d1c3620b425d8843189e21220bcc61900fe020c0bc821f039a075c0ee80e103c203ac92691f101de128c2508dc483c302044338a6705ca335c6a68e0083bb181420e84b51822219c63e8f9b05ca335c402853f25e9075e0bc81cd00fe01f40408d110df21bec36a86b5156a09f43f986330f91073603e8141039a1f444d38d10839b186403f8083063649348f88e1b0946128407087e101b637120bcc07f02f212d484e91f10f7e20340dbc94904f905e603f807d036e04fc0bc86b0836f035406d87e082f31cec82c803308ba01ec71982b30bc210c443a8285102d05b619a8c41239d056e25b903682b3001c88380b2828f27fc538414381da224a09cc2ff036d04de0b98006821b2e8404d8a8f0d862c92084ccaf1ba1005600a802922b1041e0e790cb182d040e43c80b914f903e607c8bbc81f713742ad82da81f311dc4e840c5995e) (ReplayFast.packedGroup 6 0x2d9a0f3c9a3138a0a2c1da8f4281b3026c0c4800103ce0b64034808f078a13dc0d980210f5207ec06c8f5c83f7000427b81e703660b643d4809b031201a404783c5004218d47a780d9876a0a2c5b3408f83ce0004047895d0c6a000416c84f70366026c03780791965023e000921b05b213dc0d9809b12ba01bc06c8cb91456438c04741e786b2026c03485590312008400082d903ce1db437481fb056e03544d141fb80020b6404d80690ab2062427b81b31e920f147af83b5051628d2034c189155207ec0108001013613dc5b98a3d035206cc111828b00d23d2479e86350f5200f464341fb8ace026a0c4c189099a30320c4c18903930eec60641898136159c00082d9014e008430c8189069a0d2464581e70ec61db437586e9039229645548a791b5229a20c4c09b0ace000416c84f70366212c010906f078a17047728f491ebe3d6c1a98b73076a2d9a010c001013613dc01981b305b200842b38189013e212c19f88f106ee18d417280791f9a38dc7a44189800227e40c441e792662f7c6368a3e83131d6474e841880431bc411992be8003000489a80dd0b7202a4008c84b067e217a000c6190476079c00085b3194a05ac8ff400180020fec04d823b15c600841e2800120c6093c12384b9012a079c0b1884b0c3213dc30290c10ace179c03b8011231600fc02f85c11bb207e409b81a703120f347af4021800208ec571861909ee181401086652545008611d81e702c6212c571809b0042159c04d839b08e637640fd8175027629e20fdcf030c6a3c4a010c2430135000611d81e702c6212c571809b09ee07ec010823f00020e6c121ca9317762ee42ac8a10847f008411f92550c9a23c41f482588043008463341fb865608ec0f38619063a04b44258ae3106e026c30c85ff03f6166c27c85550ab218dc71c8b7283f7026c80f8b7517be2f3418383b502ea119c5dd81fb087a3c5a11dc4f7010a022c00d9187235224b432684f90801079e054861925a60d2c0f342398c3216dc2b784ec846f171c129423385ca0cfc19e8339044b1354054420985ca0cec0c1418980f232ea04dc189013601020ffcfc923a1075e42c8b768137075c0298ba1150e2d442b883590c062e7c80a809b136205dc423859d1442368c4df83a71849026e5438619170e1b2404d41e38b3a0a7c64c41dd8b7207720f0d321201236bc0eec2930b9107665568337179e2d045de8dfd0c26036c590873719f5075e30388ed17422a1c481861911de2e742d185b300162e7c5108073163a0ce418d8a7f037a49320c4c62503ae01044768a8712062e74306818919fe1e64375842b15ba0a740e28d970581062602088ed12062e743068a870c0e28840c485550c521e6c0d186e1229a441456e81fd163906260208a8703b226fc0c441d9950e01044768903173a183430381a103b22b7405f863b03fa06620ecc29d0706026a015c5b30055075e02081d903ae23b45438b1d12060a7c8f28b9d170e18342af8e77045d07660ec831d1b46062454341d98082075e4768a2116a2240c5ce860d0716370a0e4d1f317e9067e8f28bba833318a43cd86e10332347c15b41998c521e6c370910523ca2ca20c4cb8715aa478a0c1c6190cba0a9c61a8d9482f3159c508414d9f8a18240a6415583e61a341128f3c827f116c0d38be681e304ac078813e828b132c14a413f8bca41e209ec337174e12f407541098f860ada075c0ed15f1032e7f285271fb1031630e8345236631ec1a192ba8107020c4d581090972182481b8965018a2774003880320c202cc09e89d71902032c4998555156203ac19b413d8972123c0aa4109818a277408489650b3a001c657863f0c064832084c007195e270c06289dd0c7e020c4d58603063e04240d082b70dce1ba439f86470b36275c303864f24ee12dc3e589d08213001c65780c513ba18fc301810913ae166c32386e9241d042604189ab063e067c6dd40eb8ab2026a062c007018a062406281a1003a35546b940c5810626ac00380c50122003c31d906113a226244e191f30dce1cfc93b8caf0f9503160758965000e0bcc88286e50ed2042425b83eb1b960cdc63689d71ca236ec45283a701c212440624109810626ac31d8b8b02fe2624176826081d7020c2a389aa81af0bb407690af03320742041c0070c06035c4ee80eb13ae166c04189d10f6e0be44e64105834e1c7a075c0d706a23234040835103020e9c02689fb1e76438c04d83c701d5039e2ad8e5881af035c2d9808313a202cc08e800706a2200c02f8cd9191a0afa06bc0d7138612e4304808313a21904003860311ae259407389d71902167c36e86470dd247d42c6898881cf27ec1a884e5074e3cec70a83c7013643540c08c8d01d5035e73d800701b6020c4e882eb0f9626243a082a50e261ba415b81a104be068c4b2408381ae020a040c2f10101035e06b89d701ce10742478e5a81cf001c4e18caf0f8e273206bc00701ae003c0598643053e3a0c069907b0b36082c4ee40d7800e0d444e19277091606040708e9e8107003c048408181c20604646810880ff3104170407d9cba3f5a016c0d7005a0e2c03e87b30c5901f693180d680f7498c05c40658aba0102016c07b01ae00b43088064805b00b406b838b0c5101ee06b80bf005a039c6149263122a160a032c02d01ae01ec11488851206))))) (q (q (q (ReplayFast.packedGroup 6 0xba4457808101c2000c00c811501ae03ba134c4cb2359099e2e385c10aca017a131c337038a05d456b42618b8622c201dc03b0f75091e23f84731779090e3038fa0843b181c0ad81890c0e40dc14b831f226a151c1fc80a907fa0bbc0ff821c8447116c4f7859d08b618fc1c581a5a4c638420c1c621017e02e20bbc0790fe9054e0d080f502a62b1488286e90f4a1b340bb415381ea06840a981779aae0cda0a9d1f30dd21e9436640f59542054c5d880f508ee272207ac22302a62ec406d80f5096e2f2c65f82eb166e079457b40f582ee2f4411181531762036c07a8b6b0c0e235c59b9107197e1b9c5e586b50e7e1d74218840f14c9054e07a8b6b02ee2f44111891b2662108425c8e5b08ba060c37487a5034a2cdc0a989bf139215540b8826d0c5a36ec1438337062e01e461a840a82a7060c37487a50dce1d7435a817717a2088c48d93310842396c22e84b90c0e458412185550a2218b419b862f02a5090e25c822302ee2f441d3891b2662108472d845d045e034c07a8b6b14ca15120d2d0550445060e111817717a208bc06984b90c0e441c46b8b3682ef090c0bb833701d61e6c3708aa1044639c46d3859b166e23045eb417784862724111817703062cdc18e83450349060e5508d2d03d505de4e480f516d605dc55081a70486088c6e08183166e0c8c973424384520cdc30280f516d62a8457b829d044605d412384b911ae2cdc19281a70dc5088e1218bd114722a8407a8b6b04c2088c0f5806f139109861218bd10ace07aa121ca39031a090c19b425f891200ca104c17320ee375c37340f581ea0822119c0db05d507b643781ec84130cdc1048bd10466097c57b82cb15422fac37487a50b1618aa12fc20917a2096621580448487090c5504233954208cc19b4209866e2a8411480eb0f361d9405f81a7126618ec5eb40f5939207ac12c8bd10c3200cc550891b0ace01bc1048af71a6603d412f8b3716460ce431a80790579097e69689c884b3082400542479762091c30c86c91391091e8f28336848708cc10f804a846747945d842118c821e420f1c21116be342c0f18acb04222d7c1198b6116ca0ba408a8d0901d9078e1088b5f008a29d40f281e2847f166c57a4211847e090c565822916ca08cc5b08a7504222d32121c23316c213741218b630b36091c8198b64848f090c5b1859b04662d8453a80e70eda1ba48828b0b048e0c74152861d0466298c1a28312848f29d41198b6104862d8c2ad8a0e848731ec53a81e383c6267a11fc1a714e908ce4628a7512061bc45af8233068a2c2c11f8b6501d61e6c3708da6847f23145714233918a240c5af822915c62d92108c4dd0ac2185410886ed0ee241d48ec905283c72c2c6968b4c831b15c4030400b8ae23f1c030800b05cd046e14e84e10236078c2098b40811f2e44528406180964ae402bc04b1e1e08cc030818d03de011442d81eb24ee121c02b808f05da3f82047c05307160cdc5478a2715ca149c29085230346023a119c1ef008a012c95c9277090e0bb47f0838b0ac20cda0c8c0a9115e172413a865a831f0714047c613053a47cc37286df0eea1bac26140618092145c2f686070a3a145c2f98844808b01140259218808b08cc047818f0696012c93b8385008a02a401280232336073c030931f0db1011687d808f0089063e2fa8c4d0c0e0e14310834b0bee02bc047818f009649dc02280870116466c34386d903224c7a047c08f069a17047d2408f8c4206343e0808f04770d344a191ac811f01140c680130046466c03a808f0a31063e310807d031d06360c681ef123d08ce0258486811f17d4030808e83df14dc481416b8b8a196c32c816b04ea223422f40178c3e186419b862105d230e400b800d0ca204f4065404b874e012a07bc65b0cde03da025c04b1d9a07bc0fdc571091d07be303804b1c9e1074484851d0bda0144922404b80fa39d4026804b18cd03de2e1837480fb01f41d3807d0baa139460a851b227201441ca80f704f2084c2f7867e80fb4d1413b889703de16cc2ea84e500fa36340fd851b205e21cc55541fb87de4d120f7cc150b6623bc243407d894e30542d988ef05d217544819007001a4d141c681ef066e49dc03e41ef982a16cc47792770baa305448184a7200e4d141c685b30c4a0ba40068fd71fc614b400c41e7945228bc50e8b5314550626053833d0b72223a07bc5d504c640bc555832081d702fc07b402d805a44da06ccceb010502de7e98b5d1fb5029605281ce811f4c7c34140718c0e3ee2034ca3b1246240c0348b3b2056003c19b808f03ca0ba40758c3900e101a651d892312060cdc55280b7179e023c034850116dd02de303806702b62dba033caa500ce1e3c041406786460c9457c89231206019c19b4069954a035404140679f4a46b44918067099622ba033c621154a2f3c0f28b3b00ce07ac0348bb4811f2f3c552808f06460cec19c8af91676047434b9179089d023e21580b680d315840ba8aa5043e368c8159337023a034c33882bf045e2be41918bd50c4228446528bda807b036c69c82b480432fec3848da4800300f40108001263e23c201ec0210002026c27b818900d215640478a7913d606cc16c82d50eda0a2c3628f4903de1ea401e8934811f000416c80690136023c27b81b3031200841e280d90ab2079c237806f0446) (ReplayFast.packedGroup 6 0x114018800306c201fc32e400380da12dc30390790c4a49dc0708c110922010c2f785f7084a01ac047833f0aa604a40018f0902663b0a035c36906be0b7432e80310289010e045850f00da189424883ab01c212dc93b860720f20f04035861f0c42010c038836906da01d40678003024a3f5a038c6250c0e01b483c84b724ee022c248850f00d601c431083ab1822038481b808f06d642d462080a51aea20ec00140a5842e086c014886a811f18946f14071896e01c2035c06d0c4a022c248860720f2038493b85f900d60d84185868707ea06fa035c08b096e181c608865d09961b6c035408b8c0e12dc036862524ee146c2f6848b00e21974045825911e5022e04582592265022e28d85ed09c613a40708625260e07542bd80ef000501c681b875880db12d412e804a807b012c78740378032002c35c802a804f06340138037003217b490b40378032087405e8909091100be3098db4804f00bc2728005004d00be00c8908804f006499187ff20c60e9c117851d0972090412780c124a9005e00b800500760064990821d0026008c0138549014a0f1c03a803708fa006c04580850046004c04480870ffe00f4977802e806f009c00c851d034200dc23e8958806f006c44d81eb11ee2104234806c805f3e747fb8d9f1f563b5c7fe8f231ff63894056803704ca062c0a880bb0b11005e0028c0c8017001400c9321001630340e8400b843a0ba40068115000a00646068337001604f41e280ca8017087408a8005181a0cdc30381c5101e41e2002c4ff001613340028b4e8017006401d9321123e07840028dbb005e087404f84cb00d20454038824304aa002c2f685c500b9002e00c9321123e08743038517203e005c2fc8421001501c6990851d07fe356a002c03b003219340f080050a3214742f985ed07f6094c2e28071013e0172038d0e903210016047801903ba00144d99014800b00142898c24800b006412485c9005e181c28b8005003209241e0808f043a17240d7802f2642181c2f78421164e0e240e584cd0b6e073c07981150017002c038408f803209242e4821d2242093c32693210046027c05084cd0b6e36b471681cf1f8a17cc28b80490ff900be2fb802f0c9a023c04f90e8811f00642fa85190a2e012410e803b26422b3c06480c2805f037c48180190be2017432b93210bea07740e7803b01fe146410e8607011e435406188ad1b2a4c8c01740c3822a0b9c157800b0106030c247818481bf181c04f90790999023e2fa85f10d2101c6174848724ee21fc19b403b863a00640ee803b00e217d42f68d8f011e197406bc3490151023e18e819480e3006428b860707f2235a02ec5c90cb6131c32c403b8c0e0e1a00cc03b00ba0c7400c85b510d1017601d86070b82070200cc0190076144482385c10b2500ee01d821d00321454288856b0c0e01740478071096e4c9c033408f80761ffc0334071a4c61884075879b0dc206842aa807105360ac422d81031fd602e44aa40718c4217e40fb806680d3188411d40678b82017a02ec03b03ca01742b8801914e208745408a8f10c615ac19b803b0a2206b40d78621078a019c1da80690552301c06f8aad07be0502034c03d10c6181c5cd85f9025a051c21084871d9d017610e8571003215ac19b803b0a2a14440d681af0aaa181c10f860300ba22ec5928b4b162e13840ba862100d200f41da807105362e6c5a08891097a050417c87570aee0dca038cb251a8601c45a0405d8ae200ec10e80190a2a14440d681af0342087c88286df20d60174303806908b201c45bb405d8ae200640d091050dce1d7414f803b035a06bc0ba86e306460172038c4b716124c9c45686211735017601e84d3097646b201ec45d061249da01dc571043a00640d0856b0c0e30e4174800d00e200ec08a833703f607144078ac7053e41e46d1803d174d00ee038821d003214540d0856b0aaa394406b803b00ba023c52e8aa91a6e29b2047c21d0ad6054c00c405d95a62c4c53e8b550c2211fc6d0403b81ae006410e80710ad630e42b882e9001a06842aa84f7043e1834314879b0dc200ec047810d056100ee10e8019035e06b403880d70ae206842aa860d0c521e6c0ab87a50e261e8c3ae85151ca215ac61c82e9001a01740e2803b0972123c0c3403b95821b8439c86af0bfa1d7c01d8abf121a293a01dd10514aa00ec52c415788ba11d423f830903c62b6458f8b18821b18342ba85db053a0a7c55e81c315761ed423f81750b42412c42b870702ae0cc206bc0190a2a394410e80710ad630e42b882e9001a068419b8ba703f6035c01e829d0361035e10e856b0ae2006461c82e9001a098c28a8e5100e214441d08181189a04341e3897a80e31c3406b829b001e0c7400c856b187215c410e82e9001a068408a8337174e07ec038803d81da49ec01e8af083f7071453040d7863a15c410e86071b1e13c408a80d6832b361c26640d79f72020200cc01d063a466412b85710ad6087430380d705de146c41e85f50bda07940fd92a51b460ba400c811524ee0984731833681af0e9c00e831d009215c410e856b0c0e07940fd830305d2065493b92f2803b099c00e8085003100762b8821d04ce0ba40fd8d5124ee15ac0ca92f300923134177801d0bda301411b40198ae207ec6a89277043a0ba42b590c10032029c0e992f28033)) (q (ReplayFast.packedGroup 6 0x2ffc22e845b034e3a5c27e8daa80db116c88d845b09ee01041cd810e809f013c014838b01d61e6c370873900da01ec058845b01b6140c2cb40b1809e01b401480ad81d624443cd406d809e01b400bc0290c4a01141a58005002e029642a91ac80db008403d80a508ea01b2052d1e500f7000c1c5802100f6078a027c62500fe013c01080a38b66461c045c57300b9016e31282b1229a1ba493d8dfe809f13fc010804108fe0e2c027806d000611fc01091e500b501b6001838b017229ea027c04f005203ac3cd85fd04e60e2c020847f00060084036805b8172078a027c04f004216ec07e805a80db010423f91d2809f013c2dd80fd004232a4109867e809f08a4020847f0006013c6428a5b135229ea027c0030452010423f868b0aaa18b43cd86f50dc2008487e804f195207c465b8f70809f09ac661402b8b6e017a014c00302290086310860b0052008400181150452013c315879b0f461b843a5875d00da022c5758baf1c6600ac05a8bb680db0084001804f0c4208a408a806d1529013e31080210452000c08a80290c1617b40278413011618ac3cd87390e9610c42d9859107be126406d8a9e81170084310800300da0452027c62100060454027806d80fa01b4038404f8c42000c08a802b23ca2a9a01cc5ed0be2013a015c5ed0bde479c3288d8480431864787862100722a6c045802115660064005806d0055008630c86210c3e0cdc5528a6100422a3a045c61913e6188430f833703f62a94305808b0ece1dcc6368ab300fa018422d855514d62a3a045c61913e61d3404584c508b5022e30c8aa50bda16cc8f385911c062ab2027cc970ca617ea021cb0717b628947d34039808600e4027807f8b6601f46bb8070809f186430f83370c422bc40e2860b00162f24519806109c248fc2aa86e519aa261a01cc0430c32187c19b80291e1e1884305803900e2002c0308555009e071403f8b3b03d628ec5ed81a3051e08d408f807303da0a2414685a500de348203fc29d19ea104403f8a0b1696360491f407f8822071403f8a27149a0ed427087550ee214ca03fc29d05ad013e57c804f158d01c603e80190055013e583800b09c2280401786df25fd00e602186210c3201b40278a0115f2068c01c406d8c421864035c6b90015013e30c8029001e37bc1198bce80871864310804316062f546f78bc28087010c30c861f066e013c6fe85d90ab6069c26e8f0f0bda01ac2088d61031e2f242d191e680d7186430f83370ab617b46b082c517b5013e35286450619010e30c862115f2069c01ccaf101460422014c61924ed00260f9815504423622001c009043a00e49318003009e20dc004838b005200c4036851b073201140f784470c4e38443cd80430dc21ce421a806a80db00240228009000600e40148031009e138c223838b24c620dc3138e110f36010c37091e500d701ac0f34031897216a41d381de805300e400486a90052448c0264029809e00240148607000601b4018851100c101b612c8008809f00e400480290c0e000c18d8339249a29fc0de865a807301f400440318d522a8c4ed880a8053002403e8003031217c40048031063629fc6cd8061043200a40788fc91b0e04d2018c60b0716498c313879b0e961b84004804b0c42187c00188371032010c8f281e7016216745dd8459165d002601c806d052e4d0c0ee804f00b208a4004838b063e18946d190bf091e00c456d8e24809f0ce443281ff11a900e60018041001200e4114806d009e296c557818903a60f144a08a9e809f002401c8229217e27b4020862b0f361b843ce8569009e000c11485fd15f608443c98d8d18c601c2027c03904520104004807f00da453469480d323ca28b494284b916021bcc34a83c71ae201e402780b680ff00e411490bf007208a400489ed00da0e2c31387a30eba136426884bb00fe197c45b81b30ea501fe01c816f23a21c9a01cc06d0c4a02fc47c808b00fe239c3db81b31e4600e47b1408b8006027c4fc400980da00242db9342801330a4378833900da0024558406d88f2187c03685b70de20ce426a808e80db30a423c40318452000c4f680d300821214313879b0f321b843a1815921fa296c5539291153d000e03684cb006236b4457926300da00c46d68145214201b40018c7d0452283431387a30eba4a2a018c06d0996003c00184b704160e2c9318031014a02b463e8229141a022c68d40ad80da12dc00184cb198a22ba052c31f23520934457808f917a196a038d105223e2b0a036c06d1a8201b42f78d8480db01b425b903708ae179448b406d896e01b403885a30eb2197a036c00f11f208a4001841b0716018c257926300da022e1c585510f2635ec3b54071981a23e400782290006045c93189ed0716189c3cd86f500e215443c9914d053a0104045859d044e0bf45a2408b948a28dc5e28a4280e30e2c931841b189501b620e85dc80d7167491f8aee8087111c2fe845b0446167427089df13c227a472a89e68063190c31f8db9224e19b2001c06d0c4a122c03680030342181c31284b7206e41e493b8c111a060e2c601803100861fe44f3828313d1010e1c580431752116a021c38b0ff100c61c5883b17524472001c06d0c0e18941c584b7206e49dc07084910006233c6b98e250d12447441d860d0b3a23d2001c60720f212dc81b80430bde) (q (ReplayFast.packedGroup 6 0x312082c03f159a0d2c038861d119619fa07ac10316d201c453b814b16da05e4017403f80e2232c15c8ae3007e03d417380ec8207009c038cb6f1342013c0178071151602fc53b80d50ff206845d181a716d1014e029907881fb014c0ad403580a600d207cc053254903de0298d0c815f014c05740f380a62ba2078c053059103be0298d3481bf014c50140db80a63252068c0530721033e0298e7e8197014c61540c980a640da061c0530325030602985f8817b29c422c8aa4816f341c5599337168d02d6029864e81372acc581811317a901de02988c680e3013c02b804b00ae189400580190601015e114800300e2015c5684071805e000c08a847f141a18ac3d287130f461d7405b406786f210ec1e783db19e500f62cf81f48063014c46b40018062009c01e8001154d016e017805181aa069c9568200807b00c4028803d004e000404d89cf090203541008d2d0d46019c3b08d232365014601e8031004e000430c809b139e2bec2408d3f20ed00f601e8031004e00045b84031807a27c40188a7916ee014403f8b71017a03ac3cd86e100ee369c5874051807a29e48f281e3022a2dd492b838b01d61e6c3af888b0b36284c5b8801900a23cec4df8c0103420662018c07100fe01c4018805b168200f44f8925917c600ec520859d016901c60188aad17ba01c492c8be30b3603045de80db020903064f88031007a01c492c8bdd17c6166c0eb805b1682415469e407180622f7402d8b4100e21ae45204071806200f44f8859f00e202d614581d680e32ab40d4859f0bb6026c1588b8b0dca0cdc3b492a88063016c018807100ee02f407587a50e261e8c3ae8d27166501c603f803180e2016c05a80c1007605b40288031033d014601d8204806300f408a80eb0f3627c48f2888b14560e9c02688a700a200c2060c03d022a03ac3cd89f1167e47944458b29140e0e9c026801902ce145a05ac03d022a03ac3cd805b13e201dc41b8b3f22ce2cf203bc03d008101c602d89f1007a29a4038811508b649bc075879b0ebe01dc2cd803b154d01c602d8a6918f601fc05e405b80b62ab405a8071017a03ac3d187a50eba1c4c04d80b788fe1e82038c2f300e102d601e80c10229016e14f805b03424414373875d016a05d4371809b06460c9457e91ad0976302c26940b5a20a1ba43d282f3007a03ac08a80710179016e14f80c3220a1ba43d280b501d602f41c580b700b502d6061829f019205d440d8bdd0dc6166c191832517c602d465240c3818607a4064c2f3238e0cdc03f8be309c2076400ec04b003a26fa061c0c3016e013a061c0bd0183060c23f809a817b00f402b822915f502de1c58d511de216a205ac62115f9019611485cf01d500f601e800300c901de22d859d13d5019e0138b3c807b1fac01e4065955a019c5a08065063e020c06a8173220e1b9c3ae8da301f21362033c065155a00f48f481170666087442f8bdd010605bc0d380d50fca0ada032c053007a07f45a08aad005e34b4041403d807a019c0328077016a2bf45ee8bbd053a00bc123839b0a9d02d603b803d00ce08a48f28bb680ef000c01e806700ca2f743cf806514822bf40d4859f23e60c3437283370ed2187c04d85671e6a155c5f1403d800608740258065043a24c403f890317c600f419b84e103b1019e032800315590196032800100ce009c4e740678002019c0138afa80cf00040898027154d01960178a9d15e608244e240418c4a010463d80d08083015c114811515a201940078271008227f41458b8b13da2cc2032c053009e12e446b81b280af0ae4114805716d2045453d84690d9a38243cd87a30e961d7405a820b16e1015e30882b90452045402b80650c521e9438987a30eba019c6938a9e80cf0ae408a91870b66015c032804f1a52034c03385ab00ba0fbc2f7807680cf015c28f847880af0e2c15c82290c2218a43cd86e100ae019c83b89d280cf0ae4140811480af0ae4114811501d22aba020c555110e2ac4020855d15fd014e03c92cf00a60d9c5fc405380ae014c1b383c1185d014e01783d906ce30cc2e083670c12181c3248cc500a5015e3028609186218243038649198a00bc1e9824b18661704029c5e5011e019c41a402f805e009c020402f817a0104022802f016e01041c58053022a0d4402b86110f6a18a43cd86e1018216744c240c193ca27dc8f98e3316ae287205ec041003202f424788b4817b013c017405780062b22017c02f008200ec060402f817a00bc020403d8636012c19c802101ee015a017c8f7018201ac513802f17422b94481807f009600f45478337175a2e3c14e854a8183030451380c3006e0102061c0c1144e2c940178ba1151e010410e8b59023a05d415f832300fe00148d640c1951e180c10f802f11ee03045728041120601fc0258337175a008408d8b8e8183087c05ec045008100be0178a8e81770c8c98c402f801e02f45728041005e1b7c719881f23e6034c5ad8b8e805f2c9402080bb11ee0b44481804b175a0cdc5c781eb09c200ba05ec041008a02ee47b84b70082006412081dd024602a205bc07f008101ee03d84f70082159c1cd813b08b501ee036804f04be2f22036c45b00da13dc88e89c1034e0adc37386a104020102036c07b00da006c2aa84f7156208b2058c00f24b101ee03685551d2a0604297911d01c2) (ReplayFast.packedGroup 6 0xba400a90d50012094c00f8c9300ad00562db85c90ade0d2c378833d05d209fc05081c90f7215ac02f861f01c201bc12982df065200540a680c881c306cc66f405f8de207242db808515c64304070805f01520fcc19e827f04f6372c1748a73002d038604286f1098e303206cc1b301be0ba471340c9a2620362041d055005a0202037c15d02fa00b63cf802f0106124493b8079019203840378c648007000c01640bd800602f207ec00304c503de00181fa8103000c04040d980060362041c003010503d6001814281e3000c08540eb8006053a074c00311d1038e001833681bf000c39a40d58006203a069c00325f503460018cf4819f000c6b140c9800632ba05fc003190502ee00188628173000c44940b78006248a05ac00311c102c60018af8815b000c59d409d80062a92048c003150102360018a708117000c530407b80062a6a038c00315ad01ae0018a3280cf000c50d4063800620a202bc003141501360018ac6808f000c45d404380062802020c0031475007e00189f2802f000c00f80171706010410e804a8083000c020845b00862f22020c003003e005c12c8b82807b1564017401f800604fc01680171706116c4a6807b003e00f45a591050dca1da407383370c3e16dc047403d8006005c8308b82803f000c3cf8d62802f000c0ba8017003e0d143788337005629340228bef005900ae3108345235a0d0c37882a5063a454401d8031013a06dc07b812a803f000c22d801f144a005c0ba802b149a02c4046402b8006007c1a8806d005a01ac00b401f80062c1c00b90550006116c14e8a4d009600b400f803d096a496200fc003053a00b46b1803d035247d42eb92590dca1b9c20e87690d6a1d7428583991c9e3b340698a30802f000c5a5845b002e2f2451287c717b5005e0018cf5002e007c5268351129a00740058903000a00640d681af0542013431091ad115a40fc101401f800605d422d821f011a012c512401780062f6c00b8003005a0d44036817516962c1c2d68d1506ae045c08e871100021d74031802f0976119c83f4017800605d44a6834b10aa000c3108bdb0de246b432d83370976168c00b8467005d005e0018bdb0c2600b4269875b0ee600bc09389448007007c00180170c4a015c31080a2805316cc8c3805c803f01fc0014017803e005c02b401f800613ac8c0802a802f000c27591c70ad632a407f801f2271000e00b9263005203ac3cd874b00060e2c023834b008202d44698b1116d2116400080658a9a013e13480a8808f013c0239055016d011e045806700ca011c11480eb0f361b8459c910701aa272a033c0ad04510196033822901d61e6c39c802f1b4a11b4032804701161d9405f86451b723cdc31080d300e1019e017846d00ca011c11480eb0f3602fc04892730b36019c58a80b58c4202e2048c22901d61e6c3708da70115019e25b80c9016d0196023802f011608a4075879b0dc21e64000883700ca441403380bb09f6460a033c065011608a4075879b0dc2441c06a8047047e272a032c08b034e08a4075879b01161894048404789ee022c0338291065208a405f80eb0f3606842ef8399016e02d40238c25049e435406883eb025e0192023c0b7045213dc0338291016a011c2bf804e808f02dc11484f700ce0a4405a812f019e091411e9145008e13dc03381a106520344032c02f045202fc04580eb0f36177c1cc8dbd01a601940b78c3c819f00bc11484f70116019c075879b017e06842ef839906521894654832721aa123c4ac40b5863a0a94007820f22b6379a033c04f0c4a02d4178802f13f601e406780d10b8e123c03340d1878e46146e540cf891e1edc67b40b5816e0c7c54683fd0169022e067820b0452033c8c384f70c4a18845c585b30115033e11480bf08b6166c31f81a4812336f406a8090816f000c05b40bb8c1e3672038c41d1b5a393c5808279073222b40388504816f013c05b83211b4502de27b8040802318d430c92b700223a44926933b067e0892008c635256e34cc01388d911e21d4c0d985430022133204dc6190ade4afc11c86f10b6e09fc16680cf01be0344071402d97aa026c3108083156603540168b7d08d602dc5c68b46816f03d404d8083156603540168b7d02e2190405b8a17011a0a941a2811722a2291a04dc09b010502360808ae1246d00b6016863b160602345238ab3062206cc5ea829d24921b7c37585b30c2e03a419b817f038a41d41478c1b1e620c8c65285ed0b220e3479484510a522a62016c08d148e2acc5f38d6317aa03145a38bfd053e492401686df066e439c05d86f0805b184c2708ab3053e291c49e9249046a01cc08f86e50dbe0a2414685a5023204743bb8b21005a161420b912a811b032414b808d0672474425b9061004219ba046c54717ce016458180c915662d1c14f8bd520fa18fc2ba802f01fa023461b81f11d463014077819b033a103c078833708ce138455c87470dee12ec92d82f681fb41f4010861f096a0cdc00084e11a85023604685bf0ae60772046c0fd21760a5c18f8255011a01645818b471566000408e8cf113ad041619c83148207190420a849b0c264192080c2311faa1ac435a90590e220adc115835a81eb003c00040c5801e418401082ac80e3136c2d7403f80e2040c5b4803f159a29dc07a8101020a2db46498b0d001e)))) (q (q (ReplayFast.packedGroup 6 0x10e421b805f04a500a622d86410052282401a803112c603ec4ec40358ede28645bf8b1501ce467497f403188b6180c31b845d0c82309c670859f0dc20f72014c45b0c822d1452289d516f6024c5e94025804a2f0200ec015002200147cd802700260d2c004801d0052432c0c08a9702ed00a600a8011000a004c1a580091a9600c400e8079002a004431080050c7218dc7cd802700260d2c0048a9703b602bc61a8197135e03e464e89bd086e00a2018c84b015100b600a801100460d2c0448ea3033601a4054402983f200ba00ec59b0bfe00540088621000a18dc22e8f9b00360004320800904221e5c3b3888301ce04da002c01b0002190400a800901c600140018029003a00b402b803d035500b60118017000a000c00e859b0012357c071401d8052005401180d300221884002801d002e000c2cd907d0012038c270826f0b9900a60118017000a000c2cd907d002a006c000864100521eb43a780bc805300540088029064646b425d80130b92168c02c8023002e0014001859b20fa0024071801b000218840969121005e15640168599015900b6270829f005a0bd4311402d9d7e040c7528353007d00a600280030012038c00d8001002a004401491ad005a059401783c50ab23fa476483b5023a02b2016c01b099900a600a80110036000400980290a99001600980230036000400a8011008a00148d68323005a00a405d402d802a00440118045000a15348d640298aca0aec02340138046006c0008015002200241438013004e0114002821d01c6005c8d684e10646153405a8047017602dc1aa84150c262c843854025968a1e2c4ea40138046006c00a8009004a23c400d8029002a0044310834b001203cc8c9801280530054008862102d5009600080e3000641f400b855b0b3619043d6874f0f1a02f2011c0150022461c1d4401b802a004400d8dad0696019200ec0170006018c023802d0175006e00a80110c4200a400d8045000a46b425b84570a99006e004801d00620094042919319a6004e87d80130046039400d87e31275007601880150366007401a90fb0d0500d62e280c680630054008834b009e00542a68010803b0054008862106960024057891f004a029400a80110c42009402e842508460d2c32b801c802b002400a8031006a18841a58045059e0d1415283a923660ef41a1803b095202ba01ac01500123f32018c01503ba00c42f78621006900c60ee8033063a0054004802900ba00ac2e29007091a094200ac043063a368c00a834900861ae401883f102420c74053809f0012008432d865d0b8a057c6b78d870bee0aac1fe83f9116200bc1e2839701963f1461e404380c2005402683490092010c32682c300ce027c0538d6f0d06303c85b81b502f61f6402a840080cf1974010804b03661a0a021c2c3014e010c6078682809b00541a485c50cbe027c02e85f1014e0132024c0150692029c04f80490b8a017432f85f1009b35bc18c8d5d0155012600a8349014e0b0c04b804d1d22058c2658c4900ea01243268cd0809b0b0c00a81ff0012038c00b800f005e000403080cf000641f42ac806b1fda019c026804080d70274048804d88ce0be2021c349014e31240b28cee802b00542dc83470cbe003c2664015802a02a201dc12b201e0334021403781be452a00ac03321f60052019c03b063a46a200ac089010e04141678299230e004c0128683034206e4013801700c602ec05c863f0b3a351a008c011002a00dc2e087f68023005430c863905ce005430c80090066013403580110c7101ae00a8619006e01ac19f84cd11f501ae01986350c3241bc33781cc809b097c00a4043a0ae030201bc015004e12dc0888015006e18640a480dc806f00dc1908052806f005425b909d006e0a4c2e28a22806f005425b909d0c32002401b820b004e34cc02185c123fe288c26580a1009a094c04a83f30ba6036c300404d8c32013420e805f818604e2026c2e709124092021c4b7213a4ada01bc20b002a1864077841d0376301410389131446170490b402d8352441437286df0eee439c14f825a803f00240bf401d8042197405484cb084d00560048015116e14d461c8fcd0cb6008400e853a802b005401b8015005a0ba400480e301ea003407e801f004200242de857303ba3c2c03782e10cb9007e0048015005a0ba400680e31b46071406a40158012038c00a807d0b6606cc06f801f0bda16441c685bd0ae63d7c797852d1ec9007e03e80090145005600480e3002e03442708015017603dc045808d003e034c30a82a30b3a0034174804300423c3c03d808f0b4616043bd877d08220272021c01f0012038c07b804b0b7a02fc0d985730131005600480e3002e1384021804b0b7a000c07480cf23460052021c021009a010c03580eb1491013600480e309c2167402f80b9009a339403980710b46023a02fc00901c6185491f830d0dca1b7c00187750dd6018483a8555064646ac829400b80fe002c00480e305d2003407b81a301da010a00acd61220a0132004c0090392303404d8015005a017c6d1808080bf193412491c70d96044426640158de21d643788f97001316dc2e4856f0ad6000c0e486f10f7232a400b84df0c7e155400480a92326159416d8062801316dc2e4856f03921bc43dc8ca9002e15ac001855500be187c19e834b25a6) (ReplayFast.packedGroup 4 0x16cc652801f05a604c483785ef0bda0084326821501c6164410683df099a05a4017800309ba41f401580250d7e0504058402b82820272014c007000a155401480210c32009e02580268053005432d40278036005a012c00301e206a414e8d430081008e00e8019004e0ba200ec019018a004200cc0050b8200640038fa518fa0d1403b401b806e000a00cc64d0c4200547d28659069a014c2664007800e006c1a58019230e19fa00dc0070d72004200cc62100720042003c0070c4218640418010800f001c00892d30066005406b865a802b17040024007800a00640038013801215ca003c02b002601640c08005005e00642aa8009078a00540598007053e324c00e89d30036271a00ac009000a0f1402c8181005e18fc00c8481004604dc00a8029076a00fc0128a9e805318fc53e8aaf004b17fc90e4023800a00bc004801900b20f1424081811a5a009402d8a9700462d0a012c051166900766478a96802700ac02c80050032002422d802f00260f140c0852f00a20072011c3b50029007600b89d91396006e1da8467002b3c1431a8f1680272d1469689d4800b0054008801b0002008c00280271f36007422d801300da0092009c009002a0044310801b0002008c00280271f3600740148013005a18dc03c81810a5e0f1401781f907f6)) (q (ReplayFast.packedGroup 2 0x38c00e8019000a008c28a8535203e002c71340038012038c00e8019000e005432c80210096000c00f8161071a0362001c017000e00142aa804b0035000600380050aaa00048bf865d1d22009c01040018002007400c80050006186431a82c68007007400c82e88003071c00080190022001c004802900fe) (q (ReplayFast.packedGroup 1 0xc32b801b000a01fc0b680230efe041c00b80f5005e003400580fd1ea2426c86a83c705c225ea002c0130009006e0008003000a002432b85730012) (ReplayFast.packedGroup 0 0x32004400780150fee00640088001068e0074003800901c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33051 : (runProg 6 (evenMask 217) (s33051,get4 s33051 0) p33051).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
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
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3942 := (m.poolC true [44] [2, 4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [57] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z6001 := (m.poolC false [3, 34] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6183 := (m.poolC false [10, 18] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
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
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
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
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h14 h20 h28 h30 h48 h64 h76 h78 h84 h90 h102 h104 h107 h120 h127 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s33051 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4043 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1046,Z5220,Z1046,Z1046⟩,⟨(R (R u102 Z1975 102) u118 118),Z6138,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7108 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4339,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z5350 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 Z2260 48),Z6758,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3378,Z7266,Z3378,Z3378⟩⟩,⟨⟨Z548,Z4570,Z548,Z548⟩,⟨Z1475,Z5495,Z1475,Z1475⟩,⟨Z2576,Z6850,Z2576,Z2576⟩,⟨Z3609,Z7442,Z3609,Z3609⟩⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R Z4804 u76 76) u107 107),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨(R u1 Z1672 1),Z5645,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2741,Z6969,Z2741,Z2741⟩,⟨Z3817,(R Z7594 u28 28),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4235,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1077,(R Z5250 u100 100),Z1077,Z1077⟩,⟨(R u121 Z2119 121),(R Z6410 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7156,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4386 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1244 57),(R (R Z5385 u90 90) u107 107),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2323,Z6785,Z2323,Z2323⟩,⟨Z3437,Z7301,Z3437,Z3437⟩⟩,⟨⟨Z637,(R Z4615 u107 107),Z637,Z637⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5527 u100 100),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2616,Z6880,Z2616,Z2616⟩,⟨Z3644,Z7483,Z3644,Z3644⟩⟩,⟨⟨Z864,(R (R Z4829 u76 76) u107 107),Z864,Z864⟩,⟨(R u102 Z1743 102),(R Z5685 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R (R Z2795 u38 38) u56 56),Z7037,(R (R Z2795 u38 38) u56 56),(R (R Z2795 u38 38) u56 56)⟩,⟨Z3862,Z7637,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4268 u90 90) u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1105,Z5290,Z1105,Z1105⟩,⟨Z2183,Z6718,Z2183,Z2183⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7195,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4424 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1363 u28 28),Z5423,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u48 Z2405 48),(R Z6808 u28 28),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3509,(R Z7356 u28 28),Z3509,Z3509⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),Z4688,(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1590,Z5564,Z1590,Z1590⟩,⟨Z2647,Z6899,Z2647,Z2647⟩,⟨Z3715,Z7514,Z3715,Z3715⟩⟩,⟨⟨(R u20 Z922 20),(R Z4864 u76 76),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R (R Z1813 u100 100) u103 103) u107 107),Z5775,(R (R (R Z1813 u100 100) u103 103) u107 107),(R (R (R Z1813 u100 100) u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2910 104) 120),Z7060,(R u120 (R u104 Z2910 104) 120),(R u120 (R u104 Z2910 104) 120)⟩,⟨(R Z3984 u76 76),Z7715,(R Z3984 u76 76),(R Z3984 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4307 u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5325 u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2244,Z6741,Z2244,Z2244⟩,⟨Z3317,Z7224,Z3317,Z3317⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),Z4464,(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨Z1392,(R Z5449 u100 100),Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z6830,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3564,Z7405,Z3564,Z3564⟩⟩,⟨⟨(R u71 Z742 71),(R Z4779 u76 76),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1635,Z5612,Z1635,Z1635⟩,⟨(R u20 Z2676 20),Z6934,(R u20 Z2676 20),(R u20 Z2676 20)⟩,⟨Z3764,Z7555,Z3764,Z3764⟩⟩,⟨⟨(R u20 Z980 20),(R Z5194 u90 90),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R Z1893 u38 38),Z5830,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u57 Z2947 57),Z7082,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4011 u76 76),(R Z7764 u28 28),(R Z4011 u76 76),(R Z4011 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4192 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1051,Z5231,Z1051,Z1051⟩,⟨(R u7 Z1995 7),Z6219,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7120,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4350,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u20 Z1183 20),(R (R Z5357 u90 90) u100 100),(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),Z6763,(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2290 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3385,Z7280,Z3385,Z3385⟩⟩,⟨⟨Z555,Z4576,Z555,Z555⟩,⟨Z1484,(R Z5509 u100 100),Z1484,Z1484⟩,⟨Z2584,Z6859,Z2584,Z2584⟩,⟨Z3613,(R Z7449 u28 28),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z819 1),(R Z4811 u76 76),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1694 65),(R Z5666 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2757,(R Z6982 u28 28),Z2757,Z2757⟩,⟨Z3830,Z7605,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4248,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1086,(R Z5268 u107 107),Z1086,Z1086⟩,⟨Z2136,Z6510,Z2136,Z2136⟩,⟨(R (R Z3093 u28 28) u64 64),Z7174,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u72 72) u103 103),Z4391,(R (R (R u71 Z333 71) u72 72) u103 103),(R (R (R u71 Z333 71) u72 72) u103 103)⟩,⟨(R u121 Z1277 121),(R Z5392 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2334,Z6790,Z2334,Z2334⟩,⟨Z3446,Z7309,Z3446,Z3446⟩⟩,⟨⟨(R Z646 u78 78),Z4631,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1564,Z5543,Z1564,Z1564⟩,⟨Z2625,Z6886,Z2625,Z2625⟩,⟨Z3651,Z7494,Z3651,Z3651⟩⟩,⟨⟨Z882,(R Z4834 u76 76),Z882,Z882⟩,⟨(R u102 Z1756 102),(R Z5698 u100 100),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R Z2848 u56 56),Z7042,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3868,Z7674,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4279 u90 90) u107 107),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1113,Z5303,Z1113,Z1113⟩,⟨Z2188,Z6722,Z2188,Z2188⟩,⟨(R u126 Z3205 126),Z7200,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4435 u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1369,(R Z5431 u100 100),Z1369,Z1369⟩,⟨(R Z2427 u63 63),Z6812,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3521,Z7368,Z3521,Z3521⟩⟩,⟨⟨(R u7 Z713 7),Z4703,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1595 127),Z5579,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2660,Z6909,Z2660,Z2660⟩,⟨Z3733,Z7520,Z3733,Z3733⟩⟩,⟨⟨Z956,(R (R Z4871 u76 76) u107 107),Z956,Z956⟩,⟨Z1820,Z5784,Z1820,Z1820⟩,⟨(R (R u120 (R Z2926 u118 118) 120) u128 128),Z7068,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨(R Z3991 u76 76),(R Z7734 u28 28),(R Z3991 u76 76),(R Z3991 u76 76)⟩⟩⟩,⟨⟨⟨Z141,Z4316,Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5332 u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u48 Z2248 48),Z6746,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3328,Z7240,Z3328,Z3328⟩⟩,⟨⟨Z503,(R (R Z4480 u100 100) u107 107),Z503,Z503⟩,⟨(R (R Z1442 u84 84) u90 90),Z5465,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2542 121),Z6835,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3570,(R Z7413 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4785 u76 76) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1643,(R Z5619 u107 107),Z1643,Z1643⟩,⟨(R u20 Z2686 20),Z6939,(R u20 Z2686 20),(R u20 Z2686 20)⟩,⟨Z3780,Z7572,Z3780,Z3780⟩⟩,⟨⟨(R u20 Z989 20),(R (R Z5199 u90 90) u107 107),(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u102 Z1903 102),Z5864,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u121 Z2952 121),Z7091,(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R (R Z4016 u76 76) u107 107),Z7780,(R (R Z4016 u76 76) u107 107),(R (R Z4016 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4203,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1060,(R Z5238 u107 107),Z1060,Z1060⟩,⟨(R u57 Z2086 57),Z6281,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z7126,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u14 Z264 14),Z4362,(R u14 Z264 14),(R u14 Z264 14)⟩,⟨Z1210,(R (R Z5373 u90 90) u107 107),Z1210,Z1210⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6769 u28 28),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3422,Z7290,Z3422,Z3422⟩⟩,⟨⟨Z564,(R Z4592 u107 107),Z564,Z564⟩,⟨(R Z1495 u125 125),Z5515,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2590,Z6866,Z2590,Z2590⟩,⟨Z3618,Z7461,Z3618,Z3618⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4817 u76 76) u107 107),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1701 65),(R (R Z5672 u100 100) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6990,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z3839,Z7615,Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4258 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1095,Z5273,Z1095,Z1095⟩,⟨(R Z2159 u46 46),Z6638,(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨Z3106,Z7182,Z3106,Z3106⟩⟩,⟨⟨(R u7 Z339 7),Z4404,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5404 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R Z2345 u125 125),Z6795,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3454,(R Z7322 u28 28),Z3454,Z3454⟩⟩,⟨⟨Z651,Z4644,Z651,Z651⟩,⟨(R Z1579 u63 63),Z5549,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2635,Z6890,Z2635,Z2635⟩,⟨Z3665,Z7500,Z3665,Z3665⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z4841 u76 76) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1765,(R Z5756 u107 107),Z1765,Z1765⟩,⟨(R u120 Z2852 120),Z7047,(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z3876,(R Z7691 u28 28),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4291 u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1124 u118 118),(R Z5314 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2204,Z6729,Z2204,Z2204⟩,⟨(R u127 Z3254 127),Z7209,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z436,Z4447,Z436,Z436⟩,⟨Z1374,Z5437,Z1374,Z1374⟩,⟨(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),Z6817,(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u40 40) u46 46) 48) u64 64)⟩,⟨Z3527,Z7385,Z3527,Z3527⟩⟩,⟨⟨(R u7 Z720 7),(R Z4769 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1606,(R Z5590 u100 100),Z1606,Z1606⟩,⟨Z2664,Z6919,Z2664,Z2664⟩,⟨Z3741,(R Z7525 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R Z967 u84 84),(R Z4881 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1827,(R Z5802 u107 107),Z1827,Z1827⟩,⟨(R u57 Z2939 57),(R Z7072 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z3995 u76 76),(R Z7741 u28 28),(R Z3995 u76 76),(R Z3995 u76 76)⟩⟩⟩,⟨⟨⟨Z163,(R Z4324 u100 100),Z163,Z163⟩,⟨(R u71 Z1158 71),(R Z5338 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2252,Z6750,Z2252,Z2252⟩,⟨Z3341,(R Z7249 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z519,(R Z4494 u100 100),Z519,Z519⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5471,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2550 121),(R Z6840 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3579,Z7420,Z3579,Z3579⟩⟩,⟨⟨(R u14 Z770 14),(R (R Z4793 u76 76) u90 90),(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R Z1654 u128 128),Z5626,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u120 Z2703 120),(R Z6949 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3786,Z7582,Z3786,Z3786⟩⟩,⟨⟨Z1023,(R Z5204 u90 90),Z1023,Z1023⟩,⟨(R u104 (R u102 Z1952 102) 104),Z5977,(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u121 Z2957 121),(R Z7097 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R Z4026 u76 76),Z7801,(R Z4026 u76 76),(R Z4026 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1072,Z5243,Z1072,Z1072⟩,⟨(R u57 Z2100 57),Z6341,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7139,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4374 u100 100),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1229 u72 72) u84 84),(R Z5378 u90 90),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R Z2316 u46 46),Z6779,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3428,Z7296,Z3428,Z3428⟩⟩,⟨⟨(R u14 Z602 14),(R Z4603 u107 107),(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R Z1499 u125 125),(R Z5522 u100 100),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R Z2608 u118 118),Z6872,(R Z2608 u118 118),(R Z2608 u118 118)⟩,⟨Z3633,Z7472,Z3633,Z3633⟩⟩,⟨⟨(R u65 Z853 65),(R Z4822 u76 76),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,(R (R Z5678 u100 100) u107 107),Z1712,Z1712⟩,⟨(R Z2771 u125 125),Z7023,(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨Z3858,Z7622,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4263 u90 90),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1101 u30 30),(R Z5280 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2173,Z6714,Z2173,Z2173⟩,⟨(R Z3119 u128 128),Z7190,(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4415,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1341,(R Z5413 u90 90),Z1341,Z1341⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6802,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3500,(R Z7333 u28 28),Z3500,Z3500⟩⟩,⟨⟨(R u14 Z663 14),Z4678,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u127 Z1583 127),(R Z5555 u107 107),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨Z2642,Z6894,Z2642,Z2642⟩,⟨Z3708,Z7506,Z3708,Z3708⟩⟩,⟨⟨(R Z915 u90 90),(R (R Z4847 u76 76) u100 100),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1787,Z5763,Z1787,Z1787⟩,⟨(R u127 (R u120 Z2860 120) 127),Z7055,(R u127 (R u120 Z2860 120) 127),(R u127 (R u120 Z2860 120) 127)⟩,⟨Z3881,Z7699,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4296 u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u118 118),(R Z5319 u90 90),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2213,Z6734,Z2213,Z2213⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z7219,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩,⟨⟨Z456,Z4452,Z456,Z456⟩,⟨Z1388,(R Z5444 u100 100),Z1388,Z1388⟩,⟨(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),Z6822,(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u40 40) u46 46) 48) u64 64)⟩,⟨Z3534,Z7398,Z3534,Z3534⟩⟩,⟨⟨(R u71 Z733 71),(R Z4774 u76 76),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5596 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2669,Z6925,Z2669,Z2669⟩,⟨Z3759,Z7533,Z3759,Z3759⟩⟩,⟨⟨(R u20 Z973 20),(R Z4894 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1834,(R Z5809 u107 107),Z1834,Z1834⟩,⟨(R u57 Z2943 57),Z7076,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4000 u76 76),(R Z7751 u28 28),(R Z4000 u76 76),(R Z4000 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R Z4334 u107 107),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100),(R (R (R (R Z192 u72 72) u76 76) u84 84) u100 100)⟩,⟨(R u71 Z1167 71),(R Z5344 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2256,(R Z6754 u28 28),Z2256,Z2256⟩,⟨Z3355,(R Z7254 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R Z4556 u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R Z1470 u30 30),(R Z5479 u107 107),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2563,(R Z6845 u28 28),Z2563,Z2563⟩,⟨Z3594,Z7432,Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z805 u72 72) u76 76) u78 78),(R Z4799 u76 76),(R (R (R Z805 u72 72) u76 76) u78 78),(R (R (R Z805 u72 72) u76 76) u78 78)⟩,⟨(R Z1658 u128 128),Z5638,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2729,(R Z6961 u28 28),Z2729,Z2729⟩,⟨Z3803,(R Z7589 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z1032,Z5212,Z1032,Z1032⟩,⟨(R u104 (R u102 Z1961 102) 104),Z6014,(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7103,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,⟨(R Z4031 u76 76),Z7830,(R Z4031 u76 76),(R Z4031 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4044 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1047,(R Z5223 u100 100),Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z6155,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7112,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4340,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),(R (R Z5353 u90 90) u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u48 Z2261 48),Z6760,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3380,Z7270,Z3380,Z3380⟩⟩,⟨⟨Z550,Z4571,Z550,Z550⟩,⟨Z1476,Z5497,Z1476,Z1476⟩,⟨Z2579,Z6853,Z2579,Z2579⟩,⟨Z3610,(R Z7445 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z811,(R Z4807 u76 76),Z811,Z811⟩,⟨(R u1 Z1675 1),Z5648,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2743,(R Z6972 u28 28),Z2743,Z2743⟩,⟨Z3823,(R Z7595 u28 28),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4238,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1079,(R Z5253 u100 100),Z1079,Z1079⟩,⟨(R u121 Z2126 121),(R Z6411 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3059 121),Z7161,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4387 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1248 57),(R (R Z5386 u90 90) u107 107),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,Z6786,Z2325,Z2325⟩,⟨Z3439,Z7303,Z3439,Z3439⟩⟩,⟨⟨Z638,(R Z4616 u107 107),Z638,Z638⟩,⟨Z1553,(R Z5528 u100 100),Z1553,Z1553⟩,⟨Z2619,Z6881,Z2619,Z2619⟩,⟨Z3645,Z7484,Z3645,Z3645⟩⟩,⟨⟨(R u20 Z875 20),(R Z4830 u76 76),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u102 Z1744 102),(R Z5693 u100 100),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2825,Z7038,Z2825,Z2825⟩,⟨Z3863,Z7639,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4275 u90 90),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,Z5298,Z1107,Z1107⟩,⟨Z2185,Z6719,Z2185,Z2185⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7196,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4431,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1364 u28 28),Z5425,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u48 Z2406 48),Z6809,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3512,(R Z7358 u28 28),Z3512,Z3512⟩⟩,⟨⟨Z705,Z4695,Z705,Z705⟩,⟨Z1591,Z5572,Z1591,Z1591⟩,⟨Z2649,Z6900,Z2649,Z2649⟩,⟨Z3716,Z7515,Z3716,Z3716⟩⟩,⟨⟨(R u20 Z924 20),(R Z4866 u76 76),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1814 u100 100) u103 103),Z5777,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u120 Z2911 120),Z7061,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R (R Z3986 u76 76) u90 90),Z7716,(R (R Z3986 u76 76) u90 90),(R (R Z3986 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4308 u90 90),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5327 u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2245,Z6742,Z2245,Z2245⟩,⟨Z3319,Z7225,Z3319,Z3319⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4474 u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1393,(R Z5450 u100 100),Z1393,Z1393⟩,⟨(R u121 Z2535 121),Z6831,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3566,Z7407,Z3566,Z3566⟩⟩,⟨⟨(R u71 Z745 71),(R Z4780 u76 76),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z5613,Z1637,Z1637⟩,⟨Z2680,Z6935,Z2680,Z2680⟩,⟨Z3775,Z7562,Z3775,Z3775⟩⟩,⟨⟨(R u20 Z982 20),(R Z5195 u90 90),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R Z1894 u38 38),Z5833,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u57 Z2948 57),Z7084,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4012 u76 76),(R Z7765 u28 28),(R Z4012 u76 76),(R Z4012 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4196,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1053,Z5233,Z1053,Z1053⟩,⟨(R u7 Z1996 7),Z6227,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3018,Z7121,Z3018,Z3018⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4351,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u20 Z1193 20),(R (R Z5358 u90 90) u100 100),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),Z6764,(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3386,Z7281,Z3386,Z3386⟩⟩,⟨⟨Z557,Z4583,Z557,Z557⟩,⟨Z1485,Z5511,Z1485,Z1485⟩,⟨Z2585,Z6861,Z2585,Z2585⟩,⟨Z3614,(R Z7451 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z823 1),(R Z4813 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1695 65),(R Z5667 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,Z6985,Z2758,Z2758⟩,⟨Z3833,Z7608,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4254 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1088,Z5269,Z1088,Z1088⟩,⟨Z2145,(R Z6554 u28 28),Z2145,Z2145⟩,⟨(R (R Z3094 u28 28) u64 64),Z7175,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),Z4399,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1279 121),(R Z5393 u90 90),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2336,Z6791,Z2336,Z2336⟩,⟨Z3447,(R Z7310 u28 28),Z3447,Z3447⟩⟩,⟨⟨(R Z647 u78 78),Z4635,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1565,Z5545,Z1565,Z1565⟩,⟨Z2630,Z6887,Z2630,Z2630⟩,⟨Z3658,Z7495,Z3658,Z3658⟩⟩,⟨⟨Z884,(R Z4836 u76 76),Z884,Z884⟩,⟨(R u102 Z1757 102),(R Z5700 u100 100),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2849 u56 56) u63 63),(R Z7043 u28 28),(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩,⟨Z3873,Z7683,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4280 u90 90) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z5305,Z1114,Z1114⟩,⟨Z2194,Z6724,Z2194,Z2194⟩,⟨(R u126 Z3206 126),Z7202,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4436 u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1370,Z5433,Z1370,Z1370⟩,⟨(R u127 Z2443 127),Z6814,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3522,Z7375,Z3522,Z3522⟩⟩,⟨⟨(R u7 Z714 7),Z4704,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1597 127),Z5582,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨Z2661,Z6911,Z2661,Z2661⟩,⟨Z3735,(R Z7522 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z958,(R (R Z4872 u76 76) u107 107),Z958,Z958⟩,⟨Z1821,(R Z5791 u107 107),Z1821,Z1821⟩,⟨(R u57 Z2934 57),Z7069,(R u57 Z2934 57),(R u57 Z2934 57)⟩,⟨(R Z3992 u76 76),(R Z7735 u28 28),(R Z3992 u76 76),(R Z3992 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z4318,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u7 Z1146 7),(R Z5334 u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u48 Z2249 48),Z6747,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3333,Z7242,Z3333,Z3333⟩⟩,⟨⟨Z514,(R Z4482 u100 100),Z514,Z514⟩,⟨(R (R Z1443 u76 76) u90 90),Z5467,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2544 121),Z6836,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3572,Z7416,Z3572,Z3572⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4786 u76 76) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1644,(R Z5620 u107 107),Z1644,Z1644⟩,⟨(R u120 Z2693 120),Z6940,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3782,Z7576,Z3782,Z3782⟩⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5200 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u102 Z1905 102),Z5939,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u121 Z2953 121),Z7093,(R u121 Z2953 121),(R u121 Z2953 121)⟩,⟨(R Z4018 u76 76),Z7785,(R Z4018 u76 76),(R Z4018 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4205 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1064,Z5239,Z1064,Z1064⟩,⟨(R u57 Z2089 57),Z6322,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z3032 57),Z7127,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z270 u38 38),Z4364,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u120 Z1212 120),(R Z5374 u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2295,Z6770,Z2295,Z2295⟩,⟨Z3424,Z7293,Z3424,Z3424⟩⟩,⟨⟨(R Z569 u28 28),(R Z4598 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1496 u125 125),Z5516,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2596,Z6867,Z2596,Z2596⟩,⟨Z3619,Z7464,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z847 65),(R Z4818 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1703 65),(R (R Z5674 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z6995 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨Z3840,Z7616,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4259 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1097 u30 30),Z5275,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R Z2161 u46 46),Z6694,(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨Z3107,Z7186,Z3107,Z3107⟩⟩,⟨⟨(R u7 Z340 7),Z4407,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5406 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R Z2346 u125 125),(R Z6796 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3455,Z7325,Z3455,Z3455⟩⟩,⟨⟨(R u14 Z653 14),Z4674,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1580,(R Z5551 u107 107),Z1580,Z1580⟩,⟨Z2637,(R Z6891 u28 28),Z2637,Z2637⟩,⟨Z3668,Z7501,Z3668,Z3668⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z4843 u76 76) u100 100),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1770,(R Z5757 u107 107),Z1770,Z1770⟩,⟨(R u127 (R u120 Z2853 120) 127),Z7049,(R u127 (R u120 Z2853 120) 127),(R u127 (R u120 Z2853 120) 127)⟩,⟨Z3877,(R Z7693 u28 28),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4292 u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1125 u118 118),(R (R Z5315 u90 90) u100 100),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2207,Z6731,Z2207,Z2207⟩,⟨(R u127 Z3255 127),Z7211,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z440,Z4448,Z440,Z440⟩,⟨Z1375,Z5438,Z1375,Z1375⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),Z6818,(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3528,Z7386,Z3528,Z3528⟩⟩,⟨⟨(R u7 Z722 7),(R Z4770 u76 76),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,(R Z5592 u100 100),Z1614,Z1614⟩,⟨Z2665,Z6920,Z2665,Z2665⟩,⟨Z3752,(R Z7527 u28 28),Z3752,Z3752⟩⟩,⟨⟨(R Z968 u84 84),(R Z4889 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1828,(R Z5803 u107 107),Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z7073,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z3996 u76 76),(R Z7746 u28 28),(R Z3996 u76 76),(R Z3996 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4330,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨(R u71 Z1161 71),(R (R Z5340 u90 90) u100 100),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u48 Z2253 48),Z6751,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3351,(R Z7250 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z531,(R Z4498 u100 100),Z531,Z531⟩,⟨Z1447,(R Z5473 u107 107),Z1447,Z1447⟩,⟨(R u121 Z2551 121),(R Z6841 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3589,Z7421,Z3589,Z3589⟩⟩,⟨⟨(R u48 (R u14 Z771 14) 48),(R (R Z4794 u76 76) u90 90),(R u48 (R u14 Z771 14) 48),(R u48 (R u14 Z771 14) 48)⟩,⟨(R Z1655 u128 128),Z5627,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R (R Z2716 u84 84) u100 100),Z6953,(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3787,Z7584,Z3787,Z3787⟩⟩,⟨⟨Z1025,(R Z5206 u90 90),Z1025,Z1025⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5990 u28 28),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u121 Z2961 121),Z7099,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R Z4027 u76 76),Z7813,(R Z4027 u76 76),(R Z4027 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4220 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1073,Z5245,Z1073,Z1073⟩,⟨(R u57 Z2102 57),Z6351,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3046 121),Z7145,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4376 u100 100),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1235,(R Z5380 u90 90),Z1235,Z1235⟩,⟨(R Z2318 u46 46),Z6780,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3430,(R Z7297 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u14 Z605 14),(R Z4604 u107 107),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨(R u126 Z1530 126),(R (R Z5523 u100 100) u107 107),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2611 u118 118),Z6873,(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3635,Z7476,Z3635,Z3635⟩⟩,⟨⟨(R u65 Z854 65),(R Z4824 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5681 u100 100),Z1726,Z1726⟩,⟨(R u62 Z2777 62),Z7025,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3859,Z7627,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4264 u90 90),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1102 u30 30),(R Z5283 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2175,Z6715,Z2175,Z2175⟩,⟨(R Z3120 u128 128),Z7191,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4416,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1353,Z5418,Z1353,Z1353⟩,⟨Z2401,Z6804,Z2401,Z2401⟩,⟨Z3501,Z7337,Z3501,Z3501⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z4680,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨(R u127 Z1586 127),(R Z5557 u107 107),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨Z2643,Z6895,Z2643,Z2643⟩,⟨Z3710,Z7508,Z3710,Z3710⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z4859 u76 76) u107 107),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1788,Z5764,Z1788,Z1788⟩,⟨(R u127 Z2862 127),Z7056,(R u127 Z2862 127),(R u127 Z2862 127)⟩,⟨(R Z3895 u76 76),Z7708,(R Z3895 u76 76),(R Z3895 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4298 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,(R Z5321 u90 90),Z1129,Z1129⟩,⟨Z2214,Z6735,Z2214,Z2214⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z7220,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩,⟨⟨(R u14 Z459 14),Z4455,(R u14 Z459 14),(R u14 Z459 14)⟩,⟨Z1389,(R (R Z5445 u100 100) u107 107),Z1389,Z1389⟩,⟨Z2507,Z6823,Z2507,Z2507⟩,⟨Z3546,Z7400,Z3546,Z3546⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4775 u76 76) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5608 u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u20 Z2670 20),Z6926,(R u20 Z2670 20),(R u20 Z2670 20)⟩,⟨Z3760,Z7537,Z3760,Z3760⟩⟩,⟨⟨(R u20 Z974 20),(R Z4896 u76 76),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨Z1838,(R Z5812 u107 107),Z1838,Z1838⟩,⟨(R u57 Z2944 57),Z7078,(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R (R Z4002 u76 76) u100 100),(R Z7752 u28 28),(R (R Z4002 u76 76) u100 100),(R (R Z4002 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨Z194,(R Z4335 u107 107),Z194,Z194⟩,⟨(R u71 Z1169 71),(R Z5346 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2257,Z6755,Z2257,Z2257⟩,⟨Z3359,(R Z7255 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4560,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R Z1471 u30 30),Z5482,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2567,(R Z6846 u28 28),Z2567,Z2567⟩,⟨Z3595,(R Z7434 u28 28),Z3595,Z3595⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R Z4800 u76 76),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z806 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1659,Z5639,Z1659,Z1659⟩,⟨Z2731,Z6964,Z2731,Z2731⟩,⟨Z3805,(R Z7590 u28 28),Z3805,Z3805⟩⟩,⟨⟨Z1038,(R Z5213 u107 107),Z1038,Z1038⟩,⟨(R u104 (R u102 Z1963 102) 104),Z6030,(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨Z2965,Z7105,Z2965,Z2965⟩,⟨(R Z4032 u76 76),Z7838,(R Z4032 u76 76),(R Z4032 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4190 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1049,Z5225,Z1049,Z1049⟩,⟨(R u7 Z1992 7),Z6183,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7116,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4347,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1177,(R (R (R Z5354 u90 90) u100 100) u107 107),Z1177,Z1177⟩,⟨Z2262,Z6761,Z2262,Z2262⟩,⟨Z3382,Z7272,Z3382,Z3382⟩⟩,⟨⟨Z551,Z4572,Z551,Z551⟩,⟨Z1478,Z5501,Z1478,Z1478⟩,⟨Z2581,Z6854,Z2581,Z2581⟩,⟨Z3611,(R Z7446 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u1 Z814 1),(R Z4808 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1689 65),(R (R Z5663 u100 100) u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2744,Z6976,Z2744,Z2744⟩,⟨Z3824,(R Z7596 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4239,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1082,(R Z5254 u100 100),Z1082,Z1082⟩,⟨(R u121 Z2128 121),Z6426,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3071,Z7168,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z328 71),(R Z4388 u107 107),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),(R (R Z5388 u90 90) u107 107),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2330,Z6787,Z2330,Z2330⟩,⟨Z3443,Z7305,Z3443,Z3443⟩⟩,⟨⟨Z641,Z4627,Z641,Z641⟩,⟨Z1554,(R Z5530 u100 100),Z1554,Z1554⟩,⟨Z2620,Z6884,Z2620,Z2620⟩,⟨Z3647,Z7490,Z3647,Z3647⟩⟩,⟨⟨(R u20 Z877 20),(R Z4832 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1746,(R Z5694 u100 100),Z1746,Z1746⟩,⟨Z2837,Z7040,Z2837,Z2837⟩,⟨Z3864,(R Z7646 u28 28),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4276 u90 90),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,Z5299,Z1108,Z1108⟩,⟨Z2186,Z6720,Z2186,Z2186⟩,⟨(R u62 Z3181 62),Z7198,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4432,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1365 u28 28),Z5426,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u48 Z2408 48),Z6810,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3515,(R Z7359 u28 28),Z3515,Z3515⟩⟩,⟨⟨(R u7 Z707 7),Z4696,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 Z1592 127),Z5573,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2655,Z6902,Z2655,Z2655⟩,⟨Z3719,Z7516,Z3719,Z3719⟩⟩,⟨⟨(R u20 Z926 20),(R (R Z4868 u76 76) u107 107),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R (R Z1816 u100 100) u103 103) u107 107),Z5779,(R (R (R Z1816 u100 100) u103 103) u107 107),(R (R (R Z1816 u100 100) u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2914 104) 120),Z7062,(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩,⟨(R (R Z3988 u76 76) u90 90),Z7721,(R (R Z3988 u76 76) u90 90),(R (R Z3988 u76 76) u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4314,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R (R Z5328 u90 90) u100 100),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2246,Z6744,Z2246,Z2246⟩,⟨Z3321,(R Z7228 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z4476 u100 100),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨Z1427,(R Z5452 u100 100),Z1427,Z1427⟩,⟨(R u121 Z2538 121),Z6832,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3568,Z7409,Z3568,Z3568⟩⟩,⟨⟨(R u71 Z746 71),(R Z4782 u76 76),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,Z5615,Z1638,Z1638⟩,⟨(R u20 Z2681 20),(R Z6936 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,⟨Z3776,Z7566,Z3776,Z3776⟩⟩,⟨⟨(R u20 Z983 20),(R (R Z5196 u90 90) u100 100),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨Z1897,Z5855,Z1897,Z1897⟩,⟨(R u121 Z2949 121),(R Z7085 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4014 u76 76) u107 107),(R Z7766 u28 28),(R (R Z4014 u76 76) u107 107),(R (R Z4014 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4199,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1054,(R Z5235 u100 100),Z1054,Z1054⟩,⟨(R u7 Z1997 7),Z6245,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3020 57),Z7122,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z247,Z4352,Z247,Z247⟩,⟨(R u20 Z1194 20),(R (R Z5359 u90 90) u100 100),(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6765,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,⟨Z3388,Z7282,Z3388,Z3388⟩⟩,⟨⟨Z559,Z4584,Z559,Z559⟩,⟨Z1487,(R Z5512 u107 107),Z1487,Z1487⟩,⟨Z2586,Z6863,Z2586,Z2586⟩,⟨Z3615,Z7454,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4814 u76 76) u100 100),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),(R Z5668 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,Z6986,Z2761,Z2761⟩,⟨Z3835,Z7612,Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4255 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1089,Z5271,Z1089,Z1089⟩,⟨Z2151,Z6602,Z2151,Z2151⟩,⟨(R (R Z3097 u28 28) u64 64),(R Z7178 u28 28),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4400,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1280 121),(R Z5395 u90 90),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2342 u125 125),Z6793,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3451,Z7313,Z3451,Z3451⟩⟩,⟨⟨(R Z649 u78 78),Z4636,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1574,Z5546,Z1574,Z1574⟩,⟨Z2632,Z6888,Z2632,Z2632⟩,⟨Z3661,Z7497,Z3661,Z3661⟩⟩,⟨⟨Z897,(R (R Z4839 u76 76) u100 100),Z897,Z897⟩,⟨Z1758,(R Z5703 u100 100),Z1758,Z1758⟩,⟨(R (R Z2850 u56 56) u63 63),Z7044,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩,⟨Z3874,(R Z7689 u28 28),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4283 u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1116,Z5308,Z1116,Z1116⟩,⟨Z2198,Z6725,Z2198,Z2198⟩,⟨(R u126 Z3209 126),Z7204,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4439,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1372,(R Z5434 u107 107),Z1372,Z1372⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6815,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,⟨Z3524,Z7377,Z3524,Z3524⟩⟩,⟨⟨(R u7 Z716 7),Z4716,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u127 Z1598 127),(R Z5588 u100 100),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨Z2662,Z6915,Z2662,Z2662⟩,⟨Z3737,(R Z7523 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4874 u76 76) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1822,(R Z5792 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2936 57),Z7070,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z3993 u76 76),(R Z7737 u28 28),(R Z3993 u76 76),(R Z3993 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z4319,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨(R u7 Z1148 7),(R Z5335 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2250,Z6748,Z2250,Z2250⟩,⟨Z3337,Z7244,Z3337,Z3337⟩⟩,⟨⟨Z515,(R Z4484 u100 100),Z515,Z515⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5468,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2547 121),Z6837,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3574,Z7417,Z3574,Z3574⟩⟩,⟨⟨Z754,(R (R (R Z4787 u76 76) u90 90) u100 100),Z754,Z754⟩,⟨Z1646,(R Z5621 u107 107),Z1646,Z1646⟩,⟨Z2694,Z6942,Z2694,Z2694⟩,⟨Z3783,(R Z7578 u28 28),Z3783,Z3783⟩⟩,⟨⟨(R (R u20 Z994 20) u28 28),(R Z5202 u90 90),(R (R u20 Z994 20) u28 28),(R (R u20 Z994 20) u28 28)⟩,⟨(R Z1923 u103 103),Z5962,(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u121 Z2955 121),Z7095,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R Z4019 u76 76),Z7792,(R Z4019 u76 76),(R Z4019 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4207 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1067,Z5241,Z1067,Z1067⟩,⟨(R u57 Z2095 57),Z6326,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3033 57),(R Z7131 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u102 Z292 102),Z4371,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u120 Z1217 120),(R Z5376 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2310,Z6772,Z2310,Z2310⟩,⟨Z3425,Z7294,Z3425,Z3425⟩⟩,⟨⟨(R Z572 u28 28),(R Z4600 u107 107),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1497 u125 125),Z5517,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2602,Z6868,Z2602,Z2602⟩,⟨Z3620,Z7466,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z849 65),(R Z4820 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1704 65),(R (R Z5675 u100 100) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6999 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z3841,Z7620,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4260 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1098 u30 30),(R Z5277 u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R Z2162 u46 46),Z6695,(R Z2162 u46 46),(R Z2162 u46 46)⟩,⟨Z3117,Z7188,Z3117,Z3117⟩⟩,⟨⟨(R u7 Z342 7),Z4408,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1312 u28 28),(R Z5408 u90 90),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R u126 Z2380 126),Z6799,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3456,Z7326,Z3456,Z3456⟩⟩,⟨⟨(R u14 Z654 14),Z4675,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1581,(R Z5553 u107 107),Z1581,Z1581⟩,⟨Z2638,Z6892,Z2638,Z2638⟩,⟨Z3670,(R Z7502 u28 28),Z3670,Z3670⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4844 u76 76) u100 100),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1773,(R Z5759 u107 107),Z1773,Z1773⟩,⟨(R u120 Z2855 120),Z7051,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨Z3878,(R Z7695 u28 28),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4294 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u118 118),(R Z5317 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2210,Z6732,Z2210,Z2210⟩,⟨(R u127 Z3256 127),Z7216,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u14 Z452 14),Z4450,(R u14 Z452 14),(R u14 Z452 14)⟩,⟨Z1376,Z5439,Z1376,Z1376⟩,⟨(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R Z6819 u28 28),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64),(R (R u48 (R (R Z2478 u40 40) u46 46) 48) u64 64)⟩,⟨Z3531,Z7387,Z3531,Z3531⟩⟩,⟨⟨(R u7 Z723 7),(R Z4771 u76 76),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5593 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2666,(R Z6922 u28 28),Z2666,Z2666⟩,⟨Z3756,(R Z7529 u28 28),Z3756,Z3756⟩⟩,⟨⟨Z969,(R Z4890 u76 76),Z969,Z969⟩,⟨Z1832,(R Z5805 u107 107),Z1832,Z1832⟩,⟨(R u57 Z2941 57),Z7074,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨(R Z3998 u76 76),(R Z7747 u28 28),(R Z3998 u76 76),(R Z3998 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u72 72) u76 76) u100 100),Z4331,(R (R (R Z189 u72 72) u76 76) u100 100),(R (R (R Z189 u72 72) u76 76) u100 100)⟩,⟨(R u71 Z1163 71),(R Z5342 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u48 Z2254 48),Z6752,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3352,(R Z7251 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R Z540 u76 76),(R Z4506 u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1461,(R Z5475 u107 107),Z1461,Z1461⟩,⟨Z2556,(R Z6842 u28 28),Z2556,Z2556⟩,⟨Z3591,Z7427,Z3591,Z3591⟩⟩,⟨⟨(R u48 (R u14 Z774 14) 48),(R (R Z4795 u76 76) u90 90),(R u48 (R u14 Z774 14) 48),(R u48 (R u14 Z774 14) 48)⟩,⟨(R Z1656 u128 128),Z5628,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2719,Z6955,Z2719,Z2719⟩,⟨Z3789,Z7586,Z3789,Z3789⟩⟩,⟨⟨Z1028,Z5209,Z1028,Z1028⟩,⟨(R u102 Z1957 102),Z6001,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u121 Z2962 121),Z7100,(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R Z4028 u76 76),Z7814,(R Z4028 u76 76),(R Z4028 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4224,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1075,(R Z5248 u100 100),Z1075,Z1075⟩,⟨(R u121 Z2115 121),Z6378,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3048 121),Z7150,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4383,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u57 Z1239 57),(R (R Z5382 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2319 u46 46),Z6782,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3433,Z7299,Z3433,Z3433⟩⟩,⟨⟨(R u14 Z609 14),(R Z4608 u107 107),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u126 Z1535 126),(R Z5524 u100 100),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2612 u118 118),Z6878,(R Z2612 u118 118),(R Z2612 u118 118)⟩,⟨Z3641,Z7477,Z3641,Z3641⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4826 u76 76) u100 100),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1734 u38 38),(R Z5682 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u62 Z2781 62),Z7031,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3860,Z7628,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4266 u90 90) u100 100),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1103,Z5287,Z1103,Z1103⟩,⟨Z2177,Z6716,Z2177,Z2177⟩,⟨(R Z3123 u128 128),(R Z7192 u28 28),(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4422 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1358,(R Z5419 u100 100),Z1358,Z1358⟩,⟨(R u48 Z2402 48),Z6806,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3503,Z7347,Z3503,Z3503⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z4685,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨(R u127 Z1588 127),Z5560,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨Z2645,Z6897,Z2645,Z2645⟩,⟨Z3712,(R Z7512 u28 28),Z3712,Z3712⟩⟩,⟨⟨(R u20 Z918 20),(R Z4862 u76 76),(R u20 Z918 20),(R u20 Z918 20)⟩,⟨Z1790,Z5766,Z1790,Z1790⟩,⟨(R u127 Z2866 127),Z7057,(R u127 Z2866 127),(R u127 Z2866 127)⟩,⟨Z3942,Z7712,Z3942,Z3942⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4300 u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5322 u90 90),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2242,Z6737,Z2242,Z2242⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7221,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),Z4462,(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨Z1390,(R Z5446 u100 100),Z1390,Z1390⟩,⟨(R u57 Z2509 57),Z6827,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3550,(R Z7401 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u71 Z739 71),(R Z4776 u76 76),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1633,Z5609,Z1633,Z1633⟩,⟨Z2674,Z6928,Z2674,Z2674⟩,⟨Z3762,Z7548,Z3762,Z3762⟩⟩,⟨⟨(R u20 Z976 20),(R Z4899 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1842,Z5826,Z1842,Z1842⟩,⟨(R u57 Z2945 57),Z7079,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R (R Z4004 u76 76) u100 100),(R Z7753 u28 28),(R (R Z4004 u76 76) u100 100),(R (R Z4004 u76 76) u100 100)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4336 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),(R Z5347 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,Z6756,Z2258,Z2258⟩,⟨Z3372,Z7259,Z3372,Z3372⟩⟩,⟨⟨(R Z545 u107 107),Z4567,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1472 u30 30),Z5486,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2572,(R Z6847 u28 28),Z2572,Z2572⟩,⟨Z3596,Z7437,Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u112 112),(R (R Z4801 u76 76) u100 100),(R (R (R Z808 u72 72) u78 78) u112 112),(R (R (R Z808 u72 72) u78 78) u112 112)⟩,⟨(R u1 Z1663 1),Z5641,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z6965,Z2735,Z2735⟩,⟨Z3806,(R Z7591 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z1041,Z5216,Z1041,Z1041⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6074,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7106,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R Z4036 u76 76),Z7849,(R Z4036 u76 76),(R Z4036 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4191 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1050,Z5227,Z1050,Z1050⟩,⟨(R u7 Z1993 7),Z6202,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4348,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1182,(R (R Z5355 u90 90) u100 100),Z1182,Z1182⟩,⟨(R (R (R Z2289 u100 100) u107 107) u112 112),Z6762,(R (R (R Z2289 u100 100) u107 107) u112 112),(R (R (R Z2289 u100 100) u107 107) u112 112)⟩,⟨Z3384,Z7279,Z3384,Z3384⟩⟩,⟨⟨Z553,Z4575,Z553,Z553⟩,⟨Z1481,Z5504,Z1481,Z1481⟩,⟨Z2582,Z6856,Z2582,Z2582⟩,⟨Z3612,(R Z7447 u28 28),Z3612,Z3612⟩⟩,⟨⟨(R u1 Z817 1),(R Z4809 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1692 65),(R Z5664 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2745,Z6978,Z2745,Z2745⟩,⟨Z3825,Z7599,Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4247,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1083,(R Z5256 u100 100),Z1083,Z1083⟩,⟨(R Z2131 u107 107),Z6435,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R Z3092 u64 64),Z7172,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4390,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1276 121),(R Z5391 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2332,Z6789,Z2332,Z2332⟩,⟨Z3445,Z7308,Z3445,Z3445⟩⟩,⟨⟨Z644,Z4630,Z644,Z644⟩,⟨Z1555,(R Z5542 u107 107),Z1555,Z1555⟩,⟨Z2623,Z6885,Z2623,Z2623⟩,⟨Z3649,(R Z7491 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u20 Z879 20),(R Z4833 u76 76),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u102 Z1755 102),(R Z5696 u100 100),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2838,Z7041,Z2838,Z2838⟩,⟨Z3866,(R Z7650 u28 28),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4278 u90 90) u107 107),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1110,Z5301,Z1110,Z1110⟩,⟨Z2187,(R Z6721 u28 28),Z2187,Z2187⟩,⟨(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z7199,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4434 u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1366 u28 28),Z5429,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2412,Z6811,Z2412,Z2412⟩,⟨Z3519,Z7364,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z710 7),Z4702,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 Z1594 127),Z5575,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨Z2658,Z6903,Z2658,Z2658⟩,⟨Z3722,Z7518,Z3722,Z3722⟩⟩,⟨⟨Z943,(R (R Z4870 u76 76) u107 107),Z943,Z943⟩,⟨(R (R Z1817 u103 103) u107 107),Z5781,(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,⟨(R u120 (R u104 Z2923 104) 120),Z7064,(R u120 (R u104 Z2923 104) 120),(R u120 (R u104 Z2923 104) 120)⟩,⟨(R Z3990 u76 76),Z7727,(R Z3990 u76 76),(R Z3990 u76 76)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4315,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5330 u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u48 Z2247 48),Z6745,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3326,Z7232,Z3326,Z3326⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z4478 u100 100) u107 107),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5464 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2541 121),Z6833,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3569,Z7412,Z3569,Z3569⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4784 u76 76) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,(R Z5617 u107 107),Z1640,Z1640⟩,⟨(R u20 Z2682 20),Z6938,(R u20 Z2682 20),(R u20 Z2682 20)⟩,⟨Z3778,(R Z7568 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u20 Z986 20),(R Z5198 u90 90),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u102 Z1902 102),Z5858,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u121 Z2951 121),Z7089,(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R Z4015 u76 76) u107 107),(R Z7768 u28 28),(R (R Z4015 u76 76) u107 107),(R (R Z4015 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4200,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1058,Z5237,Z1058,Z1058⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u57 Z3021 57),Z7124,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u14 Z261 14),Z4356,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1206 u56 56),(R (R Z5361 u90 90) u100 100),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),Z6766,(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112),(R (R (R (R Z2293 u76 76) u100 100) u107 107) u112 112)⟩,⟨Z3390,Z7288,Z3390,Z3390⟩⟩,⟨⟨Z561,(R Z4591 u107 107),Z561,Z561⟩,⟨Z1490,Z5513,Z1490,Z1490⟩,⟨Z2589,Z6865,Z2589,Z2589⟩,⟨Z3616,Z7455,Z3616,Z3616⟩⟩,⟨⟨(R u65 Z843 65),(R Z4816 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),(R Z5670 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,Z6988,Z2764,Z2764⟩,⟨Z3837,Z7614,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4256 u90 90),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1092,Z5272,Z1092,Z1092⟩,⟨(R Z2157 u46 46),Z6614,(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨Z3105,Z7180,Z3105,Z3105⟩⟩,⟨⟨(R u7 Z337 7),Z4403,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1282 u90 90),(R Z5403 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2344 u125 125),Z6794,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3452,Z7314,Z3452,Z3452⟩⟩,⟨⟨(R Z650 u78 78),Z4643,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1577 u63 63),Z5547,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2634,Z6889,Z2634,Z2634⟩,⟨Z3663,Z7499,Z3663,Z3663⟩⟩,⟨⟨Z909,(R (R (R Z4840 u76 76) u100 100) u107 107),Z909,Z909⟩,⟨(R Z1762 u100 100),(R Z5755 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2851 u63 63),Z7045,(R Z2851 u63 63),(R Z2851 u63 63)⟩,⟨Z3875,(R Z7690 u28 28),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4284 u90 90),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1119,(R Z5313 u90 90),Z1119,Z1119⟩,⟨Z2200,Z6727,Z2200,Z2200⟩,⟨(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R Z7205 u28 28),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4446,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1373,Z5435,Z1373,Z1373⟩,⟨(R u48 Z2461 48),Z6816,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3525,Z7379,Z3525,Z3525⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4768 u76 76) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1600,(R (R Z5589 u100 100) u107 107),Z1600,Z1600⟩,⟨Z2663,Z6918,Z2663,Z2663⟩,⟨Z3739,(R Z7524 u28 28),Z3739,Z3739⟩⟩,⟨⟨(R Z966 u84 84),(R Z4877 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1826,(R Z5794 u107 107),Z1826,Z1826⟩,⟨(R u57 Z2938 57),Z7071,(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨(R Z3994 u76 76),(R Z7739 u28 28),(R Z3994 u76 76),(R Z3994 u76 76)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z4322 u100 100),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨(R u7 Z1149 7),(R Z5336 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2251,Z6749,Z2251,Z2251⟩,⟨Z3339,Z7245,Z3339,Z3339⟩⟩,⟨⟨Z518,(R Z4492 u100 100),Z518,Z518⟩,⟨(R (R Z1445 u76 76) u84 84),Z5469,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2548 121),(R Z6839 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3575,Z7419,Z3575,Z3575⟩⟩,⟨⟨Z758,(R (R (R Z4790 u76 76) u90 90) u107 107),Z758,Z758⟩,⟨Z1649,(R Z5623 u107 107),Z1649,Z1649⟩,⟨(R u120 Z2697 120),Z6948,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3784,Z7581,Z3784,Z3784⟩⟩,⟨⟨(R (R u20 Z996 20) u28 28),(R Z5203 u90 90),(R (R u20 Z996 20) u28 28),(R (R u20 Z996 20) u28 28)⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5963,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u121 Z2956 121),Z7096,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R Z4020 u76 76),Z7799,(R Z4020 u76 76),(R Z4020 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4215,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1070,Z5242,Z1070,Z1070⟩,⟨(R u57 Z2097 57),Z6335,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3034 57),(R Z7133 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4372,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u120 Z1223 120),(R Z5377 u90 90),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2313,Z6773,Z2313,Z2313⟩,⟨Z3427,Z7295,Z3427,Z3427⟩⟩,⟨⟨Z599,(R Z4602 u107 107),Z599,Z599⟩,⟨(R Z1498 u125 125),Z5519,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R Z2607 u118 118),Z6871,(R Z2607 u118 118),(R Z2607 u118 118)⟩,⟨Z3632,Z7470,Z3632,Z3632⟩⟩,⟨⟨(R u65 Z851 65),(R Z4821 u76 76),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1706,(R (R Z5676 u100 100) u107 107),Z1706,Z1706⟩,⟨(R (R Z2770 u118 118) u125 125),Z7003,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z3854,Z7621,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4262 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1099,(R Z5279 u107 107),Z1099,Z1099⟩,⟨Z2164,Z6713,Z2164,Z2164⟩,⟨(R Z3118 u128 128),Z7189,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨Z387,Z4414,Z387,Z387⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5410 u90 90),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 (R u102 Z2382 102) 126),Z6800,(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3458,Z7328,Z3458,Z3458⟩⟩,⟨⟨(R u14 Z657 14),Z4676,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1582,(R Z5554 u107 107),Z1582,Z1582⟩,⟨Z2639,Z6893,Z2639,Z2639⟩,⟨Z3707,Z7504,Z3707,Z3707⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R (R Z4845 u76 76) u100 100),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1777,Z5762,Z1777,Z1777⟩,⟨(R u127 (R u120 Z2856 120) 127),Z7054,(R u127 (R u120 Z2856 120) 127),(R u127 (R u120 Z2856 120) 127)⟩,⟨Z3879,(R Z7696 u28 28),Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,(R Z4295 u90 90),Z88,Z88⟩,⟨(R Z1127 u118 118),(R (R Z5318 u90 90) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2212,Z6733,Z2212,Z2212⟩,⟨(R u127 Z3257 127),(R Z7217 u28 28),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u14 Z453 14),Z4451,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1377,Z5441,Z1377,Z1377⟩,⟨(R (R u48 (R Z2479 u40 40) 48) u64 64),Z6820,(R (R u48 (R Z2479 u40 40) 48) u64 64),(R (R u48 (R Z2479 u40 40) 48) u64 64)⟩,⟨Z3533,Z7393,Z3533,Z3533⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4772 u76 76) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5594 u100 100),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2668,Z6924,Z2668,Z2668⟩,⟨Z3758,(R Z7530 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u20 Z971 20),(R Z4892 u76 76),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1833,(R Z5807 u107 107),Z1833,Z1833⟩,⟨(R u57 Z2942 57),Z7075,(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z3999 u76 76),(R Z7750 u28 28),(R Z3999 u76 76),(R Z3999 u76 76)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u72 72) u84 84) u100 100),Z4332,(R (R (R Z190 u72 72) u84 84) u100 100),(R (R (R Z190 u72 72) u84 84) u100 100)⟩,⟨(R u71 Z1165 71),(R (R Z5343 u90 90) u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u48 Z2255 48),Z6753,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3353,(R Z7253 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R Z4508 u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1469 u30 30),(R Z5476 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2560,(R Z6844 u28 28),Z2560,Z2560⟩,⟨Z3593,Z7428,Z3593,Z3593⟩⟩,⟨⟨(R u48 Z777 48),(R (R Z4797 u76 76) u90 90),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R Z1657 u128 128),Z5630,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2722,Z6960,Z2722,Z2722⟩,⟨Z3801,(R Z7588 u28 28),Z3801,Z3801⟩⟩,⟨⟨Z1030,(R Z5210 u100 100),Z1030,Z1030⟩,⟨(R u102 Z1959 102),Z6006,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u121 Z2963 121),Z7101,(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R Z4030 u76 76),Z7828,(R Z4030 u76 76),(R Z4030 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4234,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1076,(R (R Z5249 u100 100) u107 107),Z1076,Z1076⟩,⟨(R u121 Z2117 121),(R Z6409 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7154,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u71 Z324 71),Z4384,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),(R (R Z5384 u90 90) u107 107),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2320 u46 46),(R Z6783 u28 28),(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3434,Z7300,Z3434,Z3434⟩⟩,⟨⟨Z625,(R Z4614 u107 107),Z625,Z625⟩,⟨(R u126 Z1541 126),(R Z5526 u100 100),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,Z6879,Z2613,Z2613⟩,⟨Z3642,Z7478,Z3642,Z3642⟩⟩,⟨⟨Z859,(R Z4828 u76 76),Z859,Z859⟩,⟨(R Z1735 u38 38),(R Z5683 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u62 Z2790 62),Z7032,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3861,(R Z7633 u28 28),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4267 u90 90) u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1104,Z5288,Z1104,Z1104⟩,⟨Z2180,Z6717,Z2180,Z2180⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7194,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4423 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1362 u28 28),Z5421,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u48 Z2403 48),Z6807,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3505,Z7351,Z3505,Z3505⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z4687,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨(R u127 Z1589 127),Z5562,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2646,Z6898,Z2646,Z2646⟩,⟨Z3713,Z7513,Z3713,Z3713⟩⟩,⟨⟨(R u20 Z919 20),(R Z4863 u76 76),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1791,Z5774,Z1791,Z1791⟩,⟨(R u127 Z2869 127),(R Z7058 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩,⟨(R Z3983 u76 76),Z7714,(R Z3983 u76 76),(R Z3983 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4306 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5323 u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u48 Z2243 48),(R Z6738 u28 28),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z7223,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩,⟨⟨(R (R Z488 u76 76) u78 78),Z4463,(R (R Z488 u76 76) u78 78),(R (R Z488 u76 76) u78 78)⟩,⟨Z1391,(R Z5448 u100 100),Z1391,Z1391⟩,⟨(R u57 Z2512 57),(R Z6829 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3563,Z7404,Z3563,Z3563⟩⟩,⟨⟨(R u71 Z740 71),(R Z4778 u76 76),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1634,Z5611,Z1634,Z1634⟩,⟨(R u20 Z2675 20),Z6932,(R u20 Z2675 20),(R u20 Z2675 20)⟩,⟨Z3763,Z7550,Z3763,Z3763⟩⟩,⟨⟨(R u20 Z977 20),(R Z5193 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨Z1871,Z5828,Z1871,Z1871⟩,⟨(R u57 Z2946 57),Z7080,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4010 u76 76),(R Z7757 u28 28),(R Z4010 u76 76),(R Z4010 u76 76)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4338,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z5348 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u48 Z2259 48),Z6757,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3373,Z7265,Z3373,Z3373⟩⟩,⟨⟨Z547,Z4568,Z547,Z547⟩,⟨Z1474,Z5494,Z1474,Z1474⟩,⟨Z2573,Z6849,Z2573,Z2573⟩,⟨Z3608,Z7438,Z3608,Z3608⟩⟩,⟨⟨(R (R (R Z809 u72 72) u76 76) u112 112),(R Z4803 u76 76),(R (R (R Z809 u72 72) u76 76) u112 112),(R (R (R Z809 u72 72) u76 76) u112 112)⟩,⟨(R u1 Z1666 1),Z5643,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2740,Z6967,Z2740,Z2740⟩,⟨Z3808,(R Z7593 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z1044,Z5218,Z1044,Z1044⟩,⟨(R u102 Z1968 102),Z6111,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7107,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4042 u76 76),Z7851,(R Z4042 u76 76),(R Z4042 u76 76)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33051 ok33051)
