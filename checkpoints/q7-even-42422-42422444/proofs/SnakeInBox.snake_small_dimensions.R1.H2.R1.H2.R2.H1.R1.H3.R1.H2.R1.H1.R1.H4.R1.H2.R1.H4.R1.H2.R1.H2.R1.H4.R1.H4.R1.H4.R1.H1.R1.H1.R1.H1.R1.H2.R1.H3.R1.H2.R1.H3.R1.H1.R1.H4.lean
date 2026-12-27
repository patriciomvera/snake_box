import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1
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
private def s24643 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008889885857742872) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 1026932871938015304) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12544308438262509879364) (lf 828743704692031500) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3326223)) (node (node (lf 79174032212100) (lf 112163071557696) (lf 79174032212100) (lf 79174032212100)) (node (lf 11437260579116744491030) (lf 1117012562409242714) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 53332690034767) (lf 747678905225494548) (lf 53332690034767) (lf 53332690034767)) (lf 3227975)) (node (node (lf 12013707411) (lf 126450682724392) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028272) (lf 134701180649508) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 999907975236206614) (lf 1892581) (lf 1892581)) (lf 3219847)) (node (node (lf 14966841503) (lf 100060390408244) (lf 14966841503) (lf 14966841503)) (node (lf 99740291179273090748661770) (lf 765686706262425608) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 17114800375) (lf 107764488454212) (lf 17114800375) (lf 17114800375)) (lf 9329000488))) (node (node (node (lf 1335431) (lf 12885426216) (lf 1335431) (lf 1335431)) (node (lf 11745468587) (lf 8412670172889455689804) (lf 11745468587) (lf 11745468587)) (node (lf 135254830104774) (lf 7305604284502109274124) (lf 135254830104774) (lf 135254830104774)) (lf 3178785)) (node (node (lf 95117487743109) (lf 17046683720) (lf 95117487743109) (lf 95117487743109)) (node (lf 106115288719513) (lf 134699301388296) (lf 106115288719513) (lf 106115288719513)) (node (lf 53332690051105) (lf 909828289731313684) (lf 53332690051105) (lf 53332690051105)) (lf 3473749)) (node (node (lf 116558434312338) (lf 1008922871206674472) (lf 116558434312338) (lf 116558434312338)) (node (lf 13624713411) (lf 134703328297008) (lf 13624713411) (lf 13624713411)) (node (lf 7315693613) (lf 882793492458635296) (lf 7315693613) (lf 7315693613)) (lf 9060024331)) (node (node (lf 1335331) (lf 1144026463994478644) (lf 1335331) (lf 1335331)) (node (lf 13758980293) (lf 828750301493461000) (lf 13758980293) (lf 13758980293)) (lf 2039993) (lf 139646432870411))) (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (node (lf 103915460010125) (lf 1117004865827848268) (lf 103915460010125) (lf 103915460010125)) (node (lf 50033349713947) (lf 828755799320117260) (lf 50033349713947) (lf 50033349713947)) (lf 3260715)) (node (node (lf 1433745) (lf 123159932829786) (lf 1433745) (lf 1433745)) (node (lf 12013887643) (lf 1103503963892465676) (lf 12013887643) (lf 12013887643)) (node (lf 106993846205060452603936802) (lf 738678302235164694) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3391845)) (node (node (lf 1261025489527685140) (lf 819749693805723692) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 55531042086981) (lf 1103503967784779846) (lf 55531042086981) (lf 55531042086981)) (node (lf 1007667) (lf 882795691481890852) (lf 1007667) (lf 1007667)) (lf 11543085067)) (node (node (lf 1351717) (lf 1035953265466703924) (lf 1351717) (lf 1351717)) (node (lf 7449862223) (lf 7453232278088559411208) (lf 7449862223) (lf 7449862223)) (lf 14093884496544365527102) (lf 1008926172627337306))) (node (node (node (lf 73735) (lf 15435874356) (lf 73735) (lf 73735)) (node (lf 1466419) (lf 1035944469642133588) (lf 1466419) (lf 1466419)) (node (lf 999919527894007962) (lf 81371242610708) (lf 999919527894007962) (lf 999919527894007962)) (lf 3522869)) (node (node (lf 2214731785) (lf 136354877866086) (lf 2214731785) (lf 2214731785)) (node (lf 12953575599) (lf 16443179030) (lf 12953575599) (lf 12953575599)) (node (lf 125909316706469) (lf 882798990016725014) (lf 125909316706469) (lf 125909316706469)) (lf 3285391)) (node (node (lf 1302559) (lf 8486457131592242069548) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8190984947447971807240) (lf 1630279) (lf 1630279)) (node (lf 2007157) (lf 999900283486847014) (lf 2007157) (lf 2007157)) (lf 15033491552)) (node (node (lf 125355869642914) (lf 9150620988537844842550) (lf 125355869642914) (lf 125355869642914)) (node (lf 6107586627) (lf 101164197462024) (lf 6107586627) (lf 6107586627)) (lf 3547567) (lf 116558433779736)))) (node (node (node (node (lf 286731) (lf 9150503878454858579992) (lf 286731) (lf 286731)) (node (lf 8486322024707295297670) (lf 116555346772040) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12544308438262509764628) (lf 7453151215494289850380) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 3162391)) (node (node (lf 106507) (lf 126456722931776) (lf 106507) (lf 106507)) (node (lf 11437512784544503480342) (lf 9150612004428334268512) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321435) (lf 7453232284685629177876) (lf 15101321435) (lf 15101321435)) (lf 3457353)) (node (node (lf 945853788618653843) (lf 1116992771199516712) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 106115691421881) (lf 1103475378334548006) (lf 106115691421881) (lf 106115691421881)) (node (lf 16644882660) (lf 6125057710773940551712) (lf 16644882660) (lf 16644882660)) (lf 3441021)) (node (node (lf 10625612834976808763408) (lf 112155286896692) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 8043708269824413548682) (lf 891787497707847688) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 17114783975) (lf 954857688062918700))) (node (node (node (lf 1597579) (lf 14630469672) (lf 1597579) (lf 1597579)) (node (lf 1417261) (lf 9371900864724097204300) (lf 1417261) (lf 1417261)) (node (lf 2040033) (lf 720652909414711308) (lf 2040033) (lf 2040033)) (lf 3195173)) (node (node (lf 918813498284261508) (lf 125358016593996) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 136352328261814) (lf 1103473177297993736) (lf 136352328261814) (lf 136352328261814)) (node (lf 193520556802080) (lf 7453367392674450538516) (lf 193520556802080) (lf 193520556802080)) (lf 3391835)) (node (node (lf 30238247673875) (lf 1008926169741606952) (lf 30238247673875) (lf 30238247673875)) (node (lf 14161600707) (lf 16442572848) (lf 14161600707) (lf 14161600707)) (node (lf 69826438291535) (lf 891813892027105312) (lf 69826438291535) (lf 69826438291535)) (lf 10200743947)) (node (node (lf 2886000675) (lf 1035944469373550644) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 7453205256490795139080) (lf 121509793849485) (lf 121509793849485)) (lf 1007725) (lf 112159246352456))) (node (node (node (lf 9463472261) (lf 126455380754476) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 8412697198885266473044) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 104576584816600607743361050) (lf 891789696731316236) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3440941)) (node (node (lf 1695883) (lf 136354072559706) (lf 1695883) (lf 1695883)) (node (lf 103366039781530) (lf 1103473178103300116) (lf 103366039781530) (lf 103366039781530)) (node (lf 15504007363) (lf 882793492458504214) (lf 15504007363) (lf 15504007363)) (lf 3539301)) (node (node (lf 10268876937) (lf 1035922479140732972) (lf 10268876937) (lf 10268876937)) (node (lf 117111747289283) (lf 134705073471582) (lf 117111747289283) (lf 117111747289283)) (node (lf 111830139851395718072385586) (lf 882806693040783396) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 12214255623)) (node (node (lf 29140078370853) (lf 126450951569460) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 7453250292487068925960) (lf 13893198023) (lf 13893198023)) (lf 17114579134) (lf 1035951068658057312))) (node (node (node (lf 1122439) (lf 105565330604086) (lf 1122439) (lf 1122439)) (node (lf 1499315) (lf 1144030862041235540) (lf 1499315) (lf 1499315)) (node (lf 6241869901) (lf 6125039689778361270292) (lf 6241869901) (lf 6241869901)) (lf 3522871)) (node (node (lf 10805715085) (lf 139654620758136) (lf 10805715085) (lf 10805715085)) (node (lf 140200686117039) (lf 16442572822) (lf 140200686117039) (lf 140200686117039)) (node (lf 65428391780423) (lf 7382368278) (lf 65428391780423) (lf 65428391780423)) (lf 3359091)) (node (node (lf 6375612447) (lf 8265123224305089069100) (lf 6375612447) (lf 6375612447)) (node (lf 98531217785703672605851654) (lf 6051198663690790535176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 958517) (lf 8191264187117543702566) (lf 958517) (lf 958517)) (lf 15436144742)) (node (node (lf 125355869642884) (lf 9372062982216054931510) (lf 125355869642884) (lf 125355869642884)) (node (lf 14698586323) (lf 7305793433487435923464) (lf 14698586323) (lf 14698586323)) (lf 3227913) (lf 126454038577176)))) (node (node (node (node (lf 548899) (lf 9150593950447406153752) (lf 548899) (lf 548899)) (node (lf 26940786647049) (lf 125351439925320) (lf 26940786647049) (lf 26940786647049)) (node (lf 14295802005) (lf 738667307118805004) (lf 14295802005) (lf 14295802005)) (lf 3293463)) (node (node (lf 1155211) (lf 13690830920) (lf 1155211) (lf 1155211)) (node (lf 105015642841255) (lf 9372063005305799114848) (lf 105015642841255) (lf 105015642841255)) (node (lf 14967070927) (lf 7231889370199221420052) (lf 14967070927) (lf 14967070927)) (lf 3244363)) (node (node (lf 46732801122309) (lf 125351037042728) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115624304800) (lf 101166210834470) (lf 106115624304800) (lf 106115624304800)) (node (lf 109412288176133265261609002) (lf 7305649331493499338784) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3359103)) (node (node (lf 106113677861009) (lf 139646433034292) (lf 106113677861009) (lf 106113677861009)) (node (lf 981897982089117834) (lf 5903651732698609958920) (lf 981897982089117834) (lf 981897982089117834)) (lf 16577781943) (lf 1116987274648551468))) (node (node (node (lf 7158066364012550996100) (lf 868392) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055082509) (lf 9150566957436944203852) (lf 26941055082509) (lf 26941055082509)) (node (lf 16711852185) (lf 6125057699778824273932) (lf 16711852185) (lf 16711852185)) (lf 3309863)) (node (node (lf 253969) (lf 139651667968076) (lf 253969) (lf 253969)) (node (lf 12819341491) (lf 1103492968507588616) (lf 12819341491) (lf 12819341491)) (node (lf 15101321377) (lf 8191246162823429537812) (lf 15101321377) (lf 15101321377)) (lf 3318163)) (node (node (lf 10256632912558071889926) (lf 123152416636968) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 8338874188302428700867) (lf 134705074077790) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 958563) (lf 8191237162221244547104) (lf 958563) (lf 958563)) (lf 1026904286984699928)) (node (node (lf 11208532131) (lf 1008926169741606964) (lf 11208532131) (lf 11208532131)) (node (lf 121509793800333) (lf 828752500516749320) (lf 121509793800333) (lf 121509793800333)) (lf 2007229) (lf 981896878281670732))) (node (node (node (lf 10000375941) (lf 12214255668) (lf 10000375941) (lf 10000375941)) (node (lf 12819226791) (lf 8412724220483030745172) (lf 12819226791) (lf 12819226791)) (node (lf 121510733373595) (lf 7305793435686459179020) (lf 121510733373595) (lf 121510733373595)) (lf 3211569)) (node (node (lf 1433759) (lf 15033253984) (lf 1433759) (lf 1433759)) (node (lf 12953559213) (lf 1103489670777962516) (lf 12953559213) (lf 12953559213)) (node (lf 55531981545509) (lf 90163174998038) (lf 55531981545509) (lf 55531981545509)) (lf 3391851)) (node (node (lf 12416393353) (lf 7822338316140471222316) (lf 12416393353) (lf 12416393353)) (node (lf 117111747289221) (lf 5903588682303826657288) (lf 117111747289221) (lf 117111747289221)) (node (lf 2007219) (lf 828755801064947750) (lf 2007219) (lf 2007219)) (lf 1105992)) (node (node (lf 29140078338053) (lf 918834386655871030) (lf 29140078338053) (lf 29140078338053)) (node (lf 1843407) (lf 891787497708060680) (lf 1843407) (lf 1843407)) (lf 3252619) (lf 1144039658134208523))) (node (node (node (lf 40134925950981) (lf 119858981978166) (lf 40134925950981) (lf 40134925950981)) (node (lf 1466515) (lf 1008926170412744794) (lf 1466515) (lf 1466515)) (node (lf 15101305051) (lf 7305631310497920057364) (lf 15101305051) (lf 15101305051)) (lf 3350935)) (node (node (lf 1319057) (lf 1035922479140667432) (lf 1319057) (lf 1319057)) (node (lf 17114325175) (lf 101165808132128) (lf 17114325175) (lf 17114325175)) (node (lf 13208400242012120989734) (lf 122058139484182) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3375481)) (node (node (lf 4228112407) (lf 8412724198492798189612) (lf 4228112407) (lf 4228112407)) (node (lf 1035941177349128326) (lf 7231790284410349322248) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 2023543) (lf 104465953177648) (lf 2023543) (lf 2023543)) (lf 16644104312)) (node (node (lf 56628540137507) (lf 8043735284817523802176) (lf 56628540137507) (lf 56628540137507)) (node (lf 1728659) (lf 909801898902110216) (lf 1728659) (lf 1728659)) (lf 3178765) (lf 83566373699608)))) (node (node (node (node (lf 1204357) (lf 1143997876692402200) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 139646433312840) (lf 1400875) (lf 1400875)) (node (lf 1827015) (lf 882782497342144524) (lf 1827015) (lf 1827015)) (lf 3162395)) (node (node (lf 1155085) (lf 15301640264) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311026) (lf 1144050653250650218) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 17114587343) (lf 909808493555744788) (lf 17114587343) (lf 17114587343)) (lf 3490125)) (node (node (lf 117108257235091) (lf 981896874993221672) (lf 117108257235091) (lf 117108257235091)) (node (lf 5033730115) (lf 1103503965637296166) (lf 5033730115) (lf 5033730115)) (node (lf 7315742821) (lf 7231871362397781671968) (lf 7315742821) (lf 7315742821)) (lf 3473791)) (node (node (lf 1008911880453079192) (lf 1026932871938015284) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12249052438445024641036) (lf 6051252706886319079432) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 206716307161204) (lf 119852807651339))) (node (node (node (lf 2483101701) (lf 100067101294636) (lf 2483101701) (lf 2483101701)) (node (lf 11068532857727317475340) (lf 1026932872340865100) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 51133398278219) (lf 828753600296828940) (lf 51133398278219) (lf 51133398278219)) (lf 3522857)) (node (node (lf 9961593097067841011718) (lf 126458065109076) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12685041819) (lf 1103473177566429196) (lf 12685041819) (lf 12685041819)) (node (lf 1859683) (lf 720660604922314774) (lf 1859683) (lf 1859683)) (lf 3490145)) (node (node (lf 18143619768341) (lf 1144039658134208552) (lf 18143619768341) (lf 18143619768341)) (node (lf 46734412128323) (lf 1103492972534120516) (lf 46734412128323) (lf 46734412128323)) (node (lf 974931) (lf 7231871364596804927524) (lf 974931) (lf 974931)) (lf 1143997877296545816)) (node (node (lf 11476983971) (lf 1026943867054456884) (lf 11476983971) (lf 11476983971)) (node (lf 6375989323) (lf 747672308155727880) (lf 6375989323) (lf 6375989323)) (lf 69826438225983) (lf 1008922873824018516))) (node (node (node (lf 13221666949) (lf 14227767348) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132547092496) (lf 8486529211176512684116) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 999920078253867210) (lf 882786895388655636) (lf 999920078253867210) (lf 999920078253867210)) (lf 3391797)) (node (node (lf 1187857) (lf 15301689444) (lf 1187857) (lf 1187857)) (node (lf 1432179870104207390) (lf 134701314785302) (lf 1432179870104207390) (lf 1432179870104207390)) (node (lf 107598678076771388835266596) (lf 101166210138134) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3539307)) (node (node (lf 10404368998033136959498) (lf 9371864818334892130348) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 954875284410613892) (lf 828739306377019400) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1859795) (lf 855785095410728998) (lf 1859795) (lf 1859795)) (lf 14228185172)) (node (node (lf 88255274414891845003001860) (lf 8265123229802647207990) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 123159128408208) (lf 882806691161735176) (lf 123159128408208) (lf 123159128408208)) (lf 3350935) (lf 10200973336))) (node (node (node (lf 79791760533807327459983364) (lf 12214681654) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1499191) (lf 9150612001129799385178) (lf 1499191) (lf 1499191)) (node (lf 15101305037) (lf 828752501322055700) (lf 15101305037) (lf 15101305037)) (lf 3547567)) (node (node (lf 3422724115) (lf 100059182432296) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833759) (lf 1103490771094913056) (lf 140200551833759) (lf 140200551833759)) (node (lf 15503777959) (lf 999903577189629974) (lf 15503777959) (lf 15503777959)) (lf 3473785)) (node (node (lf 12819112095) (lf 9150611975841031946284) (lf 12819112095) (lf 12819112095)) (node (lf 180324806459400) (lf 666607519023661064) (lf 180324806459400) (lf 180324806459400)) (node (lf 8523800679) (lf 909834881834975280) (lf 8523800679) (lf 8523800679)) (lf 100059182333963)) (node (node (lf 10847144912192639614982) (lf 9371900858127027437632) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 51132995625029) (lf 6051198665889813790732) (lf 51132995625029) (lf 51132995625029)) (lf 3211535) (lf 8265006119719660945432))))) (node (node (node (node (node (lf 155653) (lf 1026904284635660312) (lf 155653) (lf 155653)) (node (lf 1035923583015338118) (lf 112157300195400) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12544308438262509879316) (lf 7010429357724455305228) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3178773)) (node (node (lf 83572078723204) (lf 116561118134336) (lf 83572078723204) (lf 83572078723204)) (node (lf 11437512784544503578662) (lf 1144034160576118874) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701915) (lf 828753600833699860) (lf 69825498701915) (lf 69825498701915)) (lf 3260743)) (node (node (lf 14161191059) (lf 136347495333928) (lf 14161191059) (lf 14161191059)) (node (lf 175926223028256) (lf 134702523777060) (lf 175926223028256) (lf 175926223028256)) (node (lf 16711999717) (lf 828753601236353050) (lf 16711999717) (lf 16711999717)) (lf 3375485)) (node (node (lf 1318945) (lf 105557948629044) (lf 1318945) (lf 1318945)) (node (lf 99740291233317385788735498) (lf 74770012094472) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16712130791) (lf 909835988728627270) (lf 16712130791) (lf 16712130791)) (lf 136348502523944))) (node (node (node (lf 1597575) (lf 589864) (lf 1597575) (lf 1597575)) (node (lf 11611234467) (lf 8486457149184428113996) (lf 11611234467) (lf 11611234467)) (node (lf 1843413) (lf 7453178237092054122508) (lf 1843413) (lf 1843413)) (lf 3211553)) (node (node (lf 112711552868493) (lf 116561923440716) (lf 112711552868493) (lf 112711552868493)) (node (lf 136902151184567) (lf 1103466580228128776) (lf 136902151184567) (lf 136902151184567)) (node (lf 193520556818524) (lf 999900282278887444) (lf 193520556818524) (lf 193520556818524)) (lf 3490133)) (node (node (lf 954846693886673028) (lf 1026937269984591912) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14161584323) (lf 134703462531120) (lf 14161584323) (lf 14161584323)) (node (lf 7315497005) (lf 891800691847594016) (lf 7315497005) (lf 7315497005)) (lf 112159246352395)) (node (node (lf 2617548835) (lf 981901273039798324) (lf 2617548835) (lf 2617548835)) (node (lf 14832738507) (lf 7010483398720960593928) (lf 14832738507) (lf 14832738507)) (lf 1040507) (lf 981884780365135883))) (node (node (node (lf 2483200005) (lf 119858310889516) (lf 2483200005) (lf 2483200005)) (node (lf 103365704237220) (lf 1144026463994724428) (lf 103365704237220) (lf 103365704237220)) (node (lf 104576584825608357357961290) (lf 7453250294686092181516) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3309867)) (node (node (lf 1695889) (lf 125358956118106) (lf 1695889) (lf 1695889)) (node (lf 104466222563498) (lf 134700106694676) (lf 104466222563498) (lf 104466222563498)) (node (lf 15504023779) (lf 87964151709718) (lf 15504023779) (lf 15504023779)) (lf 3424613)) (node (node (lf 1261025489527685128) (lf 94562832252972) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 97926090784102505085681668) (lf 134703462858822) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 811091) (lf 891802890870849572) (lf 811091) (lf 811091)) (lf 1105972)) (node (node (lf 29139809902627) (lf 125351439925300) (lf 29139809902627) (lf 29139809902627)) (node (lf 1695947) (lf 765686706665242632) (lf 1695947) (lf 1695947)) (lf 17114775774) (lf 1026940568519524363))) (node (node (node (lf 188423) (lf 868404) (lf 188423) (lf 188423)) (node (lf 3691421747) (lf 9150621005030519259220) (lf 3691421747) (lf 3691421747)) (node (lf 1810525) (lf 6125012668180596998164) (lf 1810525) (lf 1810525)) (lf 3359031)) (node (node (lf 3288473609) (lf 139653412798566) (lf 3288473609) (lf 3288473609)) (node (lf 12953575583) (lf 134703328296982) (lf 12953575583) (lf 12953575583)) (node (lf 15369543845) (lf 12348424214) (lf 15369543845) (lf 15369543845)) (lf 3309935)) (node (node (lf 2214846491) (lf 954857686116761644) (lf 2214846491) (lf 2214846491)) (node (lf 56629748359235) (lf 630578722004631560) (lf 56629748359235) (lf 56629748359235)) (node (lf 991349) (lf 101166210727974) (lf 991349) (lf 991349)) (lf 15033171979)) (node (node (lf 1026915284114751620) (lf 9371981917422762115126) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 6107586579) (lf 7231979435594699227144) (lf 6107586579) (lf 6107586579)) (lf 3383707) (lf 119856968712216)))) (node (node (node (node (lf 548875) (lf 8486457120597125791768) (lf 548875) (lf 548875)) (node (lf 26940786663461) (lf 1117009263874179144) (lf 26940786663461) (lf 26940786663461)) (node (lf 14295916741) (lf 8191020978444014092300) (lf 14295916741) (lf 14295916741)) (lf 3211543)) (node (node (lf 221195) (lf 12885770304) (lf 221195) (lf 221195)) (node (lf 105015777091763) (lf 9371972933313251541088) (lf 105015777091763) (lf 105015777091763)) (node (lf 123710025195727) (lf 8191102047635353419796) (lf 123710025195727) (lf 123710025195727)) (lf 3490121)) (node (node (lf 1220629) (lf 954868679756480552) (lf 1220629) (lf 1220629)) (node (lf 106115691421857) (lf 134701314867238) (lf 106115691421857) (lf 106115691421857)) (node (lf 61030211084363) (lf 738678303040503840) (lf 61030211084363) (lf 61030211084363)) (lf 3473789)) (node (node (lf 10625756950164884619280) (lf 119852807815220) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 927853687049044106) (lf 909801896485765128) (lf 927853687049044106) (lf 927853687049044106)) (lf 2089207) (lf 1026915282100977708))) (node (node (node (lf 1335443) (lf 15033172008) (lf 1335443) (lf 1335443)) (node (lf 26941055131685) (lf 8265123241897275113548) (lf 26941055131685) (lf 26941055131685)) (node (lf 1843353) (lf 828750301761896460) (lf 1843353) (lf 1843353)) (lf 3162407)) (node (node (lf 7527046280383705464964) (lf 126457528238156) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 136351858475160) (lf 134699301601288) (lf 136351858475160) (lf 136351858475160)) (node (lf 15101321437) (lf 8191237155624174780436) (lf 15101321437) (lf 15101321437)) (lf 3440987)) (node (node (lf 30238650343447) (lf 119853881704488) (lf 30238650343447) (lf 30238650343447)) (node (lf 15235342531) (lf 8255291440) (lf 15235342531) (lf 15235342531)) (node (lf 1648378493627318350) (lf 909828290536620064) (lf 1648378493627318350) (lf 1648378493627318350)) (lf 954846692946640920)) (node (node (lf 3422871587) (lf 116555346772020) (lf 3422871587) (lf 3422871587)) (node (lf 14832738501) (lf 8191075019440519381000) (lf 14832738501) (lf 14832738501)) (lf 893021) (lf 125353386082376))) (node (node (node (lf 10000343173) (lf 11543593004) (lf 10000343173) (lf 10000343173)) (node (lf 103365704188044) (lf 8486484175180238897236) (lf 103365704188044) (lf 103365704188044)) (node (lf 122610379350227) (lf 882806691430170636) (lf 122610379350227) (lf 122610379350227)) (lf 3457325)) (node (node (lf 1302663) (lf 139652607492186) (lf 1302663) (lf 1302663)) (node (lf 104465551409306) (lf 134700106907668) (lf 104465551409306) (lf 104465551409306)) (node (lf 15504007331) (lf 891800691847462934) (lf 15504007331) (lf 15504007331)) (lf 3408231)) (node (node (lf 12416393365) (lf 94565113954348) (lf 12416393365) (lf 12416393365)) (node (lf 125907840311491) (lf 5460866824533992112136) (lf 125907840311491) (lf 125907840311491)) (node (lf 2023669) (lf 891813892295540772) (lf 2023669) (lf 2023669)) (lf 12214255627)) (node (node (lf 55528357437477) (lf 136347495776308) (lf 55528357437477) (lf 55528357437477)) (node (lf 14966972619) (lf 101164196954120) (lf 14966972619) (lf 14966972619)) (lf 3162371) (lf 1117015861950873696))) (node (node (node (lf 1368199) (lf 12214403126) (lf 1368199) (lf 1368199)) (node (lf 12282388643) (lf 9372062998708729348180) (lf 12282388643) (lf 12282388643)) (node (lf 6510321749) (lf 6272613642368306118676) (lf 6510321749) (lf 6510321749)) (lf 3162431)) (node (node (lf 1187981) (lf 94561490010152) (lf 1187981) (lf 1187981)) (node (lf 140200686117023) (lf 84670650630170) (lf 140200686117023) (lf 140200686117023)) (node (lf 61029808136231) (lf 107764488110102) (lf 61029808136231) (lf 61029808136231)) (lf 3391859)) (node (node (lf 2080595991) (lf 8412697176895033917484) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 6124985639985762959368) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 2040053) (lf 909818391576526886) (lf 2040053) (lf 2040053)) (lf 15435874315)) (node (node (lf 1368103) (lf 1035933474257174592) (lf 1368103) (lf 1368103)) (node (lf 14295916739) (lf 7453367386077380771848) (lf 14295916739) (lf 14295916739)) (lf 3260681) (lf 10201415704)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9371954879332323426328) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1333091880732508196) (lf 1117018059967332424) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 9003002017000365523092) (lf 747674506507763724) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3326231)) (node (node (lf 1269899) (lf 14227767368) (lf 1269899) (lf 1269899)) (node (lf 135802505322663) (lf 1117018059967381604) (lf 135802505322663) (lf 135802505322663)) (node (lf 17114587355) (lf 101165002260500) (lf 17114587355) (lf 17114587355)) (lf 3293515)) (node (node (lf 10182836929063844724740) (lf 7114129448) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115490054304) (lf 1103489671985922086) (lf 106115490054304) (lf 106115490054304)) (node (lf 109412288176133265261412394) (lf 8191093047033168429088) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3383707)) (node (node (lf 123708011454617) (lf 954875276826345524) (lf 123708011454617) (lf 123708011454617)) (node (lf 1679437) (lf 693629112627183624) (lf 1679437) (lf 1679437)) (lf 2023607) (lf 1116987274916986924))) (node (node (node (lf 1089541) (lf 16643981352) (lf 1089541) (lf 1089541)) (node (lf 59926672416805) (lf 8412724216084984234060) (lf 59926672416805) (lf 59926672416805)) (node (lf 16711950489) (lf 738667307924226060) (lf 16711950489) (lf 16711950489)) (lf 3326247)) (node (node (lf 647185) (lf 119860995244116) (lf 647185) (lf 647185)) (node (lf 12819341483) (lf 1103503963624030216) (lf 12819341483) (lf 12819341483)) (node (lf 1843421) (lf 891794097462362132) (lf 1843421) (lf 1843421)) (lf 3342687)) (node (node (lf 10256632915856673923078) (lf 1117015860944044072) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1613893) (lf 16443179118) (lf 1613893) (lf 1613893)) (node (lf 958547) (lf 882793495277371424) (lf 958547) (lf 958547)) (lf 1035911486239457304)) (node (node (lf 11476967587) (lf 1026940568519524404) (lf 11476967587) (lf 11476967587)) (node (lf 990904631520952460) (lf 7231862342004387381256) (lf 990904631520952460) (lf 990904631520952460)) (lf 1810621) (lf 1008918476045942860))) (node (node (node (lf 11074117765) (lf 12885426228) (lf 11074117765) (lf 11074117765)) (node (lf 104465350082726) (lf 8486511196778003169364) (lf 104465350082726) (lf 104465350082726)) (node (lf 122610245066955) (lf 747678904554274836) (lf 122610245066955) (lf 122610245066955)) (lf 3244337)) (node (node (lf 1695903) (lf 136354475212896) (lf 1695903) (lf 1695903)) (node (lf 1564735) (lf 882786899080019988) (lf 1564735) (lf 1564735)) (node (lf 13134604257418382426180) (lf 101166075904022) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3441003)) (node (node (lf 828750302635262088) (lf 8412634126500250615852) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 125907840311429) (lf 6124949611188743929864) (lf 125907840311429) (lf 125907840311429)) (node (lf 2023651) (lf 101166210220070) (lf 2023651) (lf 2023651)) (lf 589835)) (node (node (lf 55528894341157) (lf 8486457137089800208438) (lf 55528894341157) (lf 55528894341157)) (node (lf 1843405) (lf 909801896485978120) (lf 1843405) (lf 1843405)) (lf 3260675) (lf 139646433312779))) (node (node (node (lf 40134926016521) (lf 123157516910646) (lf 40134926016521) (lf 40134926016521)) (node (lf 1387172460461703204) (lf 9150593986731289870426) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 14832853205) (lf 7453205263087864905748) (lf 14832853205) (lf 14832853205)) (lf 3408193)) (node (node (lf 1204243) (lf 94565113888808) (lf 1204243) (lf 1204243)) (node (lf 17114325167) (lf 134702523744288) (lf 17114325167) (lf 17114325167)) (node (lf 15504007367) (lf 12348932118) (lf 15504007367) (lf 15504007367)) (lf 3408249)) (node (node (lf 6375596055) (lf 9150593961442522431532) (lf 6375596055) (lf 6375596055)) (node (lf 40136939708425) (lf 7305577260705321746440) (lf 40136939708425) (lf 40136939708425)) (node (lf 8523817079) (lf 107764488110128) (lf 8523817079) (lf 8523817079)) (lf 16643981323)) (node (node (lf 10846928731713944436742) (lf 8265096213702441074752) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 14698569923) (lf 666609712141336588) (lf 14698569923) (lf 14698569923)) (lf 3195149) (lf 7822239225953552613400)))) (node (node (node (node (lf 1335429) (lf 11543085096) (lf 1335429) (lf 1335429)) (node (lf 1342096881098178570) (lf 1144050653250650184) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 2023647) (lf 909804095509020684) (lf 2023647) (lf 2023647)) (lf 3195163)) (node (node (lf 9887652990688889487364) (lf 15435874376) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107986675685277862) (lf 134703328747588) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 17114587295) (lf 81371242823700) (lf 17114587295) (lf 17114587295)) (lf 3277139)) (node (node (lf 117108257235077) (lf 1026932871938015272) (lf 117108257235077) (lf 117108257235077)) (node (lf 5570601027) (lf 134701315375142) (lf 5570601027) (lf 5570601027)) (node (lf 7315742797) (lf 7305658338692754096160) (lf 7315742797) (lf 7315742797)) (lf 3506559)) (node (node (lf 1008911880453079184) (lf 1035940071326974004) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12249124504285601153036) (lf 6125039683181291503624) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 206716307161204) (lf 123154362794036))) (node (node (node (lf 4630585349) (lf 105564659515436) (lf 4630585349) (lf 4630585349)) (node (lf 11068532859376786243596) (lf 9150611993433217990732) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 51133398212635) (lf 7231871351402665394188) (lf 51133398212635) (lf 51133398212635)) (lf 3162411)) (node (node (lf 1187979) (lf 14227947604) (lf 1187979) (lf 1187979)) (node (lf 12684976283) (lf 134699570036748) (lf 12684976283) (lf 12684976283)) (node (lf 6913040483) (lf 882790193923571734) (lf 6913040483) (lf 6913040483)) (lf 3514795)) (node (node (lf 13745439023113) (lf 136347495776296) (lf 13745439023113) (lf 13745439023113)) (node (lf 46734412161093) (lf 1103503967650562116) (lf 46734412161093) (lf 46734412161093)) (node (lf 974899) (lf 7305658340891777351716) (lf 974899) (lf 974899)) (lf 1105960)) (node (node (lf 12013854883) (lf 1035951066443415604) (lf 12013854883) (lf 12013854883)) (node (lf 7449731147) (lf 828753600028393480) (lf 7449731147) (lf 7449731147)) (lf 14093884496544902529118) (lf 1026937272333533268))) (node (node (node (lf 13221798021) (lf 14630469684) (lf 13221798021) (lf 13221798021)) (node (lf 1369121227708629008) (lf 1026937270387376212) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 999920078253867162) (lf 891794094777614356) (lf 999920078253867162) (lf 999920078253867162)) (lf 3424565)) (node (node (lf 1140957193) (lf 136354743648356) (lf 1140957193) (lf 1140957193)) (node (lf 1432213955031851038) (lf 93466743095318) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 13134604257418382180388) (lf 882796790993436694) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3162479)) (node (node (lf 14698143899) (lf 8043735273822407524396) (lf 14698143899) (lf 14698143899)) (node (lf 1026932878448541828) (lf 7231754255613330292744) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1859763) (lf 882806693175001126) (lf 1859763) (lf 1859763)) (lf 14227767307)) (node (node (lf 125905692565667) (lf 9150593966940080570422) (lf 125905692565667) (lf 125905692565667)) (node (lf 1728595) (lf 891813890416492552) (lf 1728595) (lf 1728595)) (lf 3416479) (lf 100065759117336))) (node (node (node (lf 79791760605864921497911300) (lf 136351656640566) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 34638307680279) (lf 9371972930014716657754) (lf 34638307680279) (lf 34638307680279)) (node (lf 14832804045) (lf 7231862348601457147924) (lf 14832804045) (lf 14832804045)) (lf 3195205)) (node (node (lf 5570207763) (lf 112155286732840) (lf 5570207763) (lf 5570207763)) (node (lf 9371810785588483047582) (lf 1103503965234642976) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 127008828350631) (lf 891820483057057814) (lf 127008828350631) (lf 127008828350631)) (lf 3506553)) (node (node (lf 14966595743) (lf 9371972904725949218860) (lf 14966595743) (lf 14966595743)) (node (lf 1663051) (lf 693629111150755848) (lf 1663051) (lf 1663051)) (node (lf 8523800631) (lf 999906875724562480) (lf 8523800631) (lf 8523800631)) (lf 116557292929064)) (node (node (lf 100617059360931) (lf 8486529200181396406336) (lf 100617059360931) (lf 100617059360931)) (node (lf 51132995624981) (lf 6124985642184786214924) (lf 51132995624981) (lf 51132995624981)) (lf 3244303) (lf 918817891968155672))))) (node (node (node (node (node (lf 286725) (lf 1143997876692123672) (lf 286725) (lf 286725)) (node (lf 1035927981061849222) (lf 1117004865827602504) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12544308434414017740820) (lf 7231790286609372577804) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3195157)) (node (node (lf 83572548509830) (lf 123158187999296) (lf 83572548509830) (lf 83572548509830)) (node (lf 11437512784544503578646) (lf 9372063002007264231514) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 7231871355800711905300) (lf 69825498701903) (lf 69825498701903)) (lf 3293511)) (node (node (lf 12013756563) (lf 139646432870440) (lf 12013756563) (lf 12013756563)) (node (lf 1441187619047604256) (lf 101166076616740) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 2040039) (lf 909828290133966874) (lf 2040039) (lf 2040039)) (lf 3391869)) (node (node (lf 53330676293657) (lf 954868679756480564) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410416455883) (lf 101164196741128) (lf 120410416455883) (lf 120410416455883)) (node (lf 2040055) (lf 108864000081990) (lf 2040055) (lf 2040055)) (lf 136348770959400))) (node (node (node (lf 1204363) (lf 13690830888) (lf 1204363) (lf 1204363)) (node (lf 11745452195) (lf 954875278302806092) (lf 11745452195) (lf 11745452195)) (node (lf 2040021) (lf 6051252709085342334988) (lf 2040021) (lf 2040021)) (lf 3244321)) (node (node (lf 112711552835717) (lf 119860458373196) (lf 112711552835717) (lf 112711552835717)) (node (lf 136901614297241) (lf 1103469878763061256) (lf 136901614297241) (lf 136901614297241)) (node (lf 1585320401457348640) (lf 101165002768404) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3539285)) (node (node (lf 116558232961156) (lf 116555346772008) (lf 116558232961156) (lf 116558232961156)) (node (lf 15235326147) (lf 134703730999344) (lf 15235326147) (lf 15235326147)) (node (lf 69826438324327) (lf 855785095008075808) (lf 69826438324327) (lf 69826438324327)) (lf 116557292929035)) (node (node (lf 2885984291) (lf 1008922871206674484) (lf 2885984291) (lf 2885984291)) (node (lf 13758980237) (lf 7231844327605877866504) (lf 13758980237) (lf 13758980237)) (lf 1007723) (lf 1026920777309929483))) (node (node (node (lf 4630683653) (lf 123156845821996) (lf 4630683653) (lf 4630683653)) (node (lf 95119165653132) (lf 9372062994310682837068) (lf 95119165653132) (lf 95119165653132)) (node (lf 104576584825608357357961242) (lf 101164465389580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326251)) (node (node (lf 1302667) (lf 126458467762266) (lf 1302667) (lf 1302667)) (node (lf 104466222563482) (lf 1103469879568367636) (lf 104466222563482) (lf 104466222563482)) (node (lf 15369789635) (lf 101165807435798) (lf 15369789635) (lf 15369789635)) (lf 3457381)) (node (node (lf 1261025489527668744) (lf 918828887084269612) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 97926681079912863791333380) (lf 1103503968053215306) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 811059) (lf 909817289648767012) (lf 811059) (lf 811059)) (lf 425995)) (node (node (lf 29140078338083) (lf 1117018059967332404) (lf 29140078338083) (lf 29140078338083)) (node (lf 1695943) (lf 828755799051681800) (lf 1695943) (lf 1695943)) (lf 17114775742) (lf 119853881704459))) (node (node (node (lf 319495) (lf 16643981364) (lf 319495) (lf 319495)) (node (lf 3557187619) (lf 9371981933915436531796) (lf 3557187619) (lf 3557187619)) (node (lf 6510321755) (lf 7231817312605183361044) (lf 6510321755) (lf 6510321755)) (lf 3408183)) (node (node (lf 3288604689) (lf 16643981418) (lf 3288604689) (lf 3288604689)) (node (lf 17114341567) (lf 134703462531094) (lf 17114341567) (lf 17114341567)) (node (lf 1099004218327990436) (lf 107756703318038) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342703)) (node (node (lf 2214846487) (lf 9150539918246993887276) (lf 2214846487) (lf 2214846487)) (node (lf 56630151028807) (lf 666607513118081032) (lf 56630151028807) (lf 56630151028807)) (node (lf 958565) (lf 7453367402570055188518) (lf 958565) (lf 958565)) (lf 15301927012)) (node (node (lf 125355399856260) (lf 1116992771199942710) (lf 125355399856260) (lf 125355399856260)) (node (lf 12470404363979179180050) (lf 7453340364479616499720) (lf 12470404363979179180050) (lf 12470404363979179180050)) (lf 3178761) (lf 123155503644696)))) (node (node (node (node (lf 286739) (lf 9371900836136794882072) (lf 286739) (lf 286739)) (node (lf 22542605918217) (lf 1117012562409111624) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832804037) (lf 666609718046916620) (lf 14832804037) (lf 14832804037)) (lf 3227927)) (node (node (lf 352267) (lf 136352327729216) (lf 352267) (lf 352267)) (node (lf 101717107957927) (lf 9150621011627589025888) (lf 101717107957927) (lf 101717107957927)) (node (lf 140202833862875) (lf 765693303735009300) (lf 140202833862875) (lf 140202833862875)) (lf 3162443)) (node (node (lf 46732801122323) (lf 112155286896680) (lf 46732801122323) (lf 46732801122323)) (node (lf 106115691389089) (lf 101166210785318) (lf 106115691389089) (lf 106115691389089)) (node (lf 61030076604459) (lf 828752502127362080) (lf 61030076604459) (lf 61030076604459)) (lf 3506557)) (node (node (lf 87046201075363972919787536) (lf 125351037042740) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 981897982156300426) (lf 999873890375352328) (lf 981897982156300426) (lf 981897982156300426)) (lf 17114783927) (lf 1026915279751708683))) (node (node (node (lf 1597587) (lf 15301640232) (lf 1597587) (lf 1597587)) (node (lf 26941055131661) (lf 8412697194487219961932) (lf 26941055131661) (lf 26941055131661)) (node (lf 2039961) (lf 7305631306099873546252) (lf 2039961) (lf 2039961)) (lf 3227943)) (node (node (lf 918828891648401546) (lf 13691076684) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1116998273120780440) (lf 134702523547656) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 1843423) (lf 882786898207604756) (lf 1843423) (lf 1843423)) (lf 3473755)) (node (node (lf 84022336846697872777953286) (lf 1117012562409111592) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161633475) (lf 134703329247300) (lf 14161633475) (lf 14161633475)) (node (lf 1648386740300103758) (lf 999900283084193824) (lf 1648386740300103758) (lf 1648386740300103758)) (lf 981868290710913048)) (node (node (lf 6644097059) (lf 1117009263874179124) (lf 6644097059) (lf 6644097059)) (node (lf 13758931085) (lf 720650714552205320) (lf 13758931085) (lf 13758931085)) (lf 1711434936395595868) (lf 9060565064))) (node (node (node (lf 11074084997) (lf 136350985551916) (lf 11074084997) (lf 11074084997)) (node (lf 11745452199) (lf 9150566961834990714964) (lf 11745452199) (lf 11745452199)) (node (lf 122610379350219) (lf 891813890684928012) (lf 122610379350219) (lf 122610379350219)) (lf 3522861)) (node (node (lf 1433735) (lf 125359358771296) (lf 1433735) (lf 1433735)) (node (lf 1581245) (lf 134702523645972) (lf 1581245) (lf 1581245)) (node (lf 1035953273856082082) (lf 999887084514967574) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3457383)) (node (node (lf 10805780617) (lf 1116987273641361452) (lf 10805780617) (lf 10805780617)) (node (lf 125908377182403) (lf 630578716099051528) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007267) (lf 909828290805055524) (lf 2007267) (lf 2007267)) (lf 12214951990)) (node (node (lf 29139809902597) (lf 139646433312820) (lf 29139809902597) (lf 29139809902597)) (node (lf 14966972615) (lf 855758700152225800) (lf 14966972615) (lf 14966972615)) (lf 3195139) (lf 1117015862219309152))) (node (node (node (lf 1630343) (lf 112162400469046) (lf 1630343) (lf 1630343)) (node (lf 12282388627) (lf 8412724223781565628506) (lf 12282388627) (lf 12282388627)) (node (lf 6510321741) (lf 828750302298767380) (lf 6510321741) (lf 6510321741)) (lf 3277119)) (node (node (lf 10805715081) (lf 94562832187432) (lf 10805715081) (lf 10805715081)) (node (lf 12819292335) (lf 1103473178908606496) (lf 12819292335) (lf 12819292335)) (node (lf 13208400242012121219110) (lf 108863999754262) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3162487)) (node (node (lf 4228112411) (lf 981879283881033772) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 666607514862911496) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2007269) (lf 101166478655530) (lf 2007269) (lf 2007269)) (lf 868359)) (node (node (lf 30239321546787) (lf 105560230395968) (lf 30239321546787) (lf 30239321546787)) (node (lf 1794259) (lf 8191237149027105013768) (lf 1794259) (lf 1794259)) (lf 3293449) (lf 136349643374616)))) (node (node (node (node (lf 1106053) (lf 9150611964845915668504) (lf 1106053) (lf 1106053)) (node (lf 1333091880732508168) (lf 1144039658134208584) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1827027) (lf 76969035350028) (lf 1827027) (lf 1827027)) (lf 3424537)) (node (node (lf 1400971) (lf 14630469704) (lf 1400971) (lf 1400971)) (node (lf 855785096552530086) (lf 1144039658134257764) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 14967070879) (lf 882786895388868628) (lf 14967070879) (lf 14967070879)) (lf 3391821)) (node (node (lf 10182981044251920580612) (lf 136347495497768) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 1103490771497566246) (lf 1597507) (lf 1597507)) (node (lf 109412288167125515646877738) (lf 747685502295261216) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3408255)) (node (node (lf 123708011454609) (lf 981896874993221684) (lf 123708011454609) (lf 123708011454609)) (node (lf 42336231399437) (lf 828747002958528520) (lf 42336231399437) (lf 42336231399437)) (lf 2039929) (lf 9060286516))) (node (node (node (lf 872488965) (lf 17046683688) (lf 872488965) (lf 872488965)) (node (lf 11068262641749675245580) (lf 9150593979034708475980) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 136354475966616) (lf 828752500785184780) (lf 136354475966616) (lf 136354475966616)) (lf 3408169)) (node (node (lf 253963) (lf 123159530176596) (lf 253963) (lf 253963)) (node (lf 12819341467) (lf 134699302109192) (lf 12819341467) (lf 12819341467)) (node (lf 15101304993) (lf 8191264177221939052564) (lf 15101304993) (lf 15101304993)) (lf 3408225)) (node (node (lf 10256632915856606773254) (lf 1035953265466703912) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 46734143692867) (lf 104461859930174) (lf 46734143692867) (lf 46734143692867)) (node (lf 1007735) (lf 7453376406470775062560) (lf 1007735) (lf 1007735)) (lf 83571944275992)) (node (node (lf 12013838499) (lf 1117012562409111604) (lf 12013838499) (lf 12013838499)) (node (lf 1695823) (lf 7305649318299359805448) (lf 1695823) (lf 1695823)) (lf 16376365244) (lf 1026932874287022156))) (node (node (node (lf 13221601413) (lf 589876) (lf 13221601413) (lf 13221601413)) (node (lf 35737416605737) (lf 9150593983432754987092) (lf 35737416605737) (lf 35737416605737)) (node (lf 122610245001371) (lf 765693303332192276) (lf 122610245001371) (lf 122610245001371)) (lf 3309873)) (node (node (lf 1695919) (lf 139653010145376) (lf 1695919) (lf 1695919)) (node (lf 69823350956087) (lf 134700107415572) (lf 69823350956087) (lf 69823350956087)) (node (lf 13134604257418382426148) (lf 882795691481792534) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3457387)) (node (node (lf 1269787) (lf 918828889097732140) (lf 1269787) (lf 1269787)) (node (lf 125908377182341) (lf 6272523563778688778248) (lf 125908377182341) (lf 125908377182341)) (node (lf 2023635) (lf 882796790993518630) (lf 2023635) (lf 2023635)) (lf 13691314252)) (node (node (lf 55528894275589) (lf 954863183674900534) (lf 55528894275589) (lf 55528894275589)) (node (lf 1679505) (lf 74774173057032) (lf 1679505) (lf 1679505)) (lf 3293443) (lf 10200875032))) (node (node (node (lf 40134926082057) (lf 125356540198966) (lf 40134926082057) (lf 40134926082057)) (node (lf 1387172460461703188) (lf 9371954915616207143002) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 14832853197) (lf 8191075026037589147668) (lf 14832853197) (lf 14832853197)) (lf 3440961)) (node (node (lf 1543675923) (lf 1116987273641295912) (lf 1543675923) (lf 1543675923)) (node (lf 17114325151) (lf 101165808181280) (lf 17114325151) (lf 17114325151)) (node (lf 15504007335) (lf 882809985133166614) (lf 15504007335) (lf 15504007335)) (lf 3424633)) (node (node (lf 6375858207) (lf 8486529189186280128556) (lf 6375858207) (lf 6375858207)) (node (lf 180324806475844) (lf 7453151213295266594824) (lf 180324806475844) (lf 180324806475844)) (node (lf 8121147495) (lf 108863999754288) (lf 8121147495) (lf 8121147495)) (lf 17046683659)) (node (node (lf 10847144904496058220550) (lf 8486457142587358347328) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14698569875) (lf 5682263784414951669772) (lf 14698569875) (lf 14698569875)) (lf 3244301) (lf 8264961083723387158552)))) (node (node (node (node (lf 1597573) (lf 426024) (lf 1597573) (lf 1597573)) (node (lf 10994736873683535806474) (lf 8043735291414593568844) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 2023623) (lf 999876089398607884) (lf 2023623) (lf 2023623)) (lf 3244315)) (node (node (lf 9887797105876965343236) (lf 868424) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107989974287311014) (lf 1103458883646619656) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 9371954918371161129118) (lf 882806691967041556) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391829)) (node (node (lf 83572884127876) (lf 112157300195368) (lf 83572884127876) (lf 83572884127876)) (node (lf 5033746499) (lf 134702523826218) (lf 5033746499) (lf 5033746499)) (node (lf 7315742765) (lf 828755800662294560) (lf 7315742765) (lf 7315742765)) (lf 83571943604235)) (node (node (lf 8265006124671624741008) (lf 112157300195380) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 100344827939107644646129676) (lf 6272613635771236352008) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 25233924212) (lf 123154631229492))) (node (node (node (lf 1409392645) (lf 11543314476) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 9371972922318135263308) (lf 95119232770189) (lf 95119232770189)) (node (lf 52232909905995) (lf 7305658327697637818380) (lf 52232909905995) (lf 52232909905995)) (lf 3195179)) (node (node (lf 1187975) (lf 136353669906516) (lf 1187975) (lf 1187975)) (node (lf 12819259563) (lf 1103489670241091596) (lf 12819259563) (lf 12819259563)) (node (lf 7181475939) (lf 891797393312530454) (lf 7181475939) (lf 7181475939)) (lf 3162467)) (node (node (lf 18143619768329) (lf 139646433312808) (lf 18143619768329) (lf 18143619768329)) (node (lf 55530505183301) (lf 134703328641092) (lf 55530505183301) (lf 55530505183301)) (node (lf 1007715) (lf 828755800930730020) (lf 1007715) (lf 1007715)) (lf 327691)) (node (node (lf 15235080355) (lf 1117015860944044084) (lf 15235080355) (lf 15235080355)) (node (lf 6375989319) (lf 7231871349203642138632) (lf 6375989319) (lf 6375989319)) (lf 14093884496544902529086) (lf 1026937269984591883))) (node (node (node (lf 7231862348606289805445) (lf 15033172020) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369129474381414416) (lf 9150611997831264501844) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 999920078253801626) (lf 909808493555531796) (lf 999920078253801626) (lf 999920078253801626)) (lf 3473717)) (node (node (lf 2214731789) (lf 139653278580836) (lf 2214731789) (lf 2214731789)) (node (lf 1432213954964668446) (lf 16442064918) (lf 1432213954964668446) (lf 1432213954964668446)) (node (lf 15369789637) (lf 891803990382395414) (lf 15369789637) (lf 15369789637)) (lf 3211631)) (node (node (lf 14698111123) (lf 8265096202707324796972) (lf 14698111123) (lf 14698111123)) (node (lf 1026937276495052932) (lf 7305541231908302716936) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1728691) (lf 891813892429758502) (lf 1728691) (lf 1728691)) (lf 14630838362)) (node (node (lf 125905692565637) (lf 8486529194683838267446) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 909828288926007304) (lf 6107603027) (lf 6107603027)) (lf 3449251) (lf 105563317338136))) (node (node (node (lf 684626317392527492) (lf 139650191573046) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 30239992635415) (lf 9150621008329054142554) (lf 30239992635415) (lf 30239992635415)) (node (lf 1008927827197329612) (lf 8191093040436098662420) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3162439)) (node (node (lf 1812127763) (lf 119852807651368) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 134700912721952) (lf 1581121) (lf 1581121)) (node (lf 135805189808295) (lf 909834881834975254) (lf 135805189808295) (lf 135805189808295)) (lf 3539321)) (node (node (lf 12819095707) (lf 1116987273641803820) (lf 12819095707) (lf 12819095707)) (node (lf 58829979623499) (lf 720650709317632008) (lf 58829979623499) (lf 58829979623499)) (node (lf 7986798647) (lf 909831590682116158) (lf 7986798647) (lf 7986798647)) (lf 119855827861544)) (node (node (lf 127005338427555) (lf 1116998268758081600) (lf 127005338427555) (lf 127005338427555)) (node (lf 46734814781461) (lf 6272559594774731063308) (lf 46734814781461) (lf 46734814781461)) (lf 3260687) (lf 954846689523990552))))) (node (node (node (node (node (lf 155659) (lf 7822338305145354944536) (lf 155659) (lf 155659)) (node (lf 1035927981531652230) (lf 1026937269984591944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 102762974726246480931749908) (lf 7305577262904345001996) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 3227925)) (node (node (lf 1138699) (lf 125357211287616) (lf 1138699) (lf 1138699)) (node (lf 11437512780695877238806) (lf 1026943867457142880) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12913288357932668928030) (lf 7305658332095684329492) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3342663)) (node (node (lf 14161240211) (lf 1035927976698888232) (lf 14161240211) (lf 14161240211)) (node (lf 175926222913568) (lf 1103489671851704356) (lf 175926222913568) (lf 175926222913568)) (node (lf 2040037) (lf 7305793443383040573466) (lf 2040037) (lf 2040037)) (lf 3416479)) (node (node (lf 53330676293649) (lf 981890277923356724) (lf 53330676293649) (lf 53330676293649)) (node (lf 120410282221763) (lf 882780298318888968) (lf 120410282221763) (lf 120410282221763)) (lf 16712130743) (lf 139646432772107))) (node (node (node (lf 1335435) (lf 14227767336) (lf 1335435) (lf 1335435)) (node (lf 783720904639398026) (lf 9150539935839179931724) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1745049) (lf 6125039685380314759180) (lf 1745049) (lf 1745049)) (lf 3277089)) (node (node (lf 774698310208405636) (lf 123158993305676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 105565532897432) (lf 1103472077786349576) (lf 105565532897432) (lf 105565532897432)) (node (lf 193520556818464) (lf 7305793440084505690132) (lf 193520556818464) (lf 193520556818464)) (lf 3359067)) (node (node (lf 116558434312324) (lf 1144030862041055272) (lf 116558434312324) (lf 116558434312324)) (node (lf 13624729795) (lf 134705073340464) (lf 13624729795) (lf 13624729795)) (node (lf 69826438324303) (lf 882806692772347936) (lf 69826438324303) (lf 69826438324303)) (lf 10201653272)) (node (node (lf 3422855203) (lf 1026937269984591924) (lf 3422855203) (lf 3422855203)) (node (lf 112713566560397) (lf 7305631303900850290696) (lf 112713566560397) (lf 112713566560397)) (lf 1007707) (lf 1116992772475125814))) (node (node (node (lf 4630814725) (lf 125355869110316) (lf 4630814725) (lf 4630814725)) (node (lf 103365704237196) (lf 8265123246295321624660) (lf 103365704237196) (lf 103365704237196)) (node (lf 104576584825608357357895706) (lf 882782497342357516) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3391789)) (node (node (lf 1433739) (lf 14630600794) (lf 1433739) (lf 1433739)) (node (lf 104466222497946) (lf 1103472078591655956) (lf 104466222497946) (lf 104466222497946)) (node (lf 15369789603) (lf 855771894291628054) (lf 15369789603) (lf 15369789603)) (lf 3506533)) (node (node (lf 10805780629) (lf 1026915279751774252) (lf 10805780629) (lf 10805780629)) (node (lf 97926681115941660810297348) (lf 134703731294282) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 679987) (lf 855785095276511268) (lf 679987) (lf 679987)) (lf 1138740)) (node (node (lf 55528894275619) (lf 1144039658134208564) (lf 55528894275619) (lf 55528894275619)) (node (lf 1827023) (lf 7305676339897124077576) (lf 1827023) (lf 1827023)) (lf 140204243140798) (lf 1026943867054456843))) (node (node (node (lf 581639) (lf 17046683700) (lf 581639) (lf 581639)) (node (lf 3557187603) (lf 1117009263874359380) (lf 3557187603) (lf 3557187603)) (node (lf 6241869909) (lf 8191048004439824875540) (lf 6241869909) (lf 6241869909)) (lf 3424567)) (node (node (lf 9731940489) (lf 17046683754) (lf 9731940489) (lf 9731940489)) (node (lf 140200686117047) (lf 134705073340438) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 108856349163542) (lf 1892455) (lf 1892455)) (lf 3482023)) (node (node (lf 4228128799) (lf 9371900847131911159852) (lf 4228128799) (lf 4228128799)) (node (lf 12027628456416746422278) (lf 5903624711100845686792) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 958549) (lf 882796793812254758) (lf 958549) (lf 958549)) (lf 15301640203)) (node (node (lf 1026915284114751620) (lf 1144014369366818870) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1745107) (lf 855758703373565960) (lf 1745107) (lf 1745107)) (lf 3211529) (lf 125354526933016)))) (node (node (node (node (lf 548883) (lf 9150566928849641881624) (lf 548883) (lf 548883)) (node (lf 26940786663433) (lf 1144034160575987784) (lf 26940786663433) (lf 26940786663433)) (node (lf 14832803989) (lf 720652908340887564) (lf 14832803989) (lf 14832803989)) (lf 3277079)) (node (node (lf 614411) (lf 139650862661696) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 1144037459111002208) (lf 105015777091751) (lf 105015777091751)) (node (lf 17114603743) (lf 828755799856988180) (lf 17114603743) (lf 17114603743)) (lf 3195211)) (node (node (lf 46732801155093) (lf 116553870278696) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115624304824) (lf 134702523793446) (lf 106115624304824) (lf 106115624304824)) (node (lf 109412288176133265261609034) (lf 7231862355198526914592) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3539325)) (node (node (lf 123708011454623) (lf 7114129460) (lf 123708011454623) (lf 123708011454623)) (node (lf 981896882577490058) (lf 74774172844040) (lf 981896882577490058) (lf 981896882577490058)) (lf 2023655) (lf 94565113888779))) (node (node (node (lf 1597603) (lf 15435874344) (lf 1597603) (lf 1597603)) (node (lf 24741897609229) (lf 981896876067078220) (lf 24741897609229) (lf 24741897609229)) (node (lf 15101239449) (lf 7453205258689818394636) (lf 15101239449) (lf 15101239449)) (lf 3260711)) (node (node (lf 918828891447050372) (lf 136353133035596) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 136352328261784) (lf 1103489669972656136) (lf 136352328261784) (lf 136352328261784)) (node (lf 15101321377) (lf 7453376399873705295892) (lf 15101321377) (lf 15101321377)) (lf 3490139)) (node (node (lf 10256524826167014998022) (lf 1144034160575987752) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235375299) (lf 134703731900490) (lf 15235375299) (lf 15235375299)) (node (lf 1648386740300070990) (lf 7305793446681575456800) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 1008889888475185176)) (node (node (lf 3422904355) (lf 1144030862041055284) (lf 3422904355) (lf 3422904355)) (node (lf 14832738445) (lf 738665108900970504) (lf 14832738445) (lf 14832738445)) (lf 2007261) (lf 954875280248963148))) (node (node (node (lf 13221568645) (lf 139649520484396) (lf 13221568645) (lf 13221568645)) (node (lf 12819226795) (lf 9371927890719907987540) (lf 12819226795) (lf 12819226795)) (node (lf 121510733439179) (lf 7305766414088694906892) (lf 121510733439179) (lf 121510733439179)) (lf 3178801)) (node (node (lf 1695879) (lf 126458870415456) (lf 1695879) (lf 1695879)) (node (lf 1548461) (lf 101165002874900) (lf 1548461) (lf 1548461)) (node (lf 1876069) (lf 747687700647411734) (lf 1876069) (lf 1876069)) (lf 3359083)) (node (node (lf 12416458905) (lf 1144008871808237612) (lf 12416458905) (lf 12416458905)) (node (lf 125908377247941) (lf 5682227753418909384712) (lf 125908377247941) (lf 125908377247941)) (node (lf 2007251) (lf 101166076510244) (lf 2007251) (lf 2007251)) (lf 12885426187)) (node (node (lf 55528894308389) (lf 8412634131997808754742) (lf 55528894308389) (lf 55528894308389)) (node (lf 1695949) (lf 882780298319101960) (lf 1695949) (lf 1695949)) (lf 3227907) (lf 1117018061242564708))) (node (node (node (lf 1122313) (lf 116560447045686) (lf 1122313) (lf 1122313)) (node (lf 1466531) (lf 8486511200076538052698) (lf 1466531) (lf 1466531)) (node (lf 6241820749) (lf 7231844334202947633172) (lf 6241820749) (lf 6241820749)) (lf 3309887)) (node (node (lf 1187977) (lf 918828887084204072) (lf 1187977) (lf 1187977)) (node (lf 12819292319) (lf 134700912214048) (lf 12819292319) (lf 12819292319)) (node (lf 13208364209366475784230) (lf 111063023042582) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 3252619)) (node (node (lf 6375596059) (lf 9371927868729675431980) (lf 6375596059) (lf 6375596059)) (node (lf 13893165251) (lf 828743704423596040) (lf 13893165251) (lf 13893165251)) (node (lf 2007253) (lf 882806693443436586) (lf 2007253) (lf 2007253)) (lf 868363)) (node (node (lf 56628540153895) (lf 8412634137495366893632) (lf 56628540153895) (lf 56628540153895)) (node (lf 1728707) (lf 7453376393276635529224) (lf 1728707) (lf 1728707)) (lf 3326217) (lf 139648178307096)))) (node (node (node (node (lf 1138821) (lf 1116976278525526040) (lf 1138821) (lf 1138821)) (node (lf 1333091880732491784) (lf 136347495776328) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 1728711) (lf 101164465176588) (lf 1728711) (lf 1728711)) (lf 3490073)) (node (node (lf 1663115) (lf 15033172040) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925158) (lf 9372063007504822370404) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 140202699612367) (lf 891794094777827348) (lf 140202699612367) (lf 140202699612367)) (lf 3457357)) (node (node (lf 10182981059645284720644) (lf 954875276826345512) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4765294659) (lf 1103492970520854566) (lf 4765294659) (lf 4765294659)) (node (lf 109412288176132714901618730) (lf 828753601639006240) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441023)) (node (node (lf 1008894837821472912) (lf 1008918473160097844) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 12249124504285601153092) (lf 7453178234893030866952) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 206716307161204) (lf 116553870114827))) (node (node (node (lf 1409359877) (lf 11543150636) (lf 1409359877) (lf 1409359877)) (node (lf 11068532859376786292772) (lf 9371954907919625748556) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1794139) (lf 747674507178983436) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 647199) (lf 125358553464916) (lf 647199) (lf 647199)) (node (lf 12685041835) (lf 1103463281961631756) (lf 12685041835) (lf 12685041835)) (node (lf 1843361) (lf 909808495971876884) (lf 1843361) (lf 1843361)) (lf 3440993)) (node (node (lf 1253401) (lf 1117018059967332392) (lf 1253401) (lf 1253401)) (node (lf 55530236715075) (lf 1103490773510832196) (lf 55530236715075) (lf 55530236715075)) (node (lf 974947) (lf 828753601907441700) (lf 974947) (lf 974947)) (lf 1116976279532273688)) (node (node (lf 15235063971) (lf 1144034160575987764) (lf 15235063971) (lf 15235063971)) (node (lf 5302214727) (lf 7453223270889304653832) (lf 5302214727) (lf 5302214727)) (lf 2089087) (lf 1026932871938015243))) (node (node (node (lf 11074183301) (lf 13690830900) (lf 11074183301) (lf 11074183301)) (node (lf 26941055115281) (lf 9371954912317672259668) (lf 26941055115281) (lf 26941055115281)) (node (lf 120410684874907) (lf 101165002047508) (lf 120410684874907) (lf 120410684874907)) (lf 3375413)) (node (node (lf 7600842271574581133446) (lf 126459138850916) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 69823350956063) (lf 134700912082966) (lf 69823350956063) (lf 69823350956063)) (node (lf 13134604253569890156580) (lf 91262686642198) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3506539)) (node (node (lf 1270031589404983306) (lf 9150503889449974857772) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 1026937276964839618) (lf 630578717843881992) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 2023603) (lf 891803990382477350) (lf 2023603) (lf 2023603)) (lf 13690830859)) (node (node (lf 88255274378863047984037892) (lf 9150539923744552026166) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1843345) (lf 855785093397463048) (lf 1843345) (lf 1843345)) (lf 3318163) (lf 94568200896536))) (node (node (node (lf 79790579942186610048679940) (lf 126456051843126) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1387172460461588500) (lf 1026940568922259546) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 15101305045) (lf 720657311621971988) (lf 15101305045) (lf 15101305045)) (lf 3522881)) (node (node (lf 1812111379) (lf 1144008871808172072) (lf 1812111379) (lf 1812111379)) (node (lf 140200551833775) (lf 1103489671583268896) (lf 140200551833775) (lf 140200551833775)) (node (lf 16577781959) (lf 891817184522125334) (lf 16577781959) (lf 16577781959)) (lf 3449251)) (node (node (lf 10805829787) (lf 1026915280154820652) (lf 10805829787) (lf 10805829787)) (node (lf 180324806475784) (lf 8191020976244990836744) (lf 180324806475784) (lf 180324806475784)) (node (lf 8121147447) (lf 12348932144) (lf 8121147447) (lf 8121147447)) (lf 9060122664)) (node (node (lf 10847144912192706764806) (lf 9150539929242110165056) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 1744981) (lf 5903624713299868942348) (lf 1744981) (lf 1744981)) (lf 3162383) (lf 7822284261949826400280)))) (node (node (node (node (lf 1204359) (lf 12214255656) (lf 1204359) (lf 1204359)) (node (lf 1342130965958639626) (lf 8265096220299510841420) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 14967005383) (lf 76973196099596) (lf 14967005383) (lf 14967005383)) (lf 3293467)) (node (node (lf 81000834017446539126980612) (lf 16643981384) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220161190) (lf 1103463281693196296) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1843297) (lf 891813891221798932) (lf 1843297) (lf 1843297)) (lf 3424597)) (node (node (lf 954846693886673028) (lf 1117004865827602472) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13356277955) (lf 16443179056) (lf 13356277955) (lf 13356277955)) (node (lf 7315693645) (lf 7305676353091263610912) (lf 7315693645) (lf 7315693645)) (lf 1105931)) (node (node (lf 1008911880453030032) (lf 1117004865827602484) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 12249124504285601103884) (lf 720650710391455752) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 2040055) (lf 136348770959412))) (node (node (node (lf 2483134469) (lf 112161729380396) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059277) (lf 9371981929517390020684) (lf 103915460059277) (lf 103915460059277)) (node (lf 52232909840411) (lf 7453232280287582666764) (lf 52232909840411) (lf 52232909840411)) (lf 3244331)) (node (node (lf 1302673) (lf 139652204838996) (lf 1302673) (lf 1302673)) (node (lf 12819194011) (lf 1103490769752735756) (lf 12819194011) (lf 12819194011)) (node (lf 7181492323) (lf 999883785980035094) (lf 7181492323) (lf 7181492323)) (lf 3375461)) (node (node (lf 18143619751945) (lf 1144050653250650152) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042054213) (lf 1103492972668338246) (lf 55531042054213) (lf 55531042054213)) (node (lf 1007699) (lf 101166076002340) (lf 1007699) (lf 1007699)) (lf 11543085063)) (node (node (lf 8338730055520019054755) (lf 1144037459110920244) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7449731143) (lf 7305658325498614562824) (lf 7449731143) (lf 7449731143)) (lf 14093884496544902398014) (lf 116555346771979))) (node (node (node (lf 1105927) (lf 15301640244) (lf 1105927) (lf 1105927)) (node (lf 1369129474381381648) (lf 9371972926716181774420) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 990912328639266970) (lf 999880487445118996) (lf 990912328639266970) (lf 990912328639266970)) (lf 3506485)) (node (node (lf 3288473613) (lf 15435907174) (lf 3288473613) (lf 3288473613)) (node (lf 12953575607) (lf 8254783510) (lf 12953575607) (lf 12953575607)) (node (lf 15369789605) (lf 101166478606358) (lf 15369789605) (lf 15369789605)) (lf 3260783)) (node (node (lf 981871590588432522) (lf 8412670155297269645356) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 1026937276964839556) (lf 7453115184498247565320) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1108019663920054450) (lf 909828290939273254) (lf 1108019663920054450) (lf 1108019663920054450)) (lf 14630469643)) (node (node (lf 94569074278532) (lf 9371972910223507357750) (lf 94569074278532) (lf 94569074278532)) (node (lf 5704933443) (lf 999900281473581064) (lf 5704933443) (lf 5704933443)) (lf 3514795) (lf 10201137176))) (node (node (node (lf 684626317392527492) (lf 12885491776) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 34638307581975) (lf 9371981937213971415130) (lf 34638307581975) (lf 34638307581975)) (node (lf 1826911) (lf 6272640663966070390804) (lf 1826911) (lf 1826911)) (lf 3211591)) (node (node (lf 10403094675) (lf 123151745187880) (lf 10403094675) (lf 10403094675)) (node (lf 35738356162593) (lf 1103473179177041956) (lf 35738356162593) (lf 35738356162593)) (node (lf 1108012517094375590) (lf 107759522054166) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3187075)) (node (node (lf 14966579355) (lf 1144008871808679980) (lf 14966579355) (lf 14966579355)) (node (lf 99739700883462732043010058) (lf 738665108095549448) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13798732086666477748278) (lf 891820490707484740) (lf 13798732086666477748278) (lf 13798732086666477748278)) (lf 123154362794024)) (node (node (lf 127005875364007) (lf 1144019866924957760) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132995510293) (lf 666609713886167052) (lf 51132995510293) (lf 51132995510293)) (lf 3293455) (lf 981868287690866712))))))
set_option maxRecDepth 524288 in
private def p24643 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18a22d6c70f0b591ba638685ac8d7b1c142d6469b8e1616b22eac7090b5915fe376857e8a931ba42a444c18d7a13021f2c69b07c9004e2ea80128ba7174c00945cf8b9e004a2e6c5cd0025172e2e580129ccf03840308e669c0301947004e1b81fa018c70d4e9b82c63a6a751c0e7009201f26edc0951bb50e2604b8388815f024405740ab812202aa100c06b04010e2e04b838a871f025c1c7420580d60812101c06b0405081e0358206844f0254113437180da0dc2042c069010902a604880a8814f024405340ad812202b2272c56d09c9104e2b7841282bf024c0af4ea181de38aa74fc04f00fd082603582089ccf399c03b4e9d8452077a74dc08b01ee055a325c65d0dce192a71fc0e31c7d3a6616882429cc705b4032827f1cc512be0bd84af032d3a5e24e8e9587da117a337c6b10cdd3a4e2d9830e9d23357c13f8cee8c331bfc30c4e8f8112037c118803f01353a3607a813902593a2e0e78d989d1306c40f24441809e368a21dc4410876366a040c02100360202743c3c701ad3a1671c809e9d070bfc0c44e238cfa17926fbc0591bed02e671180b89d0319fc347c7010d1d0e3604b838c8c13182437f8e129c5f108c1ac4391812e0e42340c16d01161a02318c27f0c611a0607e827f0ba117ee05c85fb0dde1a047174e7f806a027a2ffc0b90bfe1ac4371852e9cfb16e416e412f80c204f40974e7b8a02079273cc50d0705180630080b88bef17dc05c41e983d207d2375c7070dd6152273bc14b023939d6030820d007201da329c5e90ca539ce09e80e1041e18c22fec5fd017139c617f825e9c1b16e4297463180c238b4358863103e600340028e0c9c5b01842f686111c59388e71181f69cdf018409e81328cdb1b843364e15802602e470a85cc8c871ac43214e6d86220aba343c6710d0d38e671c80b89cd7014c11e8e698366077a2fcc5f90171399e72281889c1306c47044e658bd217d2731c0fd0259086e046821a8c6f18dc728c5631ca118de31b86f89cc3095418346378dce18dc1094e5f8432090a72ec60d0c49396e37a86749cb3218c72bc7eb021e22ea2ccc5991cab16b437987070e09394e37386369ca315cc2cc46a98e0e1aa237ac6f70de9393e2ff80b88d3b1c1c34e45db8bb616b2726c0e91bf51c4638987111bd518ee37f863a9c9701346d14e4980d203bc0424e4785fa097a316c6ef0c59391631285e98dde17a271fc065041e38fa041c0690096020a721c063025d174603185d09c8303c425b819c9c5315a41398de90b3117ce2f98e2904b538fe01b80769c7b1c042f94dff9bfe096a6cdc5490b5a366c374463d8e0218f2711ce230c5938c60328e309c77058c05c809d1c7317dc37f85f09c6f212443081d311ad176634380b90bb2180271ac5fb017138ce37786809c6306a40fa4e2f89d60c741b64e2d80ee000c0964e2b809a36c212cc09b04b217cc714c7010ca1389e04b83c301ad389671280b88cab195405c460d8dde1832712c60d1c471bbc2fd46558bfa36fc09645d1817217ec2e8860d0269175e2eb8654929314944a44dfb812237ea710c6ff0c1138460318e109c3f018c01c80e1027a387603b8dfd817237f42f24e0984a201ac14782008c5738243154e1b82d604b270cc2510535385e37f862a80fb01a403e461b8e02186a33ec6ff0cf9385638085f89c2718840c54e1181fa383e05c85fb0ba21834097460f8c1e1b843174e0d825a01dc705c6091c131bfc2f246058e0218126dcc0971b71381e2eb86309c0b372c2104e038e2a1b4638386d083d318c405c85d70bfd07860f0801b03d138060d481f29bff02e43278dfd8dfe17da6fdc051014d37e60358251036208026fbc411024537d603582510362080a6f9c5730b7a37c66c785969bdf007401781de8e07013c6d345e38b7a1c442f186698e0616b22f0c5e10cd106f60dd81bd0abd37b62ba85969bd715cc6f14de98de6196638386588bbb1bd42ee86750601379e0da80308b7f15ec2df4de5830a0c0a331c7130cc5378e2d185be8cb709d40dbc5ad036e196a6f0c4750b691a7e37b869e8c2f16042e245df8bbe185a353c7130d4d377e37b865a9bbb00ac01684cc9bb709341134dd98946375e37a86f70d6d37562bd82d50505374e00c802d06b1374604a81b3049e089a6e7c2e5058937362d984770332065c0bc830e9b5b0c9c6d64dcb812e0f2419383909b930b3c164466b8dfe19aa6e3c2d10b69371606180d3032d370e036858f06e137063418dbf8dc2183a27bc37109e613dc2af4dbd8aca136c6ddc5ad0d8606de37b8708836b06d40db855e9b730f2c1c84db78b4236d60a7843480ff03b4034814d00fd36ce0a38434833f02f4065819a8333067c05f81989b6301a40404daf81a2066a6d6c09707920e2225ac4b50b69368604b83211b4136ae1e28da980da0c7c1b84da780d203bc0404da582f612c41e3849c9b4701a4077807e9b430e841e183889b1316b418087050e0e19ca2edc7090bba196c38285db0de636226cfc4690b4e0df428d84431b3b16b43538d9b8e261c0a6ccc5630b3213546cbc6f30d831c1c3604d95846e16b432586e70e15364e23c85b49b23169c234837d0891363e3788d8d8e261c422cec5630b39166e2b185770b35362e2b18d898b3614ec1394209837209341044d8783de084a2cbc5630b2d) (q (ReplayFast.packedGroup 6 0x1a9613a86610d493e361f4845e9f17005c01381de9f131a6c36284d29f0f1b542884f85802e009c0f24f259e4a14426cfc3dd0906367a7c1c5970bc21bf2222c48308893dee13a86611ef50c4e16883129f033d542004f7f8b660c4a7bec1c91a193dee37e8596924709340dc8202922f382c096490f9246245c19e890e9d0306c41014383876e0c741b68e8107053de603281a30b953dde1dd831d1eeb13ac1b64f73811e0ee42fb4f7181be03945a84f6f8af216f2388c7110de11ed66cb85968f5712f426c47a99ed2035c04982c885130a243d4833f0f690a261a0833b0f550a06140853b05113db60b580fd02ad3dae35c86e89aab35546b380e30776383a296c50d0a593da604a824f01ad3d9e07a80fd17e93d962f38e3d0135383e0318e0e9ec7016c27181e49c3f05ac70f861d02ad3d860d2822b043917ce11885f3013d3d6e1e48f5a9c4b059471281329ebf377c33a4f5d85be09a4161471b8976135223bc6b90e35049e23b85b48243049c00c81209eb70c9c1b84f598d7a1b4a1afc54509b10d5e1ab801d06bd3d5e131866104e53d5635186e89ea7120c23284a49ea3146478e4f4f8d3a1b04269854308013d361f484129e970d3c2094f498d2a1ad2289c51d0cd21b3c2894f478b2610827a2c26305aa0a127a1c69b0daa14527a0c34f09c93cfe2c982989e7b0b4c1624f3b8906111a79cc08b011e3c4c1ee86ab0d3e100a79bc6f30b2d3cc679882749e6b0ccc2694f33898e13140184f318a76165a797c3e908b13cb61f6845a9e570b3c2da4f1388ce3c4a794ce5b060508e632682389e4f0ad42da4f258daa1a6a791c5ad0a6a165a790c4930b8d3c7e0d982269e3b023c0468f149e37165c78cc6f50da53c5e35586f50b2d3c5625e85149e270f74224468580ca1a147198e071c6a00240fa4f11811e0eec2fb4f0f812203a406b4f0d8032077a785c47508bd188e0c486230135388e02a80a880f70da4711807a9e1305ec0788e869e0f00f403180dd01361b9471085f085b30bfc16c4f0585fe393c33782d88083037c1ca80410ded3c0e01d837306d2388c03c4f019e022ea406d8c2e9e03038406e8b5e9dff11c423c815f003202a2024c04901513bf600f815e9df70fb422c4ef98b16171277bc09b0c46062a77ac55f036a00c426281e69de70bfc0b38e669de305c413f812c9ddf138c1ad4eed87da11c424484589dd700d404e4ee9899a157a748c58d0b850ca619583290abd35f67488d7c9dcf0f141b84ee587ba110a771c41106b93b8631681f28c57068c73a862b03e5123e2c5848f0b8d3b7e732809c9dbb11942ea4edb81aa0f6276cc4b103353b5e17180d69dab0c5c1b34ed383160274311ce3d0c453b46191835c9d9f11bc2d64ecd8136044c303c6070be93b2e302811483ef183c0fb4e459c8a062a764c02f03c93b1e30186210226062413986590ce60c02762cdbf0ba53b0e1e283d89d8309042da4ebf81d60ebc0544ebd9cba062273fce7f0bc93aee13c82a89d73079c75bc02f06b5397672e8e429c2717dc7094713822a1c4c3014eb58042077a759c47b0b693ac60da81e6854f0c341534eaf8b16170a756c16b01fa390a755c03d01353aa66dd84d89d4f00ac0f34ea589c60d72746c60d025d3a1607e81630be218640ab4e7f9c4204ba055c0eb075a02aa73cc31f06b939ce02887049c7717d470fc60d1c8538360788196864b16b433b830286470c94191855e9be7162c24785c28e273884721470f8cc6195a386c4690d750966025807c807f082c06f803f04620962385c0f107b11c2634c86e88e0f18bc6df81348e0b03ac05347018b260a7a14ec04901ce36c214ac2950aae0a72320c6410cda0b6237fc3c11c19096604482588def022474241e980ca07a205cc06501711bbe06e8e3a89ef01b427b46ed82ca387a373c08f1cf11b960b28e8c825f059409746e382ca39ca370c0891cfd1b6e02b81de8d87168c6f945bf8b4616fa03dc06100f501de030807680f3018403c45178b4a145a289c5a50a2514562d285148a231694288450f8b4a143a223c5a7088d110e2d3844289af159426b44d98aca13620abc08b02ad07ce03281f2813f022404f421d811a08720acc08b02b10da603383688137022404d4381811e0e021b3c06706cd0db6033836c86d7019c1b541f980ca07e20fac06503e907de03281f6826b018c09a413180c604c2099c063026504b6031812c86ff023c1bf409d8112027213ac56904e909de2b48276880b159c20244098ace1022203c567080d100e2b3840284e715a4139421f811a087a1c1c08f070516ee2d185ba8893169c22444458b4e1112200c567080116f62d185bc8b83168c2e044db8aca136a269c56509a513562b284d48ccf1bdc33346158dee185235ec6f70d851aee38386bc8d2b1c1c34a46478e0e191a2e7c6ef0b9d181e37786068aff1bfc2bf44c18dfe13022fbc6ff0bed172e37f85ca8d1b1bfc36d46798dfe1a3233bc6790ced198633c86608c9b19e432646398cf218e235cc6bb0d711abe35d86ae8d471aec35146998d761a62345c6bb0d151b5637386d48d9b1b9c36646978dce1a5a344c6e70d111b1637386c48a931c4c2a446cf8e261b3a338c6710dc91ace33886b28d631ac437143e58dc20f92313c6e10c4d173638085cc8cf71c0433d46298e02) (ReplayFast.packedGroup 6 0x317e37986591f2d17ee379869d081106b603681ad196212b41ba81ad00d201b45b9806b190e317c64b41ad835a0dcc2fd8c6298bf083c3bf4b778e5e01d43bf45fb835a0dcc035805f0046005421184ad1916317c655842b096e38bc7528c751ffa0e8463e80e11cea1c747768cb50072068c2f38efd063a319c07e85cc835b06b42148ffa835b01a45bb81ad16de04dc0348c7b029e2d9a0d6c4ad0bf506ae0d681ab0a9118562cb85490de10dd6034849f06ea3fec30a8b6f0bf6053c5b3813718f701a45b2816500d62dac0368b7300be2db45bc80e5077e13ac63b836d0016003c7074c778d0638cc6df8e35000e390a2fdc0cf017a0f64034806b16d62d940368b7300be10d423d83e71ffe104c5b383a1075a05945ba8b4b011e0edc06e85fb16f1185624f837500da01a430a8c6b8f222f6a30ad01f06ea1854035806902962eec5d88be109d61da42808fe68d6f12f428c84d48c2b0dd47fd8c6b00d2129c35b86f50c2a0514639814b028e2e82639c59d0e6d31ae1ba87910e4301ac0348bbb170a2f845e581a302ca0efc275820b01ca1c840f44c658b3a0de4345c68b0df50dd61ba8c8f0f23052c80f47778cb209da1bacffb019e02f40368c6507b232cc0368c9701c61ddc0e08c6b06ea16cc1d78c07049608c43c8437580da325c0358c87041e0dd2635c03900d601b4643839318b6017c2ce86fb0d72129c09e81651cea17942f38f111c7a32bc04e877d874a301a1bac7830b3a1be437d86890d720dd4251833308d611943bd8f4d0ef91dde035806d190e325c1078c5b0f06167437986fb0cb21ae425386e304fa09cc3bb4c6586e6318e3498c53804600542b7856d06ba2b42349c0cf017a0f641c9806b002a00846298c85195a32541df80e3041e1a4c65483a3074a16d47e58c05059e02240cf8c630462077c63d469380d6321427583bf18b2033c05e83d907260334065805f003e0084047831d0d261434648822704520b3c6ff900102d6057c6324c5387260e841d683ab18a616d2634c14f1ffd318e02f80e3041e37fc12d86511c7a1b84630cbf718ab05945f94c53819602f4035805f059e0b340cd8c5518d232046298c8917f603840b2808f076e00d437b86ef045a318c15d8c7e98ab017c62a8c61193631dc65b8c0d01c6083c09e8165011e0edc62ec0351c393156034805f077e31547808c7318ba3264604813d02ca083c04480351939315627583bf019a017c010808f063a1a4c286822718aa2ff46468c6b006a036c107813d02ca327603b85e91fbd323e06780cd017a01b403580212066327c5668c8307b20dcc1c98c9d07420eac65085b5194a0edc18e84eb0d26143464782cf044d40ce8199037828e3ffa819cffb206604dc7f88373086a40d62088ceb027a349a819d0330e4d360e1c9806d00be0dcc01d8ced1a5203840b280770bca179c7888e3d1b060e9404e8c4ca067109c81650319ab6083c6b94ea5804600547524fef9fda3fba817c68500160db27f4c06d00d63fa46ae502d803e0054092502b89c63f9a814c56d0b69409e0368ccb027631c2812c4751df93d2e1f3847b1e951cd62b985ba8e6316ac231846b0e560f9c209834f0e62134c25e8734a04709fc71245d98bb20db2186c30d033940860a78196a033022c80c501f803e005408e501d863a0dfa80dc4eb0a5d40660b58e109dfb032c77e4309819a032c18482faa02f1bcc80ac65904e5404e13f8654a023074c29084da8c0f027430381149f4314847d0500780d2401a807c10f08113c0e18b8f02a01b01b40358069177e34ec1088d56a0173e6c1394ffb80d23fec09b84251ffe16848019007a00a401c5b78069201304e45c25007a00a01a45d05005a00a04f409f8c56a00b31b409d8cc48e0f1c1c0fc5003803e00540915001819e02f46f083d89fff032c05e81969ffb04ec09e8c74994701a45c68bab02722dda5efcbdf19e204ec6514ffb885a1c9a7fcc0f51c1d3fde16683108e871d0c3934ff584d20a7a7f9c07517413fc6036806919da2f6c09e8d289fdf01ac0348bbb1aa6084469b4fed841e083469f4feb80220db27f4c06d00d22f6c1078d749fcf005401081e48713033c01183a308a20e2216cc16705b1382e70581329fcb0b3c1624fe3834607d27f0c4f91d0116362c685c49fbf037c71a4693870214ac35886929cfb05d473e4fdd803604727edc4551b593f660b881349faf019c275821d811e14340d4821d03ea3e567eb8632843b3e5410e86451faf19c42954f9584ae3e542954fd5830a3f4e794859c9fa31a6c36a850e8d5b1b543564f5d859a3d727e7c85f0fce043c45b47438e86043c3ac4fcd8de61b042694fcb859a16d27e4c5890b853f1e29183969f8b0f9c7e1c5930abd3f0619f8fbf897a134a7dec5931f713e3e29c853b1f1d3eee2c682e70b8d3ee61f684591eb610827dbc1791ed13ed619f8f4e9f671a6c34b839e9f63119424184429f5f0b541814d819b022f841b98d849f5b2eec6ad83731ab93eae364863904253ea66a88d5f0a1a358a7d3cddf04e53e962be84bf1b353e8e2c485c4988308c46204fa18396136a7cfc6a30801009e0488017012a009c0f282489f3b13547cdc6c50cb93e661688091012a091a7cbc26304e93e563588e4e9f2712f426a4f9187ba100a7c6c097012611cc7c64f8f8806))) (q (ReplayFast.packedGroup 6 0x16d237bc06d00d6337407a80cf017a0f641c9803716d1186606780bd0e4e0f641c9823d035a04fc036806b002a008437b86191aae31f416781de8c3301b430c8fe9041e08343e58c4919ce2d947f3822905a2141c75d8f068c3304fc070803700da01dc2f285e70bda186471e85d70f2231247388c4f056a2d9a5b4c7911d1a17d25b3ce9b18412d9603683191a852d7607a812e8def08f439d85b30b621bdc3e5cc6b00da40341068d428ef712cc2da4727847a06b409f842b0e4d0c6600a8eb4847b01b403481ad017a00545ed8b8901ea1e2c5d3813902ca390c3068625047a0c6406e877b16b90c6624f806900da2e240b28139031508f6034806d171206b45ed878b174e059407a81391c8618442eb860b00d201b45d380cf017a0f6411e803d008a2d741d68be8847b0e4c71e806900da2e2407a806b177e017c3c88b5d075a2fa41d2823d17de2f1c18c87c8847b02f400a80a7045201ac0368069177e08f45da8bd10416039412d423d817a005411e80a68f9302340d485cc8f7300f43c8c0dd01391e2e0a78789819602f43bec4b7032d1bde00a80211d82077a2fdc03d01ba181a1d3c5590825090628e8598835b0e9c2fd8241035a033c05e83d900d21684634879116ce31ec09b8405886a08fe23d83e7082506b60678241017a0f642fd83a7035a01b4035806900be00545568bdb17762e145ec83bd02e60c5c6c08bcb09d60db4343872116b23afc1d285b517ba1bdc7eb823f178909062fd8241080a01a425b879116cd1c8604480df0c01101612085fb00d212dc5d042418bf601a412087c916dd09062fd806d00d209043c88b72848312cc0d683a70bf6101412085b4880b01a400f80150ade101454f424180d209043e48b6484830ef40b48721048216cc2d8806900be005401085a10f222d2c0ef808901ba371c2fe82af055236fc09b82790265090600a80210482077a390c47f017a0054390877b87a602a2390c72100d21f245b6472180d21dec390879116e11c861678721084613943c4833f0f151dee03487c916d208c45a545fb80da01ac2fd877b1aba1e44643477b8ef600ec2fd81ad00da1df425b87cb02d21ee43e48c9e8f73127c3c8806d18b6038464b820f0f711f2e0368c710f2234a23bec5fb0efa1f2c0368c690f2231c23e5c5fb00da327c81b8d288efb033c05e83d90ef600ec2fd81ad00da060c3be8fe91fe2360c6c2477d82d2038406780bd07b201b402f879118b604f46598c970782083c03b85e51ee617dc65780890ef91ee609e8c7e8f37163c210477f8462027a3bdc06d074e17ec6bf8791194d1a4e37c859c8bf71a4c2fd8373074e12dc3bd8c59027a31ba3bdc6930bf604dc5bb46938bf604dc1b9877a8bf70dcc0d683bd074e01b4035806900be1a4c0b985fb1ab636046b984eb01c6083c8178c8a8bf70dcc2fd814b0856318a2fdc3730bf60f4c3bdd01f18c51a4e675879118b117ee1b983a7035a033c05e86930bf610ac1ec4693877a01ac02f8c5318b232143498173096e319c6378c95180a04f40448c8a8bf7033c05e8b7707b10e9e0118015074e0d64213801500460e9c2fd85a106b2102c0d6847f00da10842c982aa874f17ec00f80150f360e9a38ec06902d205cc5be43a787a606b438e87af06661a4c03483bd16ca0e9c1d083ad02e62dd45a5806900d62dac02f8b7916da3ddc7198fde874f02240478b4b074e2dd239cc1a303e51c8603685590aa6108238ec5fb0e3a1ee40368069096e008c00a8b7318b631c409e83d306b210bc393471d80da17ec0d6847f019e02f41ec83ab07421ee462d8caf02e60ee438e840b08b2109c0368c5b00d22dcc23f8fff18e2108409e858b0e5a1cbc24187388e3b01b406780bd07b21ee41d68c070b4201a40368b730112316c0358c8700be10d409b8c8b192d17ee036871d191e1c7403485fb16de01a475287cb17621c845d045fb98ae008c00a871d06ba0ccc7528c910a0e3fbc3bd87830efe167423585fa992310ac8014c578046005438e8359075a0e4c0d6806b00be315c6418c0102e600d406d8ea518f208341b28c928e3b06b40368411193e315c1de81730e3a31b425b84271ffd1c760358c8318ae01a45b7805f030604f40a9871d1916324a647d02d193d1f2e0a387ca991b15742ab84209917038c10785f71c1e17940018076991313ac7f14c81835207a263fce4500ed18ae106862a98fb31ac071806d00d634ec61e80390dc308c43708e6500ed31ae107900c8e231c4472841d783ae096c314865098cf02f400a80a886cb068c11883648def02f400a80a686cb1bdc04f83650bea18b40fa47bb841607a23d7c023002a15bc2b6835c85130a243d7833d0f750dd62338f90835b0dd43e481ac96ef108c80147cb8822400a3dcc4110f711f26211902c8f73052c801479b882210160a5811e86eb06b41ba8ffb0f96319c63587c90aea165c37986590d3a31f41b98b77080a10d43978fff2069101621387b9080a151c13a879a98fb06b400f80151cee0dd463587c918ce01ac0348bbb09d62f82635c375035a319c635806b00d231f45dd850117961dfc1058fe7176131f63c881ac98d7008c00a8c6b082231d6280835c98d70dcc6354b7782962dda635c06b0efe01d4397814b2061319e0d6902d18ce0dd42138b7698cf06b4036806918d5) (q (ReplayFast.packedGroup 6 0x167472187690de2182c2ba8e3d0b9a1e440d58b52896701a45cf8b911ee205ac7fc4289896610bc14485b48c1301a402f8ba5047a2d6a144c0690ada2abc1d982888c0f0edc07a80690c12181c256877b15662a94555862382e60332303c0cf017a01a41ec868d02ca188c0728aab0c0d1a360348aa50c0d188e1db8e0e8c13188c03484ad0ef62acc5528aab154605cc3044623819e02f403483d9075e16d45528aab15460594304c0e51c210e261c4852b011e01a430483af074a2ac42da46098a56033c05e806907b21c8c217877b0e4a0cec55743898a56022c047808900d22a745a78b5f071216d2295c08b0112023403480a7169e0aec5aa427d8c16390a0cfc18b02ca03d472e413181ba188a010c09f029e04dc0f681ad06e600840988ae51a4201ac5728d1915ee03d406780bd1c7e1794710871f1a6212b41ec83af014e16d2098c02103da0dcc0d68037013e053c09b806b02623464613902b06c6036c68483931a2a084437041318042027c0a781ed035a067c09880db01c630a2098c36307420e4c0a7813704fa04c21b1c0cf017a008c00a83d9085e0d62098c03701ea30a4098902b1a1509f601b80f51c7e179413e8c2f2056023c18e8f79184909f671f8b3f0bcd067e01081ed06e606b404f814f026e03d469085a11c7e083c2f28e210d1a1e0c38f8ef10e2234cc1df901a804303840f68373035a00dc09b819f0dca0d8c01080cf017a0f641d28ae502ca06b407a81ed00be35e404783b7063a19542fc85f704fe09f42e681a31d8d00863728373006e03d42958c47004204c46a0452b819e02f41ec83930dca038401b8b5d0c1636fc71e85eb0f2239d48158c3286c7038409b8023002a127c256842f06c60f4c1ac436382ca03d4304871f1af5067e0f68373035a04dc215816501c200dc0cf8363019e02f41ec83a10726059401b80f500d61e242958b69186d14ae03586f70a551e261df83b71ad51bde044808f187d14ae070803700d6017c2fc8e351c7a17a43c8902b00ee08446184363819e02f41ec839300d6017c61d80890f22359c2f883bf0bed067e06780bd07b2059407a806b075a0e946b2808f1aa900860708037002a00845ae860b1c7a3a7404d41318346083404480db1cea179470b8f7906c607d206fcecb0c1503360728e0e813f027c0d6813702161e2480340b5884e065a04fc0b5019a027c309868703da01a45ec831700d62eec0368d81077e3dd204fc0cf017a04c425b83d900d202d409884b7017a01ac5dd8b85035a03d47788bd7155a032c06f8b59013e0e8c2da830b0335037e1d780de826301a405a81ad170a03d45d081651c85037e25b85b50616067a04fc1ed00d202d45ee83b7011e0e4c0d680cd17b2011418b8b8501ea2ab402f8099013e0ecc2d9860717962e5406f816b0bf103360d68069016a2e1407a806b17762ab40f68ae516b200f4098839307420eac5ee831d013e182c778852b17ae05ac7938b94813f01ac0348bbb019a017c0108e3d0f922f141138229013e037c5e5452b816a01a40d68731170908f601e808902ca1e4406e8e3883e3059471d87908263033c05e8023002a2c5205ac0b501c6036c0f683731ae62b9462240b5835a02d40f6837300d604c46ad8e3f1ae504c60d68037016a01dc8158fee816b08f437b85e71c7a179434681ad006e07b406780cd017a01ac0108ae5016a336460b84b707b20e4c1d08cf3013e33bc1df84eb0a561434114822719bd02d63d785e51c4206b401b81ed019e02f403580f5096e0f641d083ab0b6a390c09880b5016e05ac0f88d05056a35f20f8c3930bca19e433e85e700d6017c18e837f06da173421b81f11dfa340a5b2c1650e6303d472146f780d206b408581530bce38f40f68373006e033c05e8b6507b21cbc1c983ad16ce1bdc23f8ffb18e61bcc37d86c10d721cc42514b67998a1e4460b4b658bd6189c24f84ad0dee3314678816903151bde0d685e51c4203d437b8d2d0e3f05cc72146f78dee06b211ec1ed06e601ac6ad85ed0bae179470b80cd00da01a40108d811ae613ac107825b1c6208a41138d6e83db06b406580bd00da01ac11e81ed0e3e3574676813b096e3fa46ba80e31c7e17b42eb825f05fa066a59fc037164738f404e4b159c5e0f62572c0bd002a0eb4054473b8462026a393c17302591c7e3c581ed80da07b469181ad03da08f40368ccb01ea042c813806b1a3638fc2f285e70c0a38f4071803700be04541fb871f1a5e0cec19a809d0f9230b468f8e6b1a223de40478723074a34d238fc06d004600541ac8393075a027461646e581ea1b9237bc0f51cfd1b9673f8e3e8c3337f471f40a7817a005416780a683db01b40f6816502c6059c65e8cf7056a07b40b2806d02d234040b18cbd095a01b457280cf017a0f64303d0250b6907b611e81ad027e038401b80cf019602f4036801f0e4e0f641c986190dee2c5430385b508f611d41d5815f0e3e1d64591833503da17d43c88c49041e1cea0f6c13f01c200dc036805f0bd201dc71f8ce70c1a03d437281ed0b9d2c8e0368c5119f6341c7428790957f1e447328e3e8c0f01b42b687af15ca2cdc55f80f50c0e0cfc3b24b15819e02f41ec813f00da017c1d283af0b6a2b9459f808f16462d0c1dd8c8a8def033c05e83d9047a01b40d6806b162a1bdc61e87cb875e) (ReplayFast.packedGroup 6 0x1a4010809f03da032c05e8015014e017c0d5902116f906ae06780bd07b20dcc253878b0756332202fc0a7002a00840f681ad035600dc1b98319071212cc2da839300be11d477e83ab0746306465d8cfd0112121a259c389075e129e1b983190b690e2606780bd07b106ae00a80cf017a0f640d6802100d206ac5a6803d0112029c0f6805f07260e2423a83a31dfa2e2c5bd8487876e1bba1c4c069154216d20d5c021014e00540d5430982ce1c420d5c0691542033c05e87cb07b1029e00a8021013e07b40d680cf017a01a4634838906660dcc02283d9171e0efc053806917062df40728393035616cc02f8b4d07661bbc1848b7b0e3a3bf422a8b8c8713027c00a8c6900d200840f681ad019e02f402f838916fa06ac5c383d915ca0e4c1d08b4d171600f41db831d0f2217c433c837f086e3bf43778b7a871300dc06780bd07b21e2c1c9838915ca121c607902b01b6330c66082110be5121e57280cf017a0f641c9806b2056121c253820d0422335a253c13f01c200dc03580770bca179c70b8e3d0f22304c6448c1e890f04fc01b806b1822333c55f8cd087131e2c0358cc919b6038409f8ce519fe083c71f84eb0bca17b470b85d71c6239c467082b319e9005601081ed035a0e241b980150ef60c663d78ae2802b12b425b80150632058c0b38169197e0ad467c4319999a05bc0ba8cb9056a331a00ac373006e12b425b805f002a33246668ae5077a303c661808901b617e471e902b0e76330200ac373095a038409f8319002a121c0538c18890f01ac02f8ae50742304c60e8c1b077a023c30c8c14802b02f40118015015238bc60c4319827e038401b849f00d63b4c0c58ef70726189411485e900ee0c64243820f0422333a243c373004600547178ce4871301a40108aa10ef6029c2958b4d00d200840f684b7095a2e3438e83bd16fa06b401e80dd061301a402f8b830bf238f439d809b16fe08a418c41ab80d202340458b8105762dea059c47b082500860d6809f004202cc0d5810b019e02f42d080df886a0f9c209847b07b102ce010809f035a0ccc2d080b302721cdc632809f0b4200840d680b30272059407a803701be10d41fb871281bf127c05980e1035a027c2d080210272059407a8e430c1a18940c682fd055d02ce0118015061231d404f85a1004206b40f6838901660ccc06f83790d121be463940df835a00dc21181ad03da027c01083890166168406f8dd718e50c2618483898f16027a184c09f0b420ccc01081ed035a008c00a80b30e6e1ccc2ba85970de61be437d869d0d121ae41bc803701be108c717872b07423bb439681f188ce0f7420040df81ea1cbc21a84a707ee037c38f40b38b421ebc07a810b019e02f4035806900be04ec5cd8ae516a22e7c01e8f71061210d41ec8393069e02cc0f8430980d201ac5cd808900be127c3bd84ad194605cc1de87210ba21acc13c827f090e2e8c2db830886cb00f4769436383461eea0f8cfe7173106ae21187428167068c105877f06ca17d40958ee0804306b404f81ed004202cc0d581f085ff17742ce41f185fe053c09b8363072607c213ecf6b095107c601e808900d601a402f81f117362f040b280dd0f220edc71c41f1807a026407a806903e22e7c5d48f71063a09f40b5817117222e8c1c4867f1eee2eb21c4c06900be1f2415f8b9c84fb00f407a8b2304f907c601e80f503e10bfe0a7813701ea01a45728b5f16a2023c1db80cd16ad06ae05983a106c502ce010809f029e04dc0d680f503da033c05e8069071206ac17f816501660f641c983a509662d6c71d87b88967033c05e83d9074a0e4c0b280f500d2011425983bf04fa38f43c88b628967033c05e83d9074a059403484b316ae03947fc44b382ca03747fc42898a9e08f62a58420816704dc0a7838905fe03d424f84ad085e12cc022828902ca01a41c983a5047a02cc1de8ed316c108f6034805f0c4608f45ab462382ca03d403480e51da6188c5b044b382ca01a45e78bed01ca0ef470742ff85fe03d405e8069002a2e7c25984ad175605cc1de8e0f1ee20e9405444b380d22a9434680cf017a0f641d28bad077e0ad4259468d819e02f43bd83d90c0f0e8c2da42ff81ea01a417f83170d1a02dc05983bf1cba181c3708e8317591b860348bd48c0f01a45f342ff81ea01a45d28bcf17c6059407282ff1d7906ae0f680210712027c0a78137035a03d4035806900be06ac30383b7063a1a345de8ba5179e2f8c0b280e520251a3607a806b00d2017c022868d17362e7c5d181711de209fc32a860b1ee217343e481a3173a39ac5cc468d808a03d4035806900be05943048bcd17723bc413f860b0caa17343e480dd03462f0c5ab8e6b175d182607a80cc8c0f01ac034805f17522f045e98be502ca039413f8655077e2fc20d5c1ed0042027c0a78137035a03d4035806900be06ac5d48bc117d6059418b804504fa186c3e48bc9057e3db45cb41ab813e07b401081ad076e06ac05385b30712053c09b80f5019e02f403483b307b210bc3038bcf174a03360b280cc8c0f16cc1d9828887fb077c27242898eb20cec3aa41ab83da0c741db809f00420e240a78137035a033c05e860705120f641c983b30c1211d423d80451dfa1d643ae83fd067e169c3b284b3085a05943ac8567004204dc0d680f500d601a402f87710a02)))) (q (q (ReplayFast.packedGroup 6 0x146c2ba8bbe9397098c4e54b558a36299e2b98bbe927f073c49f4a6188e22d523c1cf8f0f05029e16780a7047a090c123872180a61c8252dc50110c1288e28d85191465282628d8519147527263bd89a893570d040658d971ca126a62b387548ef7146c28c88a88c0f1644210444f8a4a2ea2053c23d0ef615b40538f2b089e15b41e1838b065e162c30340a7847a1dec28380a70432140445d837b135215a44d58a2716ce298a4d5c56906f626ac5b388b893570dec51489ab144526a6572899316ce26a2053c9c911ca08f43bd89c910c615b44e182cf115a239c2b985970de6196434a869d06f6234444e833b014e100404c85470496272e0e0827293931dec11e89c90a020dec10c85671396282252cc3c30715272e10c837b0a02272a4e4c21906f614044e488ae94132d9c47049cb8a3616942b389cb0eca238a4e5c56716cd272645889ab1155270e2388f2a931f0fd40ae845a8f57073c38d471d8aae1c723bdc219047a0dec3bd8b5d1f921eac4c787911386299c5128a61097615d402f81cf1249270e3c888ad0682147c4728fc90f2202f446f498f9f921eac4c78bc114b5263e2b488a916ce235a3d5c7ab1396159c4c78791133a27241a0851f0179263e4cc89c316ce27023bdc219047a0dec4c785690ef629643c88a2514d2147c2d186e90d32282419e839695a715a43b44a598ad2288452f8a5b16ce168c28d8a59153a14dc2828bbf14b91dee4c78219047a0dec5e187910ad21dec1ab842d0242395c45683410a3e2b4c5ad477b8f2215a4456851f0ef623925e1c98f043208f41bd8bc1915223642b485a50a362a7437485430d46100419d8898977f15a42cc4b678a362d9a5adcf550811263e10c823d06f61d0c3d58567177e263c21687ab10c6159c5ad877f0dd226647e786a3067610225dfc37b047a08644e587ab0ace2efc4e189cd178226725dfc567177d2f0628f8768977f2d6c3bf8769138d2ef619383c907152d6e28d87911331263e5ad898e939727143c889ca87530b3c1218247079e0ea476083910aa200b46e482c302fa057a5dcc5011f79029605281db048508f611e8bb7859e0e941234bb58b4a12f428c8baf9b7613525d6c263202d2eae28c8768814b00c405282469753169425e85191fa12e9e261858f0abd2e963bb85969747168c13e4713812e00c408e8712973f11ec5cec56f1e552e6e213811c97330b445a84b978ac615944e24b9587d211ec22d8385070e025c3a88b4e8f5b0b5458a4015802a1eb25a7c15d04460b3c1f4847b0f1600c40518351169e104a091c02d003a048a5c8c10b04e92e3e0878274819f008c0674b8d8a323c525c5c54704e51bde2bd82d50b79033e06783908d5b163c27f45338b4a12fc2ba86148a631bdc29885330a2a1ab422446f78cd22a7435386f697130f3c1c84b879e2e2d8a3c1c5970de6196434e87829707151c2014b81a02e16725bfc5731e352df6379859c96f71aec2ea86f31bbe3cc25bcc42d02412dde6ce8b6296e71ab45b14b718b422e825b6c6d31bbe09da5b5c10f0fdd2da6196858508412d9e25f8a9c847b0f3c11e47778eee1bca3c4c8c707ba3ec435586f50f112d8e1ee8fb096c30f747d885731e2d2d7e1f8855e96bb16042e14b5b8efe26325aacb550b851f7608787dc8c0f157c15e85c688af0c1c72d8596847b115c11182cf047a092c5ad856d0c0d2d6e1c88b57803a079211ec45707220cb41678dcb075208f25aac54b0b6908f611e85b496a70b3c1108097079e0e44011802d16a60e8c6e3855107aa3b5c7f24b53857e057c0bb831096a315ac2da4b4f80ae092a5a6cdd70b39115e23a84571e59145e25f85250a2d2cfe0d984e49647317c2cd4b159e52166a572c5630ace26b255fc17701ad26ee292850113752ac63798e509547018c7124a9d8b4a3d0a4d5c5730a4a12fc78d85168f2b00543ca490d9e3216723e4c5731b311eee1a987af80621d4600a87508f57269c4d587918aca1dfa3aec1850fb1066e0bb819a88af115c23a8385012e0b3c2da875d07aa1e2a3aec54b0eb91e2e110815b01ad1dfe2d285190efd1e2672888e48f07100c2a382748eff12f47a1477b91ce1da62d187658ae616623aec06d08411d5672a859c8e87168c2d289cc8e7716942cc473780b63bba1b2c0dd06c91cce0448fde8a571464295472f8a323f02396c56f1f8903f607e8e1e8e57119479d46e787761b9a312c1bb0c4903b60a680ec8e4b14643d5472385aa16fa390c0eb01511c7e2338f388e3b0b346e74239811202343b7874104721d9a389c32108251bde2a184488ddf1bbc5db820f1a891bbe105820d17a51b962d1869a8db306c410042399e3a074c11c86d88dc309a414b45138b4a144a359c2e70b191a360e585210e3519e6015801903c9189614682048c4706c410246198aba0a6a056c0eb015917ce2498f2c8b6f015c09244cb88ce132a295c3410f55132e23788a483db0d0419f890c81cf00d40f6404981ce0122259c83f108e0d0442044a787d2116a191c55f0646121e265803087130bec16682c8863306e46ed41ed81b63d9403b40ed81da02120d6c1ad03da20dc0e7884683db07240e5885e835b206c41681d3103906ae00e811c8197147c26940bd8aea12ec7e68596814f11b41cc409f84c6366a02fc51f1b31008627581f4802b) (q (ReplayFast.packedGroup 6 0x285260ac10f0f051e46114851908d616942b387910baa2ea46ef86f51bda14bc36e863d043606946c54a1588d6169453d8a3d07ba146c397833b14290e7628c834108021a8436286970daa14ac1ce8b8d0382026410c824898271a9c5b14c1187860f4c1c64c0f87ae2fc61e1839097df16942b38a8912f229e45f6c51d16ed2f362d2856717991a96352840897d30d0423785a50ace1a6c34b839697cb073c47b4bd188de1a6a530ca610b692ee6235887294c3162c259c5f3056a171a053c4b3014e11d43e4494784c615f42a447c98b92170c2aa854b1e4e116a119c5190a3a251a053c0a704661f2445f88411176147428388bd06f615cc2cb86f30da22f2428088b88f9308cc053837b10b21f2445f8841117622dc28e81d3097a141426a8be911711f2611988bb014e08cc42c88410a3a22fc45b88bd09b3074c3e4444f92be113c4b0435f8ad2168c26c423389660f4c05384b306be11d42b68fcb0ace0dec11988851116223c41d846b0b4a147434d86d517920906280888884670d7c2838241014e12cc1af837b14c208cc2d5846b11a62344304c5730b2e1bcc3688bc90a02233a119c4750466168c2b3837b11ca213428e869b0daa2f2428088e0846715cc2cb86fd0cee1bcc32c85a3177e182428e8bb910f20b545e98233060118262b985970dfa19dc37886631b1a1bcc32c884b0e8221145dc883904c60b5430487ac94c3213c46a88e911ce11ac2d2851d0a022982120c4b306be1d0c43383d3014e20dc431851d0ace0dec42e846b04821a6c36a8bc90a062182120c0a710ca159c2b988370482218a1afc4b307a60d7a4aace6110651dfe5e4850510c11cbe2b38f8086bf0d7c053872f11b2218c46888e71096239423585a303a614843bf833f11391cbe1af80a706f625541bd8bd10e5e074c5f2846b11a623545f5c4bd0a32141426a88cf17d31afc3678bc897cb074c2b38bb48e5f14642d28567108a11ac34d86c50e5e20f25e8c5190b4a159c42e846b0d361b14397885492ab16942b388cd11b62374423846b0a3a1a6c36a89548c131bdc1428275060206141ffc5270c110d7e0538bd117ca239c42588d90b4615cc0e985211352165c37986c10cb209dc13983ff06bd2eb65d6859a97cf074c5da4be597a212cc05383d317c92f8e37986c117c52f965f285190b4a26a423588d5108a15cc0e985970de61b0432c872507fe09da5f2c5a50ace233446e884708d613625e8cbd110c52f8e0d684d497a3029c42f883717c62f4435b4be38d8a1be45eece5110cd2f6e235885c97a3072c40e4bcf86321b825e6c51916f52d762b58fca9387157416549499292253a26cc573048112ce05384b31f923a445aa84d91146210445d88b910de22dc42c851b03a612fc7ce8bd292a715f42b2859889b3029c2598e911f92270c4a988ad1096237c43c875911b20d040e984bb04c6402c26c49539d223f244a983fd179a2f0c5ae88ae979b2d7446d4bc388de2f324a9c3fd17862f3c23789530aea22aa5e7c3fd0b4a159c2ea8bcd1bbe2f6c41f4bc38b4a22a446b887508de15f45df49c38ace215c431885f08de146c5e144b3814e2d5405384b31386210442c88b703a6228c23688b5117e22ec2d587c9085222f23e4c4bd0f91270e237885713862d561eb8a589387270c23788b1115a2d5421488ae96ab11bc454857312a711bc41f81d3097a16ac6cc44b3814e12cc45f85a310b215a445d88410a3a0dec34d86d5179222e44a98501116d254e45d851d0b4615a42ea86bd097a074c26a44b3814e159c5e884b3115a239c42585230b46254c46c85070eca23924a9c52312a51dfe2b385d50d7a136425d850511bd12ce0538bd10ace0dec2d284b30a02141c3bf88af11d2238428d8bce8eff16943bf851d14ce29862b388e3139315d42cc477f8b4a20fc5aa884e8967029c4e484b30b4a159c3bd869b0daa0dec530877f11ba236c4aacbc912a929862d2877b0d361b541bd88af11622f2428288aa89671dec2b3883f108e12cc5304bdb915221b45eac1d317a7098c13949c98b4a27225e8c56706f61d0c42b8867106e218c28d8bd10a022f3c4304bd190c61d0c1bd885710be1dfe1a0851b0ace1ba42ea877f0d321af41ce822f0a552f3e34d86d517912f362b38bc287fb14641fe43d7805e00741eb4bc9897e14942874bc78a3a146c4a24bc38682298625e85a50baa1af406549779eae16b24aac50511ad254e2d181d3068236f23c5c2cd04d20b7c16247598eb2148428f89548eb325dc2918a3887fb147428d895287af0cbc19083fc86b30d6427240a7814e118c1eb8f2b0a96170a1ebc3d7070e029c231898f059e2d442d580970f162f0c45f88bd11761d642b980a514c222da5e1c4630b5611ac1678b51012e0f4c3b088d111a623540528573119a298612184bd038236623c5c3d7070a029c231809707aa29843ac878a94c3029c23583d7012e118c1ea838507a61d843c5c78b1e590f5e05382cf07ae29845e0c9c3114611b445a49c388de11ac45343d7814e270c5e082cf114611b41eb88b497830b3c237846b114e0f5e121824707ae2d9e02980a89387029c1bd8219059e118c5a88bc1117622f445188bf08da15cc45a89c30ada2d9c45b4bc1859e118c5a8846f08d6229c45688b1115e270c2b9856d11522d9e78d8b8c96b7) (ReplayFast.packedGroup 6 0x257e23983e912bd267e1f484730046177425e85ab134611b442281d3133e017a4d1c83f03a6268a4afc6c10cb21c96392895f04ed268e6cc899f8a762e024b0c0a70ade11cc530886710be12f42d58be31ca110be40a842f12ee158c2d285d51bbe1bd44b0895292ef146428e884692c337b45698d8b03a638dc7e4884e92a72b4c5df8d8b11ba15d47e48e36885f158c40a85a506f608cc42f85d50dea10bc4308fc917b910be2d285630cd21b3c5e4895310ce3a44428402387860e2c0178023003a10bc389495f8666042c209495d84d20bb4161495b975a21d240ac0a70eff11cc5ce4765915e11b4469470d884e205235fca9117922a322eec8cd08da22a22e4c88508da2202298ce8b10550c8e2c88322889f235423688b087532174236885682af11cc1f4805b00ae104a0aac4830d561c5c3958deb02aa3cf2053c157014e22ea197c56912ed08f616a8d88814f0cbc2838a45047a0ea41978157014e1414227448184aa3622227c3c30b9215a42d2837b117e0f4c221844f0a3a19a43678bc9117108f611e83a9814e1afc197435f8a361464510432f814e0d7c197861f07520f5c5c443a38efe089a197c35f02ae029c38687650ad20ea41e9832f149a29744b28a5508ca2f9a197c0a707520f4c4b882cd0b4a055c0678dcb012e0dec1e183d507460e447e5802f065e15442a5895b05c20b0c16282190632055427f85dd09021474298846514ae294451b8a5292b70b3406b822705c60b0a1d4cb5307511d96386835f12e2055c05389a315ca26b44d789a707a626942328baa8e1b029c30f46df8ad21aea2eec95f12ce28dc4b0448194be29221afceaf06bd110e24088b2871f17742cb435f814e30440538157148a110c1c7837b0a020d7c5268a6b14aa298c241823d142a14744b2435f8ad21b7c0ab80a706f60d7c2d5870d08ca1d94529470d8b5615cc3038a4a86bf055c053823d06be15cc4ae896112b6120c6f886148dbf16940ab80a7149e295c232823d12ce147428089c914c90e3e1bd838f065e0c8428084e51822070436f8a4d14d629545138a630906146c50a46df8ad2169436f8e510de6196435482730a8e267c28d870d148d267e50e8fb1143d1b7e2d28a4f14ae28a4532846516b5110e0538c110885181e78d8bc88887055c52280a7133e110c4fc89f713e615cc30346af9bb23942303c157014e27c423285190ad21cea221c5190ad216946e5837b088629345358a550906119450a86e90cd2298c3578d8d1f621c8c1ed860713ad1b7613482ca888722cc1bd8a670886120623288b4888714642b485a51752175437a84431ca2295a221c5690baa1bd472885690dd21abc35d86730baa377c27385990a721b7422184810a5d1b7636f866d0dba186c29c853b0aee110c22482751cfa3a6c18147b58a321ed47df4a678a3215a42d28a5f14e22994529857308ca2efa52fca4f146e292a4cfc0a702ae29144cf85a51492297c52e8a5108ca299c28e823d12bd267e4cf8a79149a29542328a8494f314645238a79150b15a428c85a50d361b145da8fbf039e243a53cc46908ca287a523ca1d148e293c2368ad294e314642d285750b2e1bcc36886bb1792119452b499f9492297c52e8a51144211944cf4a4582ae216251bc5190ec928565e48e030c291b1e7cf86c693730f0c2e4c0cf012e172417982f507aa035a4b8c2e50b91055e75781568f2336ec7df478986761cba35fc38f1b962da20abc0a718221afc28380a702ae0dec3c888e70b461e242b388d1118e212c46c8b630a4236723c8c0a70d7e372c11e8b69071d1afe35f80a71821100e08784028eff131c59f46bf814e055c1bd86bf0efd1e26233846b14e11dfe0ab88e68d7f1e2446846a78a3e0d04397415782ae029c353850718220dec4dc85190efe1e4425e85190ace06b45f584d508d61afc60989708f23159c3c8896e8eff2174433885b16e61dfa4dcc5a50ace233446e88c3108e11ac5f64157814e30440ab49ab909a2f9c46d497190862f9c461496f91ba2f9c42749698d7a19d249fc05b06b9055e05381570d4e303a3b2cb7f17911a9e053823d0c3f0f0c1c646158a4a15e42dd44d984c618521cec3411e9d055e1ce80a706f6055c30f84d908ce16942b3876517de146433486a716c6234a3b2c46716c228541af897089b31d942d5846b14e625a426c8a6c8ecb232450a835f12d5187e49f861f046616942b3876516ee26f23b2cb6110b9187e49f82330b4a159c3b289b482af0dec433896f11d20f743c885a50ace237428c8ba9179a1754334810d0dea1a9c2218f13078205bc0ab861f0d6237b4297496f8f2216942b38a8514f625bc28c85db83a6176a295c46708d623021cec0a70a560e7411e837b135626e45048a3715122fa451a4a37941216942b38a3716ee2fa45184a378ace29e46cf8a3a937326ac4dc8a2315a526e62b98b871372285628c8ad2937328b44cfc51b15a50e7629580a7047a0e7249fc46708d626c21cec2cf06f626ac49f89c5133e0e744da49ab88ce11bc2358a2a927f0b3c49f89b9132e26c41cec3dd073924fe2b9893f097a2e1c4d58994927f15cc5c389b28a57029c433823d0a551e46233846b14e914ae2d2856706f60e341da8791152e2a145228a0908ce175435e893f0a551e463c88a2315162f0c51b47918f22))) (q (q (ReplayFast.packedGroup 6 0x1442518c1cf14611e462d287908c9b19343644a35867e07c2518cbd31f363e4a517c5a70b4a25b2514c69b097a3e1a50ec1ef09d91d667a4839687fb0ff43ac4a158aca2ed2352c10f0d4927fe06983d88ed3158c3b449f987960e321f7c3ef0abd27de34f81f093e7169c2d28a2e93e3151c4aa49e386320a3c16149d788da11ac4c949d38d761c542dd49cd8b46169454c49c9821e0dd24dcc2630cb526b623f85c693570cec20083970d431a5c350497f8b4a1afa4b1cdd90b2d25464a885230a36258a4a8ca250a3a25424a5cbc712fe252a4b7c5390e5d1cfe2d2873e8b3325bc33082730a8214ec2cc444587ba11124d1c5770aea274a4cfc2630aee0a0a4cec255060109be13782c2931f15cc2bb857513c525fe291899c92c30b14163809504df09bc1388030837f131c0df465b8ad2196a38ec71d12c125ce2d385a5150125be37e8f2292d72e241d9496185ca171a4afc321071524f649e851b0a3a255a49ec97d0a4629021edc3db0a8e24f24aac1c904e524f65c88412903307047144777836a077a39fc5a30b4e2a0a389c1c917a51afe2bb8bbe8d7b3d7416f8bce8c131cfc29a85411ef5176e72885319b321bcc2a29014814f14ec8054015802a3044053442f8b4615cc28f8724819f1ddc2ce40a7802a187c01188631d5e029c5cf80ce8467073c41840cf8ad208cc01180a7002a033c2988a9915062a3c54a842f12fe169c23285da8a632394468853108ca231a119c0a7002a11ec2b78608802b029c2118233002910be4bf852115290cde23986be802b008c43180a700460054239856f066e10bc79588e51f92236442588ad11be074c25d857500bd0cde01180a7002a0cdc47288d111ce236445685a30ae6147c2368bbe8c6f148435e453195a6029646c85211095005605384730f92029c23983e908b6008c00a86370742104c08580a50a02239c43188d9109614c44724637870a0e1c04b8b4f176d029605383a10046025c1c283870a120fa4239841308b600540ad83d501ae263c05284270c0e11cc1f4845b07aa066c4c7856f023a055c2da82b50576094c0f5871310c6212c472888b1062072412a86368e270abc4ff897f139a2a3c40c893d030a3df2119c425014d033e067847b07860e44017802d003a0cb421887128047029c2128023182208ca417c82f08d2119451a482f94e611b45184233804608cc30f423989061852119c2330472219235ec1d3065d08e60538233004620bc11c83eb171108e646285690b4a14642ea86bd097a3cd423d8413078608e41c8495383a6073c47a482f814e2e7c41748c591a61194464482f8466008c60788da8467008c30f80a7173e08ca40ac2c9058a1e561278226847300b400e8b9a846708e40118c110b4a303c119877f0eab158c3aa477f90ba119442d473f8ac62dea303c56f08f63f2a298c57303a62e9211cc0230c3e008c4dc86070046029c5cf8c110a62169428c85630baa1bd42678e51047114c625e85190e7e15cc74585310ee31194414473f91aa11944654607814e008c608847b0ac616942b786071f923cac60789771186233446b84651391181e01186068e7714744b54607814e11ec2b78f2b0c0e158c2d28c0f12ee17546ef86f512a518267958c0e8c0f16ac1bd860908ca230c46585010ae6181c462460986f6233430488d48e4b158c2cc46cf84d21cb2011c0a708e6008c35fc56f1f9512862b1873a8473158c4b74023814e11cc01182390ade10be7958b54847308e443280a707d211cc22d8385070e08e4011898f012e128421785690a0211cc2d2837b109a238428e86690d9e2f243e488e8885f0fa4239845b070a0e1c4c78097085e12863b880a4885f22341f48473069e104c085837b085e1f2428088e1109a16ac4748815142a19cc2508954885f11cc1a783e908260f4c2d5810b0a020dec4b9842f16da1f2435f442f839224ca11cc023014e0fa4239845b131e025c1bd842f04720e1c1c287250f2a11cc1a783e90826042c28085ab08b615bc39f877f102a1bcc191c5970ae60c8a40ac5010cb21b4413b8815179221240e4882e902b213c0e488348f2b1d44052472588e614042d5856f06f621846f686f30da22f245308866885f008c2d2842f0e4a1e52052c2cf169e02923cac0a707d211cc1a784130216158c5bd85010ac6175437a8ded10c11c9605383e908e610bc011834f0a023d6c209810b0e4a1cfc210477f9e4e171a39fc5530ae23d042cb81c10eed1c9628e8837014e11cc1c3898f012e0b3c5ca8795014910be11c8022866f1dfc5aa43238aea238a11cc81516a907562b98575147d008e05383e908e6263c40a81d510ca08e42d588db00460dec23983e907a621340e984bd066e143c19186d2866f11cc04b87c911d2149447088d3109a074c3b8888d08e6263c1f4856f12be19cc21381990fda163c0c283031f5e16e443d8d1304d2055c77a402380461d92191cddf0d7a1c9211cc81503aa21942b489aa83ab205421789610b56029c11c8473131e267c1bd832316fa11cc1f486c10cb21b444af8b8d038e074c0ea873f107a086c31f8fbf06660cdc20985cf0216099c13a43238646165c6f6857311ae3f2446e43238ea216ac37981ad0da21964239898f07d215bc04b837b04ee2f4c139810b10ea098420983510f9223745e4832311ad) (ReplayFast.packedGroup 6 0x14be0718bfe82db05e4601817b181616e41e0817717ea022c0b080d10bfa180433686710a5e139c103827902d91bb613c8bcf17fa0234068820103622fe400d8207017e36c45a586ed077e1c1a317c161077e18bc551808d194f002c5fe836d09ce248a652cb4b01c203440d88fe11d02301c2738c0d077e3c0c7b18c0499472f3c0468bfc8e0f13e460341f783ee04ca0fcc17100c609fc3838e350ba218b400681f88e0f001c0048706835302340d4836303d22fe41078e2b169532866068c9f877e0f0464ecc070832302a10ec3bb043923b6122822b042223b264dce4f0cde09e416c4c99827a2fca64bc22b0435325600681f492bf082c5ff4651811a38d2322c95f1b4518f60b98bf28a5b0204061802f09f20dc203fc01900fd0976286808d1ec208ac322863d0ce219442fc852d05ae09721e5c6d917f10cb61e5832c99230a3c6004c81811a3202647c2bf17e9322e105820f17f23a845a5495f82a230023cac3a112bd068603281e91bfe06840d482290f2a2ff2644cc03190f05c45f94c8584222fe263fc4eb062e0efc1b64c7d933a3d7c4aa45c1985e035a2dec5bd0ae617024acc5210a3e25624efc59b13bd20365b5880c98f709ac79f4c778fae2104087883698eb15b47444c7389fe1422638c08d0ca9049602c812498df01440924c6b9f9e1f640e787d498d30abc79f4c67896e10d23f4c7e91172043c4304b6b96d6219a632c0eb075e2a0a62fcc5f0fa9318e235882698bf20ac0c28820812f127404b80d6967f054472447b3803600bc1ae47b188f60d3c5b640c5818a1ecc23287b0818b11a423687c0812f0324062809701262cfa5d4c5651751316e04a809304d2372262cc65917a5315e167824698a702540498c50858f025404982cf058d314616682c688c30fb423043a788f60d3c1d38f40946314645184c4f917a11ac4694c498b56307a4b0c46b116d09be1678961044609ba4b0c03102ba2582623c4931d5d310627c8508814f147c0534c3d80b63b241ae4aed841e2bb261dc1cf106515162a28272984f14846134c378146092a619c3ad1c4530c60b887308f2314643c84c2f8932170a616c8bd021e219250ec591053d114e2be8a1c865b0cb4229839098530b941874c2783a6029a612cf4f1e6d0a462af84ff037a0a42610c01b1d6d0a461288291040102be02880ae983f073c0534a7394e600c22e3c58b0936171a162c17f0589307623a84588bb715cc29085da983715bc23985b48e6b120c39a4c19807a037404d85230f71305e2b48864982716cc12348f5926e240c0e988f4938b07240e589c4982301343bb47cf8f9e1e4c0e9879e97d700e45f54c0f952a0472002c20f00092fbe015811c97db13d42af4beb842201da5f4c03500f1257e1e1895e97cf0dec22c4be580322f920f3c05b00620d340f34be5805a0d6a5f1c8cf0fd206144444bdd90e620ac0f788ce979f06e412682008023002c00881e8979b223c46a81850fdd2f1e1e084a28e33018c03282868be70a1c38c80631d8914c623985f2814f14c429b80a68a6314c42cb44d98ad213620f3c05b03cd2f0e2ba85250b751c66141828702e2390a320c6cd0e3106be0d7864104352ede1688310976b016c5484a298aca28a2520ca930a3e29025d5c1bd04092e9627c8da8973b05cc398406981de01a40c08e86972f025412680d686cf0edc18e836681ef03dc0b1815886170c2c2da4b9582e604d25c8c0ef095a2a0a253c473094d26b616989ac8e37156c2a9829a8a57146436086d10e3614ac0e08e5e96cb0e9c272416d82da0b7251bc13916c914ae28c8a36888714ac2214b8f8a323efa5c4c0dd1d552e1e2b48b96813f15a404f4b838b4a3e925c0c06520451956031865496fb059c782462f80c631da002c62f0bd601dc00281f488ef128c23b8de296f711a42ea411f80b2374c08f42eb85d60ba406b4b77890616fa5b9c2df06212db6048809707652da6049809708bd29ce1358a7293db157479f49eb93d614944f64b638c36179a5b0c3c307b10d66263835894e309a453843ef8b260fba5afd005174240245b749ab88560aba384c46b13560e5c29f870896b735b46208d3c96ab148c236827c9523025c54842c583020b125a9c46b09512d3e1f68fc2967f3a5c22e438b87ae0e2a4ffc0bf13fd2b961eb839095a7030476d4a9580563c32548c32100610d6600d802f06b127866f185bf13c12a3e1288202951b15ec7a24a8b8b2209ac2af4a6994d22ec47f68d36951307241094a85924e07c44974a738b262d7a135c26b150902ae02a80aa8a67158c2994a6994e629a2542c26d00612a0e1e383d8950301946454a7d830a29e623684a894e708441058bba8b8317047b78a7d09062a32538c593053527862bc89e094d3354c7f68bca8e2f199c38b41038202040c2af419d8186034c0ce4297854a0a5a533c1ef1ba9298e1708ed694c30cfc3c845db83a6176a52fcd3d1a9e14346a64a5785e23e8a247c2f1091d29562d185a514d1294e16a8300949b0d04526464d8c9a08ea526c33f1409292e19e8fa093f30bcc2e244c993f23812053c0a709a9121e264848686930d242094a4980b63ae2349c69309a925f6290851912f91a4e3628692948f169c35f44d98aee1362522c263171d28fe0e98be5129d196e08785d50cb61a7c5c14a37897a)) (q (ReplayFast.packedGroup 6 0x2c2738dab180a00ec09a8e1c817332845ff802117f614b45a5820f0102041c05c410580f6301c7ad84e700422ffc0828c0319422fec04081f917e5041603d8c07078a32840368bff00422fec040800b1ed22ff47ad84e7035210645f98173181501ee5f9807b190e300c005817302ca302c5fb8c01095a053c18640df82562fca03dcbff00422fec0408c0d077e0562010c105049a2ff46068bff156e008460384f91dce3d6c1958c090a1a01ec31183ef0c4a300203dcbfd0a5a2d2c5fc8245042205aa010c02100f61e54604407b820a09345fe8c0d00420efc1288c0317fe02042968b4b00c201ec12e8bf880f706c47b140218a5a2d2c602837300f604141268bfd17fe008431188ed17f100862968b4b020a09345fe8251180603540108bf71802168425b814f01bd01ee0828c0d077e09345fe808d04a2300c5ff80810a5a2d2c27381fd034230243ca8c0500760c5c1b9816100f506866068bfd011a14b45a5850d063a05844898373180a3d8c5fc824502d708ac479416189ce0efc040852d169601841088bf91ec630141b983691c66321c71a410580d62ffc040852d169601840058e271812023c0b08c07020a0edc18e821117f230047408e0909ce300c5f981710bb10586035800b078a035c01484f91dcd0416035800b02c2302c1e38b9701ae04145fe416197fe303431e831d076e023c040852d1696018471a8e3306da02042968b4b00c23c4432785e50016139c7408bf917d604d609b816d1c8e3902083c27f17e50416606850d0f0100ce0de820280432ffc0468c9918aa038413c806b00c20044010821117f2326c0d883b5020e00cc03c8105180a016c09a4033876a01ac00880330076301409aca91174a30241db8c06820f179433582d8820b0dcc0dd8c9c80432ffc6488c031932315413c808105b219bc7168bf2803f05a47b94011805a04d4603802117ea00441da83bd076e302c6048455072100466068bff026a301c0828bfb09d605ac605810703422fcc00f8025191600440b28f0917ed041e0828bfb026a301c5f9810709f6303427581f91806093c5ff8bfd191638c431986871eee31fc6048da11809041e60684fb00422fd40b58c0b08aa302421b810517f604d46038bf309d607e41c18c030a1a093c5fe4105879a00845fa8107020a05821e6c3cd17fe02045f98251180605c41268bfd011a14ba1e6c02117ea041c0168019003e00940158ab70402080c27a8a8a8343007c012800b01b23a1a0b5c135180e03cc5f981a1172a184c343860d02d62fec0b9806309f617443288ca6834305ac5fd8279026a11fc0108bf5020e00ac3cd820482d72ffc606808117e605cc09a8c0702b313ac64580118d0a00441b64021981a13ec09a8c07077e05645fd84eb17e605ac04580631c9e1804703868717fe322c010415989f605641e6802b09fa06821e6c13503730dac603415989f6139c0ac8135180e30341df81a197e6022c0b580f30ba1056609a8c07181a0efc5f9816b0116018c079802d005609e45ff8081040217e430080d50c361a1c0ac84370722302418e836c826b2fcc0168ab7026a05cc0b58c0b17ea0f34082810709ed04d63368bfb17fe020465081b909ce19145a5820f19022ff45f9813504fe300c0d0808b191d19b627c81b88c8b0064322463198063da45fe41b9805a3b9a09ac3c5003204d46d38b4a826b2ffc01683f106e22fcc079800b0832302c0b981351b7e06e409b813d17ee183e078877c837302042738bf3156e00145fd81b9020a30345fa83c1203114be079802b0ba213f613c820480433fac01044fb89f614bc5a544fb81da19c45fb41b989f613f42af4161956e163c5f6400b83722d2c0768bf717fe03940dc8b4b017e1a040058bfb0cda302c0dd81610116001c5fa817d17e6300c318827f0c1d19b65f9817f17ea0604601800b17f609fc731860f8c1e002c5fd81b916963a845fc895f0e7105860058bfb00ca05842fe8dbf17e606e45a580ed17ee002c5fd86311ece05f45c08c028c630584721452d967e30020dcc1b9180605e40be8bf717e63d9c296862f9b7e04ba296c1b918060604605817d02f22fdc07081bb17ea022c0058bfb00ca05842fe41bb878230320dccbf31952002c5fd81b9041e2ffa0dcc00b17f60584297863082db32645fb408181ca038c5fb80ed169501f60718bea8017002c05f868100fa30345f980810c5e301a040c0d10a5a13e4101400b981a2fcc5a5816d00162fdc0bc8c0302f6302c0bb8bf501a20204101820109ce09e46068e1b0c221ac437f408197ee05e40bb81bb03720b2a005cc0d169604f464f800b007232945fc400b827a002c37680e102c2020403b8007122d02060b68061001605840708e1c80fb034410080bf0101002e5f9807d0cda2d2c654800a80fb02fc068820100361c1c09b807d169632a60b68c0c8e0f0344100801b017e36c4005466d8cda02fc27c8c0d180e18bc340c137010918be13c80ed17ee18bc338c0e517fd19b605f80d10102080a1b5c3bf1819002e0688b4b00163a04099c13317f1002e5f98c0d09f2301c1df8b4b0016034410081b117f22d2c099c21117fd002e60384e702c209e409986130d0e0dac1b680730016003c32a416d99322fdc64f817702f22fcc5fa8c0302da2fec297868082db04f45fb806302da) (ReplayFast.packedGroup 6 0x1de62db812509c90ec61d88e2283cb014c0f2476188da20aa12ec14b04b903de07b8b630dcd04260ae83f502111d662b78eb28e730b9416682c28e13166c6c786f68e0f00542e046ff947e24140e581cf129d1bb645e846f115d1b9e01b80e1027e01da36cc6d91476148c4bc46d98a42147c4ab46b592fa25e428e8a928d631a8c1ba46858af2120c6f146818a0e230a338c5650f21129635a8673030a37944d684a48cdb12fc229465b9c4228da32ac20f02c1193e0488244895312a4181464d96d622fa325c423024119164f6825109f5031e063826b0b26386463d463d9be6219a319cdf3117d18c661687ec8c5f156c126462d910611ac4424329865213da312cdd90b39186e5f284128c33368c5af461397ae351c1088d708c03146c43145ff8a3623622f6c58f0b0a14221b5c51f06d50c262bc830881bf09b406f45d982ca39ba2ebc3b7203912ae2558c64869311ec1a445d181b62fa2035c06b172d17062398f2e8b73162c617459981d630ca2b8c5670e1115166f589e08a7b15a42cc42e985a22dca10ec2e91df10196032821c8a770b44125444588ce1112297c3c5054d14b62b18569136902a607480a88a1b015c6f344fd88aa36e227dc5550c3113b60ba85b90bfd135e128820689ab11b41a08c248953396c728449792de1c921e6c4970b8508560f7821487971c942cb853d1f990ed634689691cc10e7616189230e010e4636084b909a50e0e2618f4086d711bc1ce436988de1e221a8c4bb08a5049e2b78126862f055c758431585a20c3a186c08900c2036c62e4309897e149427642f982d20c2216cc5650ace281a091c41102450a9e25b870a80b30164771425d8822048212dc40f0241093614c829b04a200ca100cd1703fb336409e8bba83f30b7c1348f3e83db15dc39241bd859a30a20dcc5690d3616b43628661037106ee29081d30d8219640dcc54509a9050e0318061028506de23585690cb506ae23684a28353043c44141a180da13346ee8fdc82df1464530416b890a1aba0b0c16102d6246a091c05902460d720b6c099045a2d6a0b5c90f02c20cec488416183da243a0acc2d1183504d62368759095102e60e780b904ed04ce0a48082825b193426a412b83023e8a083c519145104162b48d8881bf3d7416f8923053d02ce1a880b2816f14f46cc4081816e02042ba8a6f1f4602dc49480b70aea29bc08280df0aee02dc4ec808105f20bdc3e087610ae2147c51583d50b81041605b89b1016e15d45378c1f01bf140453640b79be602062b9853b0a6e29d405b8a7b136e24bc0e782730cba1b1426b8081141d02e67cd84d6816f15cc2ba850114fd020619f8423149d01ee29a875480db00b40d5402189f23d6a008c5870531002e11a864b04e500260db8712800f03946ff4005826e04845af400381ca38d2000c00b000603c4000400397fe14b45a5820f000e2fea000c0010a5a00146048bf706d6301c5f98b4b00222fec00185e51c42385c7ad84e7192a04ba002c3bb1819000e5fb801117f62fcc2968b4b027a002c5ff800106d6301c06c80770012000c6028dab09ce18bc00240118022002c06083cb17e614b45a5813d17fe002c06c8beb0bca18ec036802117f901b62f685d717fe002c06c825b04520c62003cbff000214b45a5800719090046000827900222fec5f9800b0a5a2d2c0788bf70dc62ffa008c279016e2fcc00580d90a5a2d2c0038bf901e22fdc5ff813d1c162faa003c00b01823f840dc4001800200445fd8007192214b45a58df90265001e0088bfb00022fcc2968b4b000e04dc09e8c0117ee0a3c15340078102001a010c1a5192d001e000801117f6001c5f9800b01b214b45a580611c3a000c01c865517f209e4010401197e6002c2968b4b002204f4036401180022fcc005800700f60042040c00b17e601ee0b2806d81e22fda008cbff17e614b45408b4a800f02340458c8f17f900065ff80070a5a2d2c0008211041e01ec5fc81b117f5000600580d90a5a2d2c0308bf3180605c40008e350c5a18340088bfb04fe02040068fd88023001c2968b4b002200e45fc80218362002c060820080232fcc60181710a5a2d2c030800b01b2000470e8c9900222fda004c52d169600ec0364001800e300c5f9800b01820234000800917fa00845fc81b300f601b42f28e1701021b645fd408184fe07ca03dc00b018214b45a5820f04022fea036c00b01b214b45a5807701e205b2010c00717e6300c2968b4b042200845fd827f0ef100866518007800e300a008c0f10015001e5ff8011000e09e45f98171001614b45a580f117ee04f409686110cde0b62008c279001603642968b4b00c203c45fb8b7d17fd002e03d8c07078a01b42968b4b17fe00845fd820f0102002c05c8c891ed22ff408384e71b56301401d80110d2217a4316807701be3802008c07b180e0f1408384e706e20c540828c09181a002c03680b919123da45fe850d194200443738381086e0e4c761812b181605bc0af8bf4825712c46304107820a3024606807b180e0f14005806d017232247b48bfd0a1a00845fd8ca117fe14b45a5820f1f2a38c205cc1051812023c03d8c07078a32840368bff00422fec2968b4b041e02040058107190202e4318410797fe00845fd8081020a3024047852d169601846508c0d1e22193c03d8c07041e))))) (q (q (q (ReplayFast.packedGroup 6 0xb3c1fc44398aee2f8c38481ef179a258453f43f9860e0f961058243179e345a0ebc1990aee165c37e86770de619642ca82ad18be0b3c40e8d0d045215dc7cb83070086090c1258bcf1d46345c5d081a308ae075a1b5c8530aee165c37986591f2e042c1d385c90b4a23b4440431b95a6081a13dc40f0b69011e2bb8595055a165c379865904f6011c18d8fcf1f2e217a18dc85f0aee165c37986591f2e042c5e986fd0cee16541f38423114e02cc0cc87e71b460c1c3d68b151742142416982111f4624e213fc78914a1011e13d8595055a011c2ca85770b2e1bcc36086b704fe10d428c85a5063607b2023c5770b2e1bcc3608b8f0a3219642d283f708460f6c02382cf0eb2126a18dc3d3169509fe0e781298252209a009c5770b2e1bcc36086b7171e1b4428c86f10cc619642d28bbf17aa04a4009427b8aee165c37986c1110e1adc42981cf1041071e2d28754828b0dac46c41438fd6234453e88ac82830ea40f641298a32166c37885a50aee098c1fc8bbe808f0f9c2bb85970df6177c37986d10cb21b042d285630a3212f47a88b8f0d6e07b419983db08c6108c209875d03321dfc0858fd3086e1f640238141028a050c094827f04f601bc10086eb06320c6c1f28d1d034a174a009c0471ea212f42d2857704c63e5c0e384d90e320c6c07d80130ba6190c1f2843904362e32453c5a50aee1dec2118a6e893714642d2856307521aea24cc49b09311446291846f0676125a1fdc3fb0a650f6e0f6846307b5134645388a487eb2df443443eb8a4a14421edcbad066613441ed40b78a6a02da1a4c08b07e9096e1f58348828f051c12d4b958b4a3c92008c2a300212e160308e1c928f158c60b412d8a4204b22b8c33b0ae1041e2d28106816f16a405b42c78ad2251a137c2c704dd2e060bb84d48fcf221c3f3818511992df643981850fb51d763ae885c93b3167437986590d82169425e89d9171d0dae456836b1175201e19f833d100d0fe62b184bd0f6a0fe42a44b7b88ca230a3d4c2f505e61ea25b9c8c708d222b2222c3751ea63a6c2224b6b85e63e8a384c5250e112d9e085890696c722e423588ce914f11944534a29945222e25a5c85908de215a543c8bb08de22b2511ca23150d15760ad845f08ba1574162445f82b6117a59fc15f0b8f0bd42e349d7904a146c41849a590da146c43c499793ae26942378996957f2ee443747618ec2209255bc8b708de22a2276c3c109d902964bb80a4955321b423688729527168c54849e78b4616944f34a918b4a239a539c86f08de21b2527ca4f104d24865398c6312412a2e25f83dd09b11c460748246800f0b54003871094ff3e0c4cf4a75884e0aaa24bc4970a7f14fc2004a7388d620aa526ca4d048529be2ee8724800f166c37e86770e120f043d68a5302d2001a536c9230485298e5ed885885ef0bdc2c64a6189263bea52bcbc908fe2f9a527c46f1049224641e8523112129365b38246947f09ac3964a2b87aa0f3c06b4a2988de22aa1cec2690739078e23885b4803b00bc00e81e2944306b463c4a138ade0fa42af4a1185da0bbc06b4a0f91e622ca500c57308ca120c4b1431787d20c5a4afc18101ad224e23388c2903309b414d43178ade0c5a3c4c46d08d628822f1c5a30bc51ce6135855e8c6f098c40c45398cc6267a173cb771ea60b4c0c18bb6836f06dc212889f1132255c29c82e7113206dc31b8855184e20f231bc15911290b9e31b853905ce1ce231bc8930f12226448b886b107a225c42a84650c6d224e29c81b70ade371c231891703da21aa29cc89f141e14e4167895f036e224c21388028a7306dc3ac8539036e1d64500851b1421283e44c8855183e208a449c8930f12227c43f889708ca22547ea82d31417162c79048938f122e1c44c887f112e162c48b89571125281e44b846d1121244e2498912940703046d744998932035a4f0cce319a608445c249d986660f6e1ed84d891271aec2524789884606da39ccfa30a110bae2dc82ea85b317142ab8738836f06dc449427183961a3412a86c90c72361a0dbc2d904e222644ab842d036d1d463a887888f831d443e040318ea200c21f7c75107dd14363a8850c818f1d4406344878ea2121a175c75105d526de3a88bb484df1d4413749b58ea23cca04bc751012d079e3a881e693631d4454849ad8ea2298a135c75104d525f63a88fb68f931d447b447a98ea21ea226ac7511e1d035e3a880d685b3227c13882d9113213544ab87c892c30b4c77c47c9922e175437a859b1bda21ac52b889a891b1b2c2294271885210ac3ef8271113e305442a427188c609c424687c8836f245c42a8897036e1f7a3fdc3410ff51b1e24684710f9114e628f8519140513562358896819711bc1a084d50a6e14e436380ca86d70dac79b495f8a4220f24abc519113909c62338894821309c4084492f9416293450949178b4a2272489c58b1f7124461728bb6921f082c554490788e63d32479c5a716f502c6058807889ab147c26a445781c2038c22b44eb9a9634dc2758d4e91db146c3aa48858aea15dc48347c1879e0f5404b470f8e1e0a1a175c2eb1df11e6e4b088cc8f230b3c121478981262afa115c22b18691e06167824a809b01346d880c11d0206c473d43f58112023c61143f3859e0b0a1f7c3ef14e500c62af83f507e600c23bec17118e1) (q (ReplayFast.packedGroup 6 0x444086886b042a100419a850110ee14cc13285cf0c3a18fc348874d0b3a1bec35c86f30da21aa434e8229004621c4222887d0b16171c10dc9f91455008e1c98437004621f40b5837f0436145a10ac3dd08a621c20f4c0070b4a0fe43aa4141800e2aa400385a5134a1d52003c0070282218c2bb85970de619640d1c84b0e2620c20a2cc27109505060a281a30ada05040ebc4791e5505060038047028a218c0d181d71176234423582630aee05047bd810d0ede165c37e86770df61ae437886631b1a2eb40e08137058e239c37b8a53151a1eb45e380cc83af098c2bb8f7b042a2eb20d1c00711b215dc2cb86f30cb2218c0418830828b001c0a085770b2e1bcc32c8863028a098c37886630a0220c446f81d714ce0b4c77c88e6828b001c0238577084e05120a1c543080d0506003888a80270cec48b4007800e050412080470026050c21581e905f214740d1883685f3109c2d281ed0346298a0f4c4270aee169428081e90e4a147401185a5109220dc5458842804711d40114143884e10ac2bb8137028616940f487250a3a21020f4c4630886008e53084930045004e0238141000e15b42bb82410b2e1bc46c682cf1b26004c0f482f9034626fc4dd86f685f315b41678d930b16171c16389f903822eb43ce8a2a83d3011c0a08241000e004c2bb85970de236341f181a310ce0b543918b7708fe216c0e1c01507da30720d1c5770b2e1bcc32c8bad1f2e0434088850103862eb413185770b2e1bf433b86f10cc63634379865905aa294c25486f71baa1c2417c81d701ca149c0d1876b03d1070e28085770b2e098c3788663026e1dd4471853307be20d40e181ef0be50f8e2c585c713f20b1c0e08bad0e8e28aa163c2cf058e092604a809104910b1e167858b0b72171c4fc8c3701ad073614e8bba828715dc2cb86fd0cee1bc43318d8d0de619643ad8859117e3e5c16a8a5309521bdc1ff8a8c80270b3c21381370a0240a423a85770b2e1bc4331875b10b222e441388b304c62eb429981c3039a07bc1f182c6800f011c003842b0aee1694213801312ee1c92003c0470856011c0a08241045215dc2cb86f10cc61bcc32c81430a320fd442f800707ca2372003c57704c61c643b3800711b90fd616780270b1616e42e389f901ae028c12581c1175a217a0a1c4270286004e53180130f3509060238241084e10ac31685a510760f8628e87548483011c21583e1008e15dc24d8457111e165c1fa824088af109c2bb850108ae165c120c6f90d9a0904336882088af162c3168ef90b860b4c23f84a10b4a15dc2cb87250de6142c35484571dca261a22bc6f10cc6090422b899e894315dc4c289f51216165c0f785390de1126e1f082cf0282114e23a902887eb149412043e1808e10ac13f862d0b4a15dc3928519110d0f6e25f852508a50506023842b02810d7e28d8a0e858f0f842f941418aee05042d28047026e09fc5e087250a36215c2cd86f10cc61bcc32c85a50aee098c5d68f9700861404451810d0eae209445581c3097e0b1c0f783df0be509fe2138046828315dc0a085a517821dec392414184fe22a42cd86f30cb216942bb85190f6a0f6c0a0427f8b4a146c1af81ed04fe118c1d489d90bb90d7e2d283f484ff16941af81ed132e004c13f445783de208221cc34b0f7510162d98b64818b3e3406243f58a3611bc0f643e585aa075a1c7c85708d2216a183c3330ce1050e2bb84a0808f011c43c80470aee165c0a186f30cb20c1c4318bd30392212a183c0471061050e0238307059e15dc2cb86fb0d721bcc32c886317a63e5c41881c1039e042c72b88d9074e049c0a14307808e222a041c1cf17a5011e02387db071e011c041881f107221442ce86fd0cee1be472982551cc2072410b813f019d020e023808306d6214402383070b56305443743078b4a1d5423182cf2051020e21c8457071e06642ca82ad008e0fd416785010b3a1bf433b83070b4a126c3aa881f134a0f941a786230b3a1bf433b8595060e345c107840501062e8224dc56f15520d3c20282cf04f5115e023836a87f3146443a436b90a221d41b5881e871f011c434436b897a14640e78692842b070408583a683af15dc5e9838f0416267a023c04707f20dac0eb87d90aee165c40e86f91ca620dc42a825500ea085452d41d787f2075c2bb85970de619647cb84570e26108c63b436b86d60fe60eb83f90936296c384863c893715dc2cb86f30cb23e5c28084230fd21c2424d8df31019126e522863288af196421187d5148a209a1fcc5770b2e1bcc32c885307f210e6167812687f33e5c0d4c7dd03521fda0ebc5770b2e1bf433b86f303ae0dac1fc84390eba398418187ad05a63be44a74439833215dc2cb86fd0cee1bcc32c8595055a2f4c2808439060e082c1088d171742081400d8da287f316542b18c5f086a207432c85a517a63e5c0e0810b074e20ac4128b5510350dae2bb85970de6196441088530e2620ea0ebc1990ada15dc2cb86fd0cee1bec35c8595055a075c0e08e4b06d62eb43ae8ba10a0210d431182cf1a2e09ec7a583f9041e0c1a1fcc8ff0fe229f447d436b83ae07042bb85970de619645e9885283af165421a85010332133c2bb85970dfa19dc2ca82ad06d6075c1fc875d059e0c1c1f2c3e51a190fe60cc85770b2e1bf433b86f30cb216541568bd30872) (ReplayFast.packedGroup 6 0x165c29a896e80f71a7429f401380260b3c03d8a6d0b2a060c1578a71004501ee009802305de0bc42158bc100f6004c215802305de0b4c0f4820a85df0b3c1ce420b8b3a1bc46c685950416146c45888ab0a4a16f2105c8d111ce237c34288c683d30b3c5368023059e15b41348c5b14e20e745a782ef098a29640a581090496090c4da80a1057e1f242488460802707a40098595086907a61b5820b0ac616740f4835886d7122400a8eec802710ac1058bc10026008c1ac84931d210d663aa85a70b4a231a105c9511122167437987830d3a147428888ac802710ac1ac818317820b4c105836b07d61d5429a801287d7167437e867712a20cec4eb8881133a1e0a03dc07b07d5004e2cb86f30e4a1d240098a5487d71c943b48a9086b30fac011835909ca10ac2ad870115a6080a1f5c42b06660dae2ce86f30cb21a741b58497129619c42a389550f050dae349836a873f1564317424186aa0d341204379854207e214ac3190529060e28081828417224438c41d182ee097a0c1c0230b26060c166819385be09a4536829e8307164c7ae82df04d20c6414f413184d22d3a07ec5230ed1008e0c1802310de060c0118359000e03f4098853b009214044d185970de2198c37c86cd000e209c45d88b907b608142ca8a690556053c5db82d305ca267c0f78a64826314040c180231346165c37986590e12209a07ec18300462d2c4c988630a361d72011c183004614041ac8205000e165407e853b1d32012410c887910da207c43b84bf0a3629a42ba82ab029e165c5db86f305ca1b441f5887c81fb03f40c1802314e61404098886d067621aa098c1310de6165c2ba88768263196434e8401103e27c441c40fd90a2008e2bb80fd0b2e1be436680230a02060c1ac8205000e16544a588630a76146c024899b11f629a41ed82ab029e24444d040fd8046060c5a5875c804714040c18359040a001c01181310aee165c379865917a61bc433182630b5630544eb87130f060b4429d8e99009229a46db831105a60afc4cf8285041a082c07e8b92826315dc01185970de61964280818306b20814003859513ae1c4c3c1853b053a29a4038c42b0555008e0c18071178214041ac8205000e04c4011897f1061008e17e802305a214ec14e8a691b6e0b9418840238d4e20f44228023107d04c60c180711782001c17e876911aa228441a88b100471a9c011407184c615dc280818300e22a1c51483fb1ef501c62808183000e1da46f985770b2e1bcc37886630d3a228441a88e311620cec0f786a70e8e267c427819305a62eda011c33b08da167437d86b90df21a243798695004606ac1bc839f02d201c403a81308307060c00381d10b2a14ec74c829d179e29d45344183903e074400381590306108c3b089d70e0e291c48c470793ae140444285970dea074400381590ac623cc414418388461d840e8800711fe23e447d859d0aee1bec4b186b908fe29e40c18e9902b22edc47e82bf14021c7448241d183a220e40e887890f3a20fc2bb85970df61ae423681ab08fe1c1c0f6478983a21e0e3d6883e83a31ec40e886a708461e24291851d13a1074640d881f000e108c3d88501110a165c37987bb0cb23e5c0858bd303a21bec35c86f90d121d8417e87550e32169c2d2878306661f743f5833712311fae53c81ab06f205a409f8e668fbb169c19b89288f77148c41247b188460ea44a5875d8eba1d52383c707145d1e262ce8de90f111eb628d884a8f3b108c422478983921c4c554853c8f07241c495475d8b4a218a3a6c76910cd1d262b186bb0ed2169452147478fde219c80788be8e33245c50387548e132164420871310dd1a9e0e48bac892f2f0424b8769117d0dae527849706d51a4e4128523103514fe29f86ba8ce316ac20089508ca7248c5344643936a00c231fc721182518f6407837d101118ce0da8ee88c3b2824520461b919211a4457452b8396115a246c4bd0a5612322f9cb7b1199177e250892e8ba7159475445c987ce186a265ce7312d507a654384cb0dea07a22aac9590aa900a6014835d16d9171e239891288cf210423388428b3722340c288d28aab28f4291897a8a730344113817c8a67285c502837d1419149e23786a682fb0b0c0be82c889ff27f416a89e489b3148c45444b58ffa1fec40144879742121c69343318aaa154c19844a98b46274a250c4a114ba0cec19f8a3a89430cf419f8a26893711ac3f0448786e634a222bc565175d114e528833b1465111619e833f143d101e2c7848709fd0ffe3ff8805090620021afc35f12750fe6016835c87eb131c27243e59bea0c3a1f1c47b0765097e25a8e0c80cb0594032407784be194c03b43df9aea35cc1b98bca86ff0304068819686d71da44934001806e00d4000418d81c206321afc91f06fa24b217cc07502c105be2b2816e85372a3c14d42c78c6a085a13fc5670d361b1419f84d30a861cba120c9b5147d08562368469118107a61af88a28283216c23388588223224c45b404784222e12011cb4d14f1001e011800710f1008e011842b008d008e08880230282001c55f8007008e0d3c08c81c110e611944288871019f2d9c06741198f620e9c7a08119023626d2088c00706d5008e00388730b4a008c3aa80070a3a20e2011c00710a2001c0a0827f03d20b3c2ce86f30d3a21bc3c187490e96))) (q (q (ReplayFast.packedGroup 6 0x2f0a096c2170f36118c0968b51189e059c531421788c604b4814416798922482096ca630682110c1528b6317820e4c49082550392085c3cd84bb0d1a04b4364866112aa09dc1338166842f0a945b1823b0de6085a11dc2a516c624842218bc1039209541c985ab0c8e196411d895504ee099c0b386fd042f37b424d416784aa19dc31c899d1cc2085c09f81670bf611ac1b2449b8a0e313a152c2a508870b3431642a5854a0d061678340854b2484221879b093611ac53185ab183e313c0e482550b2206ec31a8673042e2a2418081eb05a61b8415287e500ea225a221c2690b62110c2618b4e8937298c0e4826904aa08a445a8a6305fa16c422185ab169e130c3cd81e1183e22f421681990936061468546378442091a0a1c6a3028508f62d1823c8c5f038470941b78a0e06da304c57d0af227a2300c3b9011e03742fe45ff878e257a1cec565073916fe00d8bee8b7b23d42de89c512a625322dec937138a25e22c6c507113d151e0cc8c6c894b15ec14187170b7d100e13181ef0e1e1c4a13ac46b021e129432c869d04e906460c8831484eb09d42a384028ae709a41f945558aca15a44c6453f8a362f22137c1dd04dd064615582a903222eda29cc87b11c207bc419452b83ba076c3d7451181ea1c9a26dc5a30c9a2b3a26ccbb705a211a226ac5730e4910e62b38bd080bb10e402e44d3947a273c16a89ee89a3204c3fa82d50ff106760ce870a87f300641fc44cf8a72057c40a44b589ae185a24bcc4d16b20dcc62543fb87f63522009c3a70025122e6e68f7e834306842af444f9aba0ef46b0426b88ea0e8474a405d80ba1392101c59304d60932063c44f018e080a244c4c703b61392234c7111499114e23a8b98889f164c40c434d8ada13741a644458232008a205c3e90ade055c3bb43fd80b61eba1e5c5a30b4e29ea02ec05d13690d361aa840b069a1ce21cec5670ad2269a1c8c1cf14290d061a0884484b705ec4f68f46802309a416f801080db01b412d438f8a42074c22b405380a61c121b5c70507c50d0623588408623005c01442ef942a218a119c0950c9d00be0178b568153078405442158a4214aa0f6c5650a42074c6ca405f80be001a094c4cf0359017e094860700bd04a610a81ed046628c409442338466085428c85a5157e26a443741ed8466085428c85a514c607b4428423387a6017a10ac86310f208cc5d64145828a218a0e3c7711055063e2bb86370101017e0c7805f010207045d6886c831f017c42b411d8826015c753811c80bf017c04081c1014d017e42885770102070443184bd00bd020601180811152063c10a84230102008c2ee81c711b10bae2d38754831f0bac0c7808100460ff2175c08100462adc10a885f0c1210ac7e742158102008c2ff418f8102008c45b807b0e3102060c7808105d60bbc1888c1f0ec2085430483330216241c4f9875485df020417743118102215a175c423031f02040c78bc1115a169428c8754831f063c04082eb091e22c20c7c081062216ac0c78b4a86231da4177c519115902061758081017b0bc42c6408185d609a428f82ef08da11a41a0836b071e02f40408311072102065b980810f690e4647388df1ca21644379839114250e3e613833d107a15bc2318f2a86d7147c433838f1ca21bcc360836b017a134c43084b90b22284a1b5c33d10a90d061b58a4e85df0bbc1a0851f0c1208540858333120e0d6639f87548683147c3a642ef85de147c3b48c1f042a0d0449343118f6a15cc211844e85df147c5a58769073a0852175c0a9000d08562b183cb0a6e14d47c4420b8c0226620d5c8070969065610a84d081d30f4c3e040a981521acc054859505ca314c16682eb037a0aac0c88310815302a40748359116220d428f8c1e81d302a417740cb88de0652054c0a90416165474c853b019603a41558221035503a618983151b8a03a44be41ab85be1e2c5db8dc51701032e10580a91ca21bcc32c85730b460d6421780cb0ade3f2c23181ab0e4a146428f8453123906ae1058359015214ec024842f019615bc7e5846302b2394437d86b90de236342b985a30e4a187c74c8bcf0046288c0d5891b147228b44e7873509062ddc28582d30dde2edc6d28d688357146c53b84830355032e72886f30cb215cc2d18bc1088a1c9428c851f0196114e04189d0888b2f042b985a300460ff4392442f85420b7c18a43fd8ef623620cac51f0dbd02a61058e990a7610ac054418f983e293c3b440a98b2a08840c782ab05be1e2c5db80a902ee065426a80191dfe0f0c0af8f2b0916153c22c418f8626063c1e884d4873b0d044d7435986b2219a065c931123a032c492435984160d641fe83a907390ff6168812716960e76217885686b3008c42f420b80460d64105839d0aaa309c60f88f6873b219c105c35900460e742ed844511de0ff410544458bb6206c28f85db04150e761ac839d10ae394437986c1103a292c42a439d928a147c10588ea86b3008c46e8023108e0e7472886f30b46158c26c842306b10e76011839c88033e6c80843fb97620dcc6a543eb8682136a1cecab709b21da21b5cc4916950d662ee86ba85df008c46e420b983e20da0f4c44508a5060e3b488dc80f711bc19d807a80471404009c023030607a400985930ada165421382af073d07a601186cf002501ee2b1807b0de6) (ReplayFast.packedGroup 6 0x175c308866f0162036464180f500ce023c00e8b0d1622358c7d484e90a1614947158d37008617340d3811f0876340a08fc05b1a2e05ec00e82bf1ab205c476c82fd05b5036e01b8d5f1aba336403c831d076e02c406c8c8301ea019c04780c3003a3ab46188d031ab238ac69b804301b60e0434885cf034a0afc6a840db806e036a080c0d9190600dc6af831d076e030c33f86830d1e36fc1c08ead1862340c6ac80db857e3ea2058c0b101b2320c5dd8cd901ea00dc6af8d5d076e016c68b808f018612dc06d8d6101e705cc70780e31aa5036e06c8c8301ea016c68b80371abe023c061801d161e02741d683ab1872036c707901902e2340c6ac830b033502c606c8c831776336401b8d5f1aba0edc06180b11ab501e606c8c8319b200dc6af8d5d076e030c1c980791ab60e5461c8049177602c67d680451daa1a0c3438dbf0bde02c4398407999b20e4c6ae805b1a2e166461c80791d3e2eea04ec4b1150501e606d80d9190603d401b8d5f076e016c68b808f0186007425b8a830312358202dc0791ab6016c01b8d5f01b2320c04e8c39072a07f43dc409d806e357c02d83b902d2023c0a48cd91b7e018c2fe80e1039901e601b8d5f023e040202dc0791ac200dc6af84191aba0edc033808f01b2320c00e83c7095a0f641c9809d1f5a016c6a980e50bf238f43dc829d187102766b083c7095a00741ec80371abe0eb408f8c3880f3358420c8d5d006e357c06c8c8306ce053466c4037806e04bc0794037813a345c03c8036825f027468b8169025e30e406c8c8307860374061801d02923364305819f1c7a127c0b183d8825f0e94097414d9b8228da097c09d1a2e065c6ad80d91906030c00e80371b5a3d6c76189070a0210ac0d58fce813b027461c83c3074a0a9a04ec0ed1776036c06c8c83032e356c02280c3013a3eb409783930299027606c8c83032e356c022852f08320e4c6b0809d03fb17d4306814981b2320c0618148832f065c1e183a1006e0a9c68b419787923d6c00e83a107b214042118356831305cc707414d87860a9a08fccd902ca0364641806301ba030c00e8a37033e182c6df849f1c7a1ee41c98a830c02358203cc1630bea183406c8c83146e336201bcd5d0786007401b8bbb17220f646b0814d023d00de07080370bd6189c1e1801d07b2030c24f84ad031605a46b0403781c20364641803700de030c37380791f5a0c8439b8a6882c703646418393074a1ee461c414d893e053425b8d16829b02241de8067018605a406e8e1282932e7466c4147829a021206cc0d90856192a097c5d101b63b7a08fc049187104062cc8c3881b3040406c8b788207052412c41018206356c06c80c3086a36cc0a48d1717763364070803b020201e408f85e51c42176413c812580be227a080c0d91b66345c21a8cd902ca05240818b0f1f5a0f1420c80351ac2358c08083c1177603842db8c6f06b630e208fc03b01c2030c00e80790bca179c33e8e210cf604bc007834507263b0c5418d5d089e3b52081c10301b20492020c0410a11040e66c80ff1a06030c756860b1c7a03646e9839307f2040c21a8db30292345c5dd80e1075a3bac61c4103961e161426e810281b3030c00e80d90822047c76183d9150635842e081331f5a109c2dc83fe823f036400e8b6081b311ec1c983f7003a104421380d9082211ec0cb8199095e05dc0bc8315094e01b4726896a81b3356c0998bbb01862c3c68b80e101b23eb41e285b51ac6106401a8d6107820ae4681901919b10366070803b018601e42f285e71c4219ec1a1800f025e3362061c0d91776030c68b8137096e336409d8c8303322c3c0a38fca81b304dc00e8084818704dc00e80c31776336409c82591905030e03781fc8083138c5344035883a105c194401d9ac603bc5dd80eb187200d407880d9003a047c7d68041040201e2020c11f1aba0efc0208d6101de2eec03080eb187202240788d1701b2179406185f702c6340a08fc04101e710646b040419aa603bc5dd806101d630e401a808901e2345c06c83c102d217e42fb8e3d0c420d945c2804119062e2412a8188808303c468b816901d630e404480ef17760f0406c8d53003a356c03087330bd2047c7d6836506b602ec587805719b2105c20e80cd036a03cc3d783271abe01041148dee86cb03bc0788200823f2eec10085d0818717940778bbb00c203ac61c808901e2345c06c80c300b617da061c0eb187203c468b811f0bce38f406180bb161e0efc1dd8d5d1abe0c9c7ed83930f723d6c6e18c83083e13cc081850c823f047c2f3435b81122eec03085f9023f38f46a98e8f1a6d00760788d17003a016e0b28cd8803b0d946ae83bf01de2eec03080eb187200d404480f101b217e471e801d04022e1200ec0ef01d630e40788d17017629a4271805b06b600b400e8407045214245c48c8307aa1094216811e86b70d6c02c83930f72320a1b2cd5301de2eec0758c39006a02240788d1701b2030c05d8b0f063e370c20c84171ac2336410083c102d22e140668a6901e606d41fe434192d21a32152cfab0d190a5e2c382968477076c0ee8642825b118c096823b0f36017c6278b510682298c490812d04761e6c02f8c4f157e020c32e86c50d1a14145b1423b8476118c133c56d1f9508ee0968507000e313a10bc4930965059e23185ab14ae)) (q (ReplayFast.packedGroup 6 0x5520d2c01708f601b47a5834f0995068612a81cb0549050e1a0899c8173073c13b80b90286197a0cfc51909a9066e413810f1039065e0e0810b074e008a03dc07b14b106260bc825a818b154c0c4409d81e20272023c0c5025900e601c8046831315341cf418780e222620c0c67902bd05ee29d8e99053a194a0a4c5070292234a0b1c4e3076214ea0a4c501119e15d442e814905a621cc5ee8a7e8293052418a814d829e2eda0a4c595055614045ee831509ae00720a3c2d30ae504c61678636825f0b7c7fa405580aa092a08fc1cf04aa06ec1634101855e0a6a074c1a910a5036e4dc89da81273d04011407b802e2fc2038c3d30ada01c40f18eed059e0f441c5407187a6024c01184df00f6036c0388007004615b407481db03ba03ce1348c5b07dd01c606d84b701260f4c03d807105d203a2038c4b707a6024c03d80db01d2141c038831281d32dcc473884b01fa22b206dc09301b6123c00340db87a6024c011807b10c612b40e08fbb175a21e203dcdf30126108c28083d300f6228c45c88b301d222fa03dc3d30126140403d86a30df60c8a03dc07b01b60cec4508895113603a61be8b7f0a7d036e2d28563116207544528825115614941ee8ded097e1b0c37986f905a61bac366826107b60c2443681eb0e0101ee03d81f1114901ee28d81f100f62252049c4230a02141c1e988e101262394457889f117a2324055833b0a7e27dc36940938126141c47440938b1a141c211809307a616e41c6842b106602ac31881210fda01d45ba40d185560a2c73640ab91ca23241be88ae812b18f440b409388563922035c05d1bde3b9a02ecee71b560172032cbc51ada084469e405d86561392029cd771a9e08445f040438a46175201bc1c1010100a618c8700802f11d400b806503c200dc2718028806f11d400b806503c215b47e584df0a02141c09880070c46010c15488e100d607bc01b40338ada2e9a014c0530765005e23a80170ada3f2c014803302ba1404003850711c20aa41e9804300d607bc00e820500ba006c6d3406b800e21ea02ec2a9040e081450184c71e821de402d81530c61010e00388328067005c283802908ea005c2b68fcb0552140400388e104d60fd41028043003900a6014826908ea0f3c1ea803316da2844380403384d211d400b90290f2a0d2c1a983ed16d23c2c15d815d037e1eba014c26908ea005c2808065124600a4019809302b6057403584590b8215643bc84e5145602ac38181fb00b901ae04985070a0207ac23a90290ada11fc51582f707a62d3c26e83b31ce61014096806b0b4a02543aa859d0a3a1bec35c84a31089025647088e90c2a1904184406b91ce04b446886af11c900ce23a845d0dba0bc40c082ed01d100a6491856d07ae005427e832d0dba0bb4019401788ea01ac0148387002a13f419680951f96005c06882690dba0a4c1768bed0065034600a832d01a2025406d85570b06135c16540db8a0a2eaa00bc065035a005a051c6ff127225ec0e489c6802f01ac0148387002a13f405180db0dba005c1768a2a81b7028c23a806b005200541c384fd012a16d47e5832d08fe019400b83d31456094c15882f30bda157c25c80d1084a0e7409680a5152619a422b8d8d110e21d439188dc81a3001c43288e511b621ec5188832814700a424a8014805301ac00b847500520f54068815b014617fc22e401788ea005a014c06b00ca11d451580db00522dac1668e95056a03cc0ff825281e7141400382a90b7a351c52f84ff11d100a6035847500ca2d442da895d00520b8415480070b7a2c0a06dc4751d2a036c2a882b90b69036e23a806500d628ac2f68e950a1215ac5a882b504a6036c1028bab00360fa43828ed10765036e23a8e9516a20ad42d08298805316d42a882c2802f005c7c680288147056c4e1845e812b16c42a882c880d7028c16682b3056e16c4035801500ca02541c2832d06320e1c27b83a1120e0f5408180db0a0a167c21881a081b7142450e80da812b01ac00a8495073a028c16682b3056e16c40358015065a019418c838706f6086404a822507a604b42f6855f097213342828701000e1ad454e88e481b7001c15485bd14d20fec48a4095812a28aa051c47500d6019405185b5002a154440a8225012a0b1451540a388aa0052035c47500d616d415d8e9480d7153c23a845908be0f3c1ea806b0a9a15ac28484190d59019623a82cf01b61574814802700ca028c121406581b611d416785b52052009c3ac855d03862d440e080650147088451540658aa20b3c013847f048e0fcc05182d307a60f3c5158a11135a1ea4501825101e6139c1548ae1163e00745798b2f163a019459940f3825a001c4708609139a03cc54b8a9914d6286c28c827e81e7151423b8715137a31644ed4033852600ca06dc1c3059e11d422a83850b6a0b3c2a882c51fca0b241ea87c881b3061c5a940c383de0072058c55909c2104a004c569001101fe25d821480f311e4040406783720bba02dcc79192608445b74043906607bc43d401d803a2eec01b8d5f011e036464180c3008635841dc8cd901ea03ca021c4190085007602d8d17003a051a021c0b100f200dc6af8d5d01b6182c34785d7086e010c6b0843f1a06016c68b817700fe057a021cd5d006e357c18e83b719b201e4080836d01b6182c3478381097e) (ReplayFast.packedGroup 6 0x23c01e809b1de62caa04dc5a701ee023c37385e51c42039c04d822d146e2b6c57582bf1669026e0b480dd0dce039c01e8e67060219d433386730c8e179c71e8c190bca385c710809b0cb6150429a82851c0218ac11b409b8a8214d4141851115bd023e0b483c1061902361808677020a00a408b408b8be2180c04d87b9183216b4330808b01f603e41b48955022d022e08a81a7022502260c288b4806b0f1401a408780e2187201bc2af0242066402c82028053159c767400b8ede00a4044800b006e037a014c089001600a44868f5080530224005802905fa001c04380db0f1e0234005859d0de61aa4045808f1e26005c3e24087815a1bcc04340ad8d5211e4044800b0116023c4318c27002e1e3c3e28f2b1e2615bc3df408d80661efa044c76f0112002c04686d30dea39442cb87d10aea03fa046c00b00520bf40038089015a1dac2c885a50ac6022c047808d024e14043e887b71ca2146c37985150d5212e42a18d910f8609a450981ab0f79049e005802905fa001c04480ad0ed6049c25c85370b2e1bcc35485010116023c00b87c31e261b3c3de412780160224056876b011e023428a851d0a021f443c68ab10116023c35482cf002e1f0c789872b0f7a049c3e340ad811e023428b87748113002c01482fd017a001a043c59d001500a60058029010e02b40a48088815b002c05680290e9e017c06f8e510d661f4a056c087001602b4014874f001639440a481310d661e820a4c00b00523944043874f0d661f42098c1cf001600a4728874f0d661e1a043c029010e002a07fc5010ed5035614689e2815b017c01480898f4a15dc2cb800a810f14046f6876a80531d3c37980290da21d9c7a8876e805300a404480ad002e002c01187210ada3f2c00a8087069100562268014810f0b3412381310016005c011856d1f96165404382bf08a20b040ad815d04de064411d80d702c60dbc19840ad8de61aa42b68fcb08c601c4044814901fe002c16680ad0eb2008c0e080d481ff022c0478799088e120c23f89710f41035635486590116023c5e987a317161122056c6f3011215b47e580710d52196407f847d0e96272c2b68fcb075e14ea044c00b0ada3f2c038807b015a02240118dd11e3e3fdc06a870a811315b47e5807b015a0c640478089075e30fc280876b0e9607bc39e40ad811e02240468c43075e02b203dc3d700f500a616f8f5d04d20494014413585be3d741668f1f061e0a8404a41258ada1e2c16f82cd176e10bc0e840ff8116023c3cb8f130f31037e35b8f591ea1002e06f8773011202343a080ff0eb61d14092873d039208d400586490a82377c13b810f0e5210cc09681ed02690496092874f01be1d0412a873c81ff10943b940df8ee610943a2877301fe1d7c3ad824d01bd04d6283876681ff1d141678c1b024a1d3c07f87750d8e1d8c3b985810eb609d4394842d0ee503fe09a876f059e03fc3b98b5108e21d8a07fc2cf01fe146c3ab40ff8ee6023c04680ff1ea2145c3b58c1b0a061edc44c85710f7903fe07f808f01121b5c34c839b0ead04d6167877308ea2d42092c12508521dca092c1350ee610b43af81250e8a023c0458f130d561a7c4e48728849b043c38f41358ee604d406f41bd885a1f6209ac12507ee04b45ae8475011e02243a287530eae043c19d84090d420e62092c4250eb503fe236875681bf10b439440db984e148406d875d002e0ea206dc77f05d6216a04ac2e106fe3fda027c0db10b9012606f80b300660b3c211842703320ab407f8af515e2013c0248473120e1574569844105f62d7c003861d1a4a13443b2827c809300cc0598423084e0ab40cc80ff0092013c69581251a4e0ab40cc844116be0252092cc2b072a27fc56982fb1a4a134c02f88ae809f00cc30f837b0846109c07f82ad033211cc48385c9066630844d889b7009e02045af870d1022202428f8134809300cc0248427055901262118033084e01240cc859901fe06f40928898837b121c0758ec281ff016402f87e681671094028c03300a2001c21382ab037901462138033055606f402840ab88d20c4a028c4230b1600cc16783e7055a066402880b3173e02ac60d80ff0992186404a40b3803202ae1678c1b167d01462118059033200cc156858b07ce14c412680ab059e015c02840ab816613240558d2a849b15bc1f38531084600cc2c582cf1d6601640cc82ad0992025469585331b463fcc1af41938066017a04ac2ad0332001c04a80591a5500ce019812f8326109c21282690b261cb4126812f055e1c6a126c26909ea1cb20c9c4250a110146028824a81bf0b3c2b7827a806709a41f38033084e037c167824d084a164c0c982ae81bf09a4396824d098a0f9c0198425055e037c7cc852a81bf164c06f424d84d20f9c01985930ade0932129c89f00b2121a068c0d11efd090e0408199055e016400e8d271a1a2e846958c2b041a0e5448f42038c6231b2080c26d0056164c0808c6880b3166c3f6402584ba09b4012802d07e2006402c856d0066080a112c42708f908860e0878083cb2b342da41b183620792100c40117a907fe235816e80ab01541ae41fd8fb621bc087885083f715f420140c38186075626b830e80db01b426541cd8422352a0e1c4f90c4506fe25d838e835711bc35d41a98976020c0e78f9c834f27c41b441558a16)))) (q (q (ReplayFast.packedGroup 6 0x844487414395562c041068b0a827f15ac2b784b71b6904e62b5856f086a12b4144411f865e242208ac05718e903ee07d8ae0820f06b458140fb955a04f457940e587760c3203fc15b0a0a01fa041c6bb0b5a1c54072407f9136056c48b811f00fe08a407d857901060bf4168889d097e149408a813908a6262c0a188990aaa14640838ba90cd212a42f1843d104615240ba848d035d04e60ad8507113a020c08a89890a3603ec292807f0af2047c44c8555020e178c10c82d309b1045644e811f1046050c1c88898810704540418862822b056c2838899027e208c365813901f6047c50a83db022904fe0ad850711321594041811f122e1aec28c88628107208c09c80fb09ce056c4358263010619943658a6713d60d440b64083827221ac0ad8659010605b209cc0fb0af201fc08f815b0a0e22642aa84bb027204fc4318519172a178c10c8146827f056c411850711320e4444e413981f6149444e40c389ce030a07dc15b02da04fc4c885691432047c48b85190d361b143d58822813f15942d686610d761c5433285790976027c37b8f9705aa2a34192823d01f614a409c80cc80ff208c0a1889902c6250c08f891700fd058e0ad8507023e245c44c81bf1079050e283815a827f06dc0ad411f823e118c0ad856b1e5620f208fc16310aa208c0ad850711321a34364866112aa09840e5827708c62d74435887f0286047c1da81a105a604fc0f582970fbd058e411815b02c605b6283889882c7118c2d5815b035209c45ae898282bb1094214812c82b7227c0ad815d030e158c48b859d0de6255c35d415d90aa227c0b1815d1131058e038815b90aa227c0b1889902da04b40c0815b006621aa0adc163113205b4096889f0b3a1bcc32c8855140e20f47a5810b02b609da0c0cbad032e2c8a0b6c89f02da158c48b859d0de61aec44e851d107905b60b180371131058e44f8563122e167437a816312ae17520b1c89f10aa0576624882282b707244114125817a04920acc59d0de604b40a9c5630d7605362d485a50a7a218a0a4c4670282309c088413180be217a092c0f3000d003e5ad800f0456311208cc19b0fa90426431851d11d6218c430866d128101b628e895510c5004e1c1811908f6004c1a7806c81e70b9477c4055927e015206fc0810382256a055c8630a3a20da050c12d18ee0f8472c404182e6037a01bc041006e137c0ed81dd0ada03ca020c507002a00dc280862300630aa40038030806f00dc2b682cf0f961e0201bc2cf0a0201040198a6d00e200540118507006e02ac272855b0e0215b42da847d0e36052c3c08559049204244da80a11422124402e8f4681570b3c2cc824a8083141c00a82a900e2140418d8041053a1e02020c0230a0e14040558041106502ae2808489040a141c00a82a9004600c629c801c802b0494283801501560c5200ac031049e00542b682d10b6a141c0388f9905c628ac23e80f9025703c453a831281f3109c155848a81570534155403180e20054168856d0a0e00c405585b5044a0aaa018c2d1048e15b43e540158ada0b442da8de101f215b416885b502563e6415e8015057e088c23084ab0a76077426f841b006104ae0388159062a36dc5db40f98c7e3a62072c6f70e460f0416a82630cee19842f0830106062f4c6ea80e502d203e2093c5a71db902360e9808c822f098c63e40af8b1602bc2398217183502be08b8071017a001c0938507127a20bc4b980af0f4e1e4c3cf80090f0902be2c583e70ada02f42808bab0256141c09385b90716045c098850700e2109c2088e49015e090a098c071017a045c1548007024e109c724819d013504ae280811700e202f400383e70b72162c2b681b5152a30446f781e706e2109c2128199055a094a093c501069e16e411f85c715ca0f8c1ea8dfa822f045c2068266822f08741d182e505b104560e789808017002c3174039801600e2089c00b09d9000e0058002820b002c5c240ff8016385207cc00b06c5033600580cc81ef002c54040e780162a8a06fc00b1c1d037600585fc81b7002c2fb40ad801638d204dcb5f02a61fb2047c0710a11023629081b8807b10a4212803c808704ac7e4403d912a230446381ff116500a6515856b0c2e093c16787cb048d007e0c0878a801f2d6c0b6822f1a7d003609f80ad01361b9c2f38e3d183205a406e85eb0c4e062c3dc846d01ce00f4006808f0c0a17947108061077228dc2b8811701b633a2006c00b0136023c0b480dd0dce17ac313818b0bce38f43dc846d183218a430285e51c2e039c01e8e670bd2007c0898117001e003407a80fb01f2159c01484390e5e149c2f086cd0daa0e540ec8043011a08b42898b85077a121406f8285050215f40fa40df9c2e07cc06f404382d2385c335863b00c23bcc6ca8651090a010a06fc0df09e214dc27740df89821d542bf8d9a8087087c16e8b830a1e07d429b8286803f05a406e86e70bd6189c0c5809b0bce38f43dc846d1832181433d85e50cd6039c01e8e670bd201842b480430d36377c34b80db011a007c06f822f0ca22f4c24282dc81bf15a40f68d95038a037a00fc46d003e3f1a06fc0df001e04341a340df8016037c08a40db801615a434d86970086377c06e803d0462036c139801f021a09941cb80df8672172a06dc115022e03e42b48fa7008502b60b4830c8137) (q (ReplayFast.packedGroup 6 0xfc020851d00da218c13189d4808304945008966807f002c0928a01150900f601d803d0a02165403f800705fa0154020834f1e9637ec035810300ee11141fa82ab040a00741fd8497007e0f7a03bc6db084e16fa020c001007601c401e800700463f2c0208dd11e3e3fdc749814f0129010601d8007007a14040118337152a37bc03b8c5105c2010203bc2cd02be05fc069817d06e23232020c00718a20b8c01d805500e202d4000803b0b2a00f40578023152a010400340558002001c01d803d015e165406080bf07aa03c40118a951e3e010619b80411f960b3421380d08083001c0af83891fed00f601b803b80be000e01d800310e900ee098803d0076017c07980550de619647e78f9710e900ee211805f0076002c46680f300be280446e403b807a00ec00b804080ab39444ef404187d211cc0408a49023900f602080170079010602f887501e6017c098842702220f2c01d80a50d7d00f6054803b826200ec02f80de807700ec02f88cd01e6017c46e8e510df61ae43788d8d05a221d401e82e7001500f60008de0807704c402f88750042063a009c5631332082c479400d8b4615a4009400b80160034464401f867e01fa005c00100761674379803d003e049446585a30016230c45985db0196210c0eb88a4807b002c01e801f0282049400583590a3e0f4c4ca403d80e226ca01dc0710015007e211800b801a002a009c09f0105002e464801f0a5a001c2ce86f3001600dc03d80bd0e7e004c35d88c70a3a210a01cc03700f606941a78f4b02360daa009c12d032a0d3c7a5836b00ae004a005c01f10b6002c01c85ab007500e639f859d0de614b435d88c30a32231a00fc055118201c401e801f0072232407988cb00820d64211814880c306cc54a84ce807b216c00f8039119203cc465807112da176c53b401f807a007c010c00103ad007e010803d0f1600e4464808105d205dc038801e80ab127c01ec039119203cc01e8359025a181c0ca40418b56168c0cf873a807b16ac01c88c901e6232c2d188c7033e14744618015108500ee4618c1f038d00e621684250242216c01082a30a0e01fc3f1803900762dbc03a882880770a74725853b144100e608788b280430084464803900be230a01cc0211192216c00a8871175a210c0e48828804310a42168425025a1f8c42d807f10e222cc13186a5067e1a02006c03d0d01002e05e800300be21d2001c279000d000600080ef1d420004042829d02a216c4125856d020d0006000841900fe000423f856d0ad615bc001800b094212b4096862503d1002e2b6856f06ae00042b58b21166e02742568af7086a2cf409b83bf15c6033459680f502962b42001c3d307aa00042b5856f0ada16bc188854d0a96000c77c849904a231ca001c001078e15442d88017058a1272000c56f0ada00042a7854b06ae108418f83a11cf2006c2d8805507f216bc22c8551099d000607d813f00ee058c000800307a6002c03f8aef06e62be42b6856b0ade14240b084f915d9002e03f856d0ad615bc1e984a1001a0be40b4807f093e0dcc030802116860f0400540218ada15bc01c83c107722d1c0108655163500e60b480e1093e036a006c16901c2127c030856b16522b741e0813d01ba189c0a3808f05fe139c089400380fe058c07d8077000204fc2b6854b0ad615bc2a78421086a04dc0a5800d01c2000c2508ad31d86167407586f30cb2020401c8b2915ba2b2c1e080f5008100e60e080e1007615b42b78fe102c20784107822915922b6455c8f0701ea2f4c766400d80c22bbc56b8ac501c605cc3988afd0c1a0f04056400381f615ac2b78435029604dc2a7854b0842058c03b80e102d2000c5618acb15aa0f0401c80e701ee2b1c13c81c31591000e03b81690ad615bc21a813702c6018400186e70bca17a4710873115ba056c57440038a9e152c2b5842102c615b40018add041e142427c8ad880070e4c2b5856f086a04dc2a7854b0842058c2d780f5146e182c3068e3d0f72000c55d83b3041e008455c400382c6038403b83a500062c941dc8040800701dc0b4816301c201842b6856b041e000c6208142800715b473581b116122c5c1dc8650800304fc2b6856b0ade2c8457b800107260f4c21a813702962b8c5688a370c1636fc71e85eb0f7201f471f8abd160e06c45894001827e2bdc59080e3153601fc2a5856b0ade15842a78003025a108421a8ec3026e052c57180eb15a22af40008a37001a38840454003800603941dc8bbd1671039609f8af715c604f424f81691642038c06dc0610ad6036c310814705fa26aa001c13f15ee05a45908061166e0ef4001860d15c604e409e814b0e622b4203bc0fb02c62b9c593856d0ad601dc1078509163213e41444077827e2bec09e8165164e2d24071807f0ad6039459d803b06e6041403b8b4107760bf45a28f5b0042139c58c8ebb03ed03962b6856f06ae0e841d68b4501ca2b0203bc0e300ed03ee0b18b310ad615bc570817316660f0408a813718ce03ea08ac061163e038c06d85e501ba36fc2d785b100fa1cc407b8b0303ca045400e4163956615b42b5856f05120d8403f816307a60d5c55785df0b3a1a2c1bb4163954215ac2b78435155a04dc0b98063155604fc0a58aa5153e1cc43068ab502b70f04001414782d206320a1c143028e2a9c1078afe828f) (ReplayFast.packedGroup 6 0x9c079803b111221246f9802b004e02f40798ef905a600c4283803b008e06ec3398255060a10b45f1404793ba25d44fd81171381010e00585a7038e23c449a808d120100ee0188507004e06b401885810b86106401880270a0e078401580bd096a168427540319df200ac05e80f309ae00c2017c33d00fd00a62908080804f162c013802f0b8a0bd40148020805f01f46f980b308fa282c03e8df3016611f41e6802705ea27e406b807d059e00dc01580eb0b86315c125844b057a00bc04240358b4234a2013c037059e009a015cfa305ca00ac28080350a0a00ec7e48df3150603ac06980230442285201dcdf3014900d60158df3006a011c0214035809e00ac7d18fc91be600d45698068806b1414066802b016a07847d18fc91be62c142c4803514d213d427c841500ed00d601d8079006a11b417880d0809f1414157814f03c214141548fa3019a0a3c15781510a0a09e4015842700fe0d5c0608cd51a8234e45d986e31a1d010e282802301a602bc50a402b80563e8c0218df3079e0f5428285010f92034c01185a50a3212f40278759048e04b40668456809f141428080d30086008c25e85a51be616cc5b58a2b01420c447c2806d1f1a08cc005805f08ca0852015c5890086024410d40218056000e028802b0006013c010402b805600dc069402b80fe008c001802b025a05ba010c0bf013a01fc01b80d3067a008c28c8b870b4a0b3c01080991f65008612581c1097a14642d285d280070b3c03880210116034c063800b0b4e000c0438066811f00cc09580f900a9013e01b802301a614645c385a5002e029c37486b90066005c053800b0c0e14642d2808f084e08fc02c810b009e3d4c01e408f802e029c18340038006023a069c00311b50346001811e810f000c043409b8006026a027c003009d01660018058819f000c47040cd800616f2065c00312a5031e001861a8183000c25040b780061bb205ac0030db102c60018630815f000c3e740ab80062732054c0031279029e00188c4814b000c3b240a180061f3204fc0031065027600188ae8127000c46940818006213203cc003126501b6001878480c3000c4b2405f80061e4a022c003111900f600188e88077000c48f40398006219201ac003120500b6001887a8057000c45e40158006005430e402380062392009c2690079001e23c8054800700ec0098007000600ac7ae802d0072008a016c157002a39a2015c02b0076004c003800304d23d7416682df03f2278c14f855300c2024a015c007002a000a009c013007500660158019005a031a009c007000616743798659002604b401a804500be07240a68277002a02847ae82df05420a5202fc003000e004c02f8003024a001c00a859d0de2363400980170a0201e4005405f802a04d40114045800e000c00a859d0de6004c09681250ac61d0c05586ba800f017c0098003024a00d401b8007008a1e0c28e85231159011601b85ab0b3a1bf433b86fb0d721bc46c686f30d3a196400b807f001607c41ba8045066a1404055810d00f21474036888b0eda239c468826501b226740b582d701fd01e6425884f108a08e44244007800600dc02f80070072210428e88ba800f001c1348003006e017c2ce86f30cb2008c4a58951038209dc085872d152a154c26380b1081616cc267405f800e004c001803700be008c0e08f8b152a056403c81950752090406740798b3a054c379405f824a017c00b835880bf000c00980390259004e038800380be000c09288dd11b202943b4801300f2108c2f9407987ce39443788d8d0de61b4402f816711ae163c18b80170101004e092805f0026060c092801300f2017c1e98ab680f304b402f81828027000c02f88470a3a2362001c1250006017c46e40038006017c46c40038006394437a805f059e01f4010808b08c601e400581c100261dec29e400380be233402f80031ca21bc46c686f5013a1dec1678269002e002c0aa8734813b017c3b485dd002e17ca01ac125106a027c01b80a7006a280404e40a7813a127c3b0881b01fa209204ec09d013f017c416409d80e220aa02fc05f016a02742ce86f30d8202bc0e086b70152289405b859d0de602a42b1851f014e027a04ec0af0b3a1bcc36081c1013a1adc05488ac815f0204054c5630b3a1bcc34e807f015202bc0928017001628d40608519117503067da8a550d7502a605480bf88c601f205ac033015102be0c980a9828a167437986c102521ada04fcb4b0d75027628f83ea811f30ec4324035802e002a000c0010069022e00081e2810b000431940838002097a03ec0011e5501ee00087ca80ef0004148405580023f2a020c001036900fe00085b4807b00042af403b807601c401e8125025a00dc2ce86f90d9a00fc261805510c61d0c3aa851d008101562ce86f90d9a1bcc32c812d024a2a4c3aa8055034621e202ac51d00aa206a035c475001500fe01d8501007600dc01e812500e2263c2cb86f90d9a00fc27281c100d6218c430881d10ce0f6c428406b824a263c2cb86f30cb201ac5e9881e80d704944c785970df21b340358125131e165c3798659025a1c4c4f387550a3a21e201fc03b00e200f4092898f0b2e00dc19984e30046005c01f406b90960156427884907b620e2020c03710c62524084403f8de61a7432c86f50ac6002c0f888b5024e))) (q (q (ReplayFast.packedGroup 5 0xa62148002804b000c000842d1f9d008e01580028043352c6a4805f1761006e0278b6e801b000c2828e4b07ca40c45ec4009885a000a003c003037a10a442e801b0b42000c21680010242001c7248b5e800f000c2168001024210a41bf8dc501da03c438580270a0e12bc3a8800903c22f7c00680068037000c2168015002f0b4418a831302f2020a00ac5a10005003624180a28017220c04487e0801301ac00540038042000a003cbb119a604ec63c40038072006c001807101a60024003802d005201c40698027002e0114006803c8007000c004c023002a00e4013801b005a02ac00440038072006c011802d00060b3401f806b0b4e002600b80810012027a001c023059a00fc03580390002006c0168263004e000c04080b1007a024c29081370af6120c0698501013e033c0e4871303de07ec32e8657094a018c0b88e531b1a30c410985bb0c1a095c29480ac80070004012800300c1009601182cd007e01ac01c801b005a3e5c358865e8047006c01680270072098c0408045007a0b5463e809e8037164c134801b059a1af416f80d5053d006e13480390102011404f8027007a006c169870103d609542b48017004614743728e531511006e2d18569002e1204001c51d004500062128003000207842128033005e11ec00080d300360f4c2138199055a0164686803f059e0092019c607005f1094000803301a6006c04e8081005e019c01c4033800210940244025819600e2000c4270036109400084230a0200cc27184410556026c1bf8207004900ce21280011e96108c00d83e7084e104c15585b313fe3924041809a8003109c0008057006e303a000c42708220002012ca69013d0006272855b0002109400d840f00e20154156819900b2349c694805f02662e8200dc12f0a0e04bc00d834f0846009405d80c907b1009609785930699006e1f380330b2604bc00d80410846009427284c70075010602081de8037108c00d8025006600ea012c12f004a108c21380430096015c02c819906aa14041578d271742017402f8d288087010c0974025825e0094021cf4b0846109c019801700b2009c040809d012600f429189471745009609780331736009402184c3152a1392021cb9b084e040201dc3791eba0254113400b8076002c0218047012d01a62158423085202c2033c2010059012604780488027164c009405f86e601fa028c07300fd013e03a807e8017116c00540478922002a021c495001500ee1f6800a8063048426d4015802a02a200bc0310846005a018c0b707a6005e0528017014d00ae2168e48804f311c013802b1be600c4283803b008600ec01588610056) (ReplayFast.packedGroup 4 0x11045b78001003e30f45d88c6b00220012001c017003e01bc0048001003a006c006800b0006017c091800f0041003600380c5001a004a001c051009e01bc003827900a629a44f0805b124603d4032800b077e1df4073861300061ecc547401d800e031420b8012802f002400080168037002400381890c1d003e5ec82111ae5003600386451d0213ea003c001003e00240168029002e009c00387e903fa00bc0f7801d001e135c3118612800f005c090812d001a006c012800700561f6200bc1210022046400b8c6c801f3a8c104804d001e091463b402f8c9a07f416a802e801707346ba4007800e002a017c00701d1009600387e6802f001c62f4011800e0662001c0030b4200d45b8805f1a4d003600180070852151a003c0030b42001c0068009000204847248b6f0022013c4134011800600340048001005a1f5440582cd0022030c3f9400780020024006802700d204b401687e90062001c00f8025037e005c420401f8a0e000a006c00302ba003200dce49003500360018033001200040138031005a001c01b810f0fd2141c012801f037e1f5c168802f187a003201bc00300120004090802d1c922dbc166801103aa00741078c928067000c28380330012000408c812103c22882019c009002d00be0bd802d8a0a000a015c01f0171)) (q (ReplayFast.packedGroup 1 0xb40068005003e000c000800700462f645d8816114d2248c3c881ac800f000c0048e49003e2ec40d682cf00f61e02002c0070032000c0048df70012) (ReplayFast.packedGroup 0 0x150052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24643 : (runProg 6 (evenMask 217) (s24643,get4 s24643 0) p24643).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1.H4 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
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
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2530 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2636 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6187 := (m.poolC false [10, 20] [60] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6291 := (m.poolC false [12, 54] [60] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6531 := (m.poolC false [23, 54] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6599 := (m.poolC false [30, 54] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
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
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h64 h75 h78 h84 h90 h93 h104 h107 h108 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u100 := (R u116 (R u108 (R u104 Z1861 104) 108) 116)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u119 := (R u120 (R u116 (R u104 Z2910 104) 116) 120)
  have u118 := (R u120 (R u116 (R u104 Z2916 104) 116) 120)
  have u128 := (R u120 (R u116 (R u104 Z2921 104) 116) 120)
  have u88 := (R u120 (R u116 (R u104 Z2923 104) 116) 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24643 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4842 u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z5657 u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2157 u44 44),(R Z6891 u28 28),(R Z2157 u44 44),(R Z2157 u44 44)⟩,Z3390⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z4980 u14 14) u78 78),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R Z1362 u28 28),(R Z5833 u117 117),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2403,(R Z7096 u88 88),Z2403,Z2403⟩,Z3645⟩,⟨⟨(R u65 Z421 65),(R (R Z5083 u84 84) u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6358 u88 88),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z7275 u75 75),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩,Z3868⟩,⟨⟨(R u71 Z751 71),(R (R Z5315 u90 90) u100 100),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1894,(R Z6752 u75 75),Z1894,Z1894⟩,⟨(R u121 Z3045 121),(R (R Z7747 u28 28) u119 119),(R u121 Z3045 121),(R u121 Z3045 121)⟩,(R (R Z4176 u84 84) u117 117)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z4908 u14 14) u78 78) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1051 93),Z5711,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u107 (R Z2241 u75 75) 107),Z6925,(R u107 (R Z2241 u75 75) 107),(R u107 (R Z2241 u75 75) 107)⟩,Z3469⟩,⟨⟨Z285,(R (R (R Z5001 u14 14) u78 78) u100 100),Z285,Z285⟩,⟨Z1426,(R Z5962 u75 75),Z1426,Z1426⟩,⟨Z2458,(R Z7131 u28 28),Z2458,Z2458⟩,Z3712⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5150 u84 84),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u65 Z1692 65),(R Z6502 u88 88),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2790 62),(R Z7436 u88 88),(R u62 Z2790 62),(R u62 Z2790 62)⟩,(R Z3903 u84 84)⟩,⟨⟨Z811,(R Z5372 u90 90),Z811,Z811⟩,⟨(R u104 Z1951 104),(R Z6783 u28 28),(R u104 Z1951 104),(R u104 Z1951 104)⟩,(R u116 (R u108 Z3117 108) 116),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4927 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1119,(R Z5748 u117 117),Z1119,Z1119⟩,⟨Z2313,(R Z6972 u28 28),Z2313,Z2313⟩,Z3522⟩,⟨⟨(R u71 Z321 71),(R (R Z5029 u14 14) u78 78),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u93 Z1490 93),Z6090,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2530,(R Z7188 u75 75),Z2530,Z2530⟩,Z3776⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z5193 u90 90),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1729,Z6642,Z1729,Z1729⟩,⟨(R u57 Z2944 57),(R Z7514 u88 88),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4055 u14 14) u78 78)⟩,⟨⟨Z864,(R Z5403 u90 90),Z864,Z864⟩,⟨(R u7 Z1997 7),Z6812,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R Z3235 u64 64),Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4947 u14 14) u78 78) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1235,(R Z5779 u117 117),Z1235,Z1235⟩,⟨(R Z2347 u125 125),(R (R Z7052 u75 75) u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3570⟩,⟨⟨(R u7 Z339 7),(R (R Z5049 u14 14) u78 78),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u93 Z1581 93),(R (R Z6194 u28 28) u75 75),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2596,(R Z7230 u75 75),Z2596,Z2596⟩,Z3823⟩,⟨⟨Z705,Z5272,Z705,Z705⟩,⟨Z1765,Z6728,Z1765,Z1765⟩,⟨Z2965,(R Z7594 u28 28),Z2965,Z2965⟩,(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5501,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2100 57),(R (R Z6847 u28 28) u119 119),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3339,(R (R Z4741 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4857,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z969,(R (R Z5668 u100 100) u117 117),Z969,Z969⟩,⟨(R Z2162 u44 44),Z6895,(R Z2162 u44 44),(R Z2162 u44 44)⟩,Z3422⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4986 u14 14) u78 78),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1366 u28 28),Z5841,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 Z2428 107),Z7101,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3656⟩,⟨⟨(R Z436 u75 75),(R Z5100 u84 84),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1633,Z6402,Z1633,Z1633⟩,⟨(R u116 (R (R Z2716 u84 84) u100 100) 116),Z7398,(R u116 (R (R Z2716 u84 84) u100 100) 116),(R u116 (R (R Z2716 u84 84) u100 100) 116)⟩,Z3876⟩,⟨⟨(R Z779 u14 14),(R (R Z5352 u90 90) u100 100),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1919,(R Z6757 u75 75),Z1919,Z1919⟩,(R u121 Z3055 121),Z4214⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4913 u14 14) u78 78) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1076,Z5716,Z1076,Z1076⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6935 u88 88),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3489⟩,⟨⟨(R Z295 u78 78),(R (R Z5006 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5978,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R (R Z2480 u40 40) u44 44) u64 64),Z7146,(R (R (R Z2480 u40 40) u44 44) u64 64),(R (R (R Z2480 u40 40) u44 44) u64 64)⟩,Z3735⟩,⟨⟨Z496,(R Z5165 u84 84),Z496,Z496⟩,⟨(R u65 Z1700 65),(R (R Z6530 u88 88) u119 119),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2842,(R Z7446 u28 28),Z2842,Z2842⟩,(R (R Z3975 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R Z5377 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,Z6787,Z1959,Z1959⟩,(R u62 Z3181 62),(R Z4470 u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4932 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1127 u118 118),Z5762,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2320,(R Z6985 u88 88),Z2320,Z2320⟩,Z3530⟩,⟨⟨(R u71 Z326 71),(R (R Z5034 u14 14) u78 78),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R u93 Z1498 93) u125 125),Z6118,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u121 Z2547 121),(R Z7194 u75 75),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3783⟩,⟨⟨(R u108 Z587 108),(R Z5203 u90 90),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1743,(R Z6706 u119 119),Z1743,Z1743⟩,⟨(R u57 Z2948 57),(R Z7523 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4061 u14 14) u78 78)⟩,⟨⟨Z875,(R (R Z5408 u90 90) u117 117),Z875,Z875⟩,⟨(R u71 Z2016 71),Z6823,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R Z3261 u119 119) u125 125) u128 128),Z4654⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4953 u14 14) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5785 u117 117),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u62 Z2356 62),Z7069,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3579⟩,⟨⟨(R u71 Z362 71),(R (R Z5056 u14 14) u78 78),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1588,(R (R Z6230 u75 75) u119 119),Z1588,Z1588⟩,⟨Z2630,(R (R (R Z7247 u75 75) u88 88) u119 119),Z2630,Z2630⟩,Z3833⟩,⟨⟨(R u7 Z714 7),Z5285,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1788,Z6734,Z1788,Z1788⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7620,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,(R (R Z4102 u14 14) u78 78)⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5508,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z6856,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3353,(R (R Z4746 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4887,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z982,(R (R Z5694 u100 100) u117 117),Z982,Z982⟩,⟨(R u108 Z2177 108),(R Z6903 u75 75),(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3428⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1378,Z5852,Z1378,Z1378⟩,⟨(R u107 Z2438 107),Z7110,(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3665⟩,⟨⟨Z460,(R (R Z5132 u84 84) u100 100),Z460,Z460⟩,⟨(R (R Z1656 u88 88) u128 128),(R Z6411 u28 28),(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2741,Z7404,Z2741,Z2741⟩,Z3880⟩,⟨⟨Z801,(R (R Z5362 u90 90) u100 100),Z801,Z801⟩,⟨(R Z1923 u117 117),Z6764,(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u121 Z3059 121),Z4246⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1088,Z5730,Z1088,Z1088⟩,⟨(R u108 Z2284 108),Z6946,(R u108 Z2284 108),(R u108 Z2284 108)⟩,Z3505⟩,⟨⟨(R u7 Z304 7),(R (R Z5011 u14 14) u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1474 93),Z6006,(R u93 Z1474 93),(R u93 Z1474 93)⟩,⟨(R u104 Z2489 104),Z7155,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3756⟩,⟨⟨(R Z517 u43 43),(R (R Z5174 u84 84) u117 117),(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1706,(R Z6558 u28 28),Z1706,Z1706⟩,⟨(R u57 Z2935 57),Z7465,(R u57 Z2935 57),(R u57 Z2935 57)⟩,Z4026⟩,⟨⟨(R u65 Z840 65),(R Z5390 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1968,(R Z6796 u28 28),Z1968,Z1968⟩,(R u126 Z3206 126),Z4524⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4937 u14 14) u78 78) u90 90),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1172 71),Z5768,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2330,Z7009,Z2330,Z2330⟩,Z3546⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u126 Z1541 126),Z6138,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2570,(R (R Z7204 u75 75) u88 88),Z2570,Z2570⟩,Z3803⟩,⟨⟨(R u108 Z592 108),Z5258,(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1756,Z6716,Z1756,Z1756⟩,⟨(R u121 Z2953 121),(R Z7568 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R (R Z4074 u14 14) u78 78) u100 100)⟩,⟨⟨Z881,(R Z5460 u117 117),Z881,Z881⟩,⟨(R u120 (R u104 Z2064 104) 120),(R Z6832 u88 88),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,Z3322,Z4691⟩⟩,⟨⟨⟨Z157,(R (R Z4958 u14 14) u78 78),Z157,Z157⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5819 u117 117),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u126 Z2377 126),Z7075,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3613⟩,⟨⟨(R u104 (R u71 Z369 71) 104),(R Z5068 u84 84),(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R u93 Z1592 93),(R Z6309 u28 28),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2638 u52 52),(R (R Z7254 u28 28) u75 75),(R Z2638 u52 52),(R Z2638 u52 52)⟩,Z3858⟩,⟨⟨(R u7 Z722 7),Z5292,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1814 u100 100),Z6740,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z3018,(R (R Z7688 u28 28) u88 88),Z3018,Z3018⟩,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨Z932,Z5609,Z932,Z932⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6873 u119 119),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3372,(R (R Z4752 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4900 u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R Z5704 u100 100) u117 117),Z1023,Z1023⟩,⟨(R u108 (R u107 Z2220 107) 108),(R Z6909 u75 75),(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,Z3441⟩,⟨⟨Z247,(R (R (R Z4996 u14 14) u78 78) u100 100),Z247,Z247⟩,⟨(R Z1390 u75 75),(R Z5871 u117 117),(R Z1390 u75 75),(R Z1390 u75 75)⟩,⟨(R u107 Z2444 107),(R Z7122 u88 88),(R u107 Z2444 107),(R u107 Z2444 107)⟩,Z3677⟩,⟨⟨Z470,(R Z5140 u84 84),Z470,Z470⟩,⟨(R u1 Z1666 1),Z6438,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 Z2777 62),Z7415,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3884⟩,⟨⟨(R Z807 u78 78),(R Z5367 u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R Z1946 u40 40),Z6779,(R Z1946 u40 40),(R Z1946 u40 40)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4922 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1101 u30 30),(R Z5739 u117 117),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2300,(R Z6961 u28 28),Z2300,Z2300⟩,Z3515⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z5016 u14 14) u78 78),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u93 Z1479 93),Z6050,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2507,(R Z7173 u75 75),Z2507,Z2507⟩,Z3762⟩,⟨⟨Z547,(R Z5182 u84 84),Z547,Z547⟩,⟨Z1717,Z6606,Z1717,Z1717⟩,⟨(R u57 Z2940 57),Z7493,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4046⟩,⟨⟨(R u65 Z849 65),(R Z5397 u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1992 7),(R Z6807 u88 88),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3231,Z4562⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1203 u23 23),Z5774,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R Z2342 u125 125),(R Z7045 u75 75),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3564⟩,⟨⟨Z334,(R (R (R Z5043 u14 14) u78 78) u117 117),Z334,Z334⟩,⟨(R (R Z1574 u23 23) u29 29),(R Z6182 u75 75),(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,⟨Z2585,(R (R Z7217 u28 28) u75 75),Z2585,Z2585⟩,Z3809⟩,⟨⟨(R Z625 u29 29),Z5267,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1760 u100 100),(R Z6721 u28 28),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u121 Z2961 121),(R Z7588 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z888,Z5481,Z888,Z888⟩,⟨(R u104 (R Z2078 u100 100) 104),(R Z6840 u28 28),(R u104 (R Z2078 u100 100) 104),(R u104 (R Z2078 u100 100) 104)⟩,Z3328,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z163,(R (R (R Z4962 u14 14) u78 78) u117 117),Z163,Z163⟩,⟨Z1341,Z5826,Z1341,Z1341⟩,⟨(R u126 Z2388 126),(R Z7085 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3620⟩,⟨⟨(R u1 Z395 1),(R (R Z5073 u84 84) u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1598,Z6322,Z1598,Z1598⟩,⟨(R u116 Z2649 116),(R Z7262 u75 75),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3862⟩,⟨⟨(R u71 Z739 71),Z5301,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R Z1844 u40 40) u44 44) u52 52),(R Z6747 u119 119),(R (R (R Z1844 u40 40) u44 44) u52 52),(R (R (R Z1844 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z3029 57),(R Z7706 u88 88),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4131 u84 84)⟩,⟨⟨(R Z943 u23 23),Z5616,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨Z2141,Z6887,Z2141,Z2141⟩,Z3384,Z4831⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4843 u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z966 u84 84),(R (R Z5659 u100 100) u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2159 u44 44),Z6892,(R Z2159 u44 44),(R Z2159 u44 44)⟩,Z3412⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R (R Z4981 u14 14) u78 78),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1363 u28 28),(R Z5834 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2404,(R Z7097 u28 28),Z2404,Z2404⟩,Z3647⟩,⟨⟨(R u65 Z422 65),(R (R Z5086 u84 84) u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z6362 u28 28),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2694 116),(R Z7322 u28 28),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3873⟩,⟨⟨Z758,(R (R Z5340 u90 90) u100 100),Z758,Z758⟩,⟨Z1897,(R (R Z6753 u75 75) u88 88),Z1897,Z1897⟩,⟨(R u121 Z3046 121),(R Z7748 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1054 93),Z5712,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6926,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3470⟩,⟨⟨Z289,(R (R Z5002 u14 14) u78 78),Z289,Z289⟩,⟨Z1427,Z5966,Z1427,Z1427⟩,⟨(R (R (R Z2475 u40 40) u44 44) u64 64),(R Z7134 u28 28),(R (R (R Z2475 u40 40) u44 44) u64 64),(R (R (R Z2475 u40 40) u44 44) u64 64)⟩,Z3713⟩,⟨⟨(R Z490 u90 90),(R Z5151 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1694 65),(R Z6506 u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2792 62),(R Z7437 u88 88),(R u62 Z2792 62),(R u62 Z2792 62)⟩,Z3931⟩,⟨⟨(R u1 Z814 1),(R Z5374 u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u104 Z1952 104),Z6784,(R u104 Z1952 104),(R u104 Z1952 104)⟩,(R u62 (R u57 Z3125 57) 62),Z4339⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4929 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R Z1124 u88 88) u118 118),(R Z5749 u117 117),(R (R Z1124 u88 88) u118 118),(R (R Z1124 u88 88) u118 118)⟩,⟨Z2316,Z6976,Z2316,Z2316⟩,Z3524⟩,⟨⟨(R u71 Z322 71),(R (R Z5030 u14 14) u78 78),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z6102 u75 75),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R u121 Z2535 121),(R (R Z7191 u75 75) u88 88),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3778⟩,⟨⟨(R (R Z571 u28 28) u44 44),(R (R Z5196 u90 90) u100 100),(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1734,(R Z6650 u119 119),Z1734,Z1734⟩,⟨(R u57 Z2945 57),(R Z7515 u88 88),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z866,(R (R Z5404 u90 90) u117 117),Z866,Z866⟩,⟨(R u104 (R u71 Z2007 71) 104),(R Z6818 u88 88),(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,(R (R (R Z3258 u119 119) u125 125) u128 128),Z4627⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u57 Z1239 57),Z5781,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2348,Z7055,Z2348,Z2348⟩,Z3572⟩,⟨⟨(R u7 Z340 7),(R (R Z5050 u14 14) u78 78),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1582 93),(R Z6202 u75 75),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u116 Z2602 116),(R (R (R Z7238 u28 28) u75 75) u88 88),(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z3824⟩,⟨⟨(R u7 Z707 7),(R Z5273 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1768,(R Z6730 u119 119),Z1768,Z1768⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z7596 u28 28) u119 119),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,(R (R Z4095 u14 14) u78 78)⟩,⟨⟨(R Z913 u84 84),Z5502,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2102 57),Z6848,(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3341,(R (R Z4743 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4863,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z971,(R Z5670 u100 100),Z971,Z971⟩,⟨(R u108 Z2164 108),Z6898,(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3424⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1368,Z5842,Z1368,Z1368⟩,⟨Z2429,Z7104,Z2429,Z2429⟩,Z3658⟩,⟨⟨Z440,(R Z5117 u84 84),Z440,Z440⟩,⟨Z1635,(R Z6406 u88 88),Z1635,Z1635⟩,⟨Z2722,(R Z7400 u88 88),Z2722,Z2722⟩,Z3877⟩,⟨⟨(R Z780 u14 14),(R (R Z5355 u90 90) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R Z1920 u117 117),(R Z6758 u75 75),(R Z1920 u117 117),(R Z1920 u117 117)⟩,(R u121 (R u107 Z3056 107) 121),Z4230⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4914 u14 14) u78 78) u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1077,Z5725,Z1077,Z1077⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6936 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3498⟩,⟨⟨Z296,(R (R Z5007 u14 14) u78 78),Z296,Z296⟩,⟨(R (R Z1444 u84 84) u90 90),(R Z5986 u88 88),(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u104 Z2482 104),Z7149,(R u104 Z2482 104),(R u104 Z2482 104)⟩,Z3737⟩,⟨⟨Z499,(R (R Z5168 u84 84) u117 117),Z499,Z499⟩,⟨(R u65 Z1701 65),(R (R Z6531 u88 88) u119 119),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2848 u23 23) u56 56),(R Z7447 u28 28),(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,Z4010⟩,⟨⟨(R u1 Z825 1),(R (R Z5378 u90 90) u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u104 Z1961 104),Z6790,(R u104 Z1961 104),(R u104 Z1961 104)⟩,(R u62 Z3191 62),(R Z4490 u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1128 u88 88) u118 118),Z5763,(R (R Z1128 u88 88) u118 118),(R (R Z1128 u88 88) u118 118)⟩,⟨Z2322,(R Z6993 u28 28),Z2322,Z2322⟩,Z3531⟩,⟨⟨(R u71 Z327 71),(R (R Z5035 u14 14) u78 78),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z6126 u88 88),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u121 Z2548 121),(R Z7195 u75 75),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3786⟩,⟨⟨(R u108 Z588 108),(R (R Z5204 u90 90) u117 117),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1744,Z6713,Z1744,Z1744⟩,⟨(R u121 Z2949 121),(R Z7524 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨Z877,(R (R Z5413 u90 90) u117 117),Z877,Z877⟩,⟨(R u71 Z2018 71),(R (R Z6829 u28 28) u88 88),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3317,Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4954 u14 14) u78 78) u100 100),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u121 Z1276 121),Z5788,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2360 62),Z7070,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3606⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z5057 u84 84) u90 90),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1589,(R Z6291 u119 119),Z1589,Z1589⟩,⟨Z2632,(R (R Z7249 u28 28) u75 75),Z2632,Z2632⟩,Z3835⟩,⟨⟨(R u7 Z716 7),Z5286,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),Z6735,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7622 u119 119),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨Z917,(R Z5593 u100 100),Z917,Z917⟩,⟨(R u121 Z2117 121),Z6857,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3355,(R (R (R Z4747 u14 14) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4888,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5696 u100 100),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z2187,(R Z6904 u75 75),Z2187,Z2187⟩,Z3430⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1385,(R Z5858 u117 117),Z1385,Z1385⟩,⟨(R u107 Z2439 107),(R (R Z7118 u28 28) u88 88),(R u107 Z2439 107),(R u107 Z2439 107)⟩,Z3668⟩,⟨⟨(R Z461 u14 14),(R (R (R Z5134 u84 84) u100 100) u117 117),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R (R Z1658 u88 88) u128 128),Z6418,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨Z2743,Z7408,Z2743,Z2743⟩,Z3881⟩,⟨⟨Z803,(R Z5363 u90 90),Z803,Z803⟩,⟨Z1924,(R Z6768 u88 88),Z1924,Z1924⟩,(R u121 (R u107 Z3060 107) 121),Z4248⟩⟩,⟨⟨⟨Z35,(R (R (R Z4919 u14 14) u78 78) u84 84),Z35,Z35⟩,⟨Z1089,Z5732,Z1089,Z1089⟩,⟨(R u108 Z2287 108),(R Z6948 u88 88),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3506⟩,⟨⟨(R u7 Z306 7),(R (R Z5013 u14 14) u78 78),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u93 Z1475 93),Z6018,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z7157 u119 119),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,Z3757⟩,⟨⟨(R Z518 u43 43),(R Z5176 u84 84),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1712,(R (R Z6566 u28 28) u119 119),Z1712,Z1712⟩,⟨(R u57 Z2936 57),(R Z7467 u119 119),(R u57 Z2936 57),(R u57 Z2936 57)⟩,Z4030⟩,⟨⟨(R u65 Z843 65),(R Z5391 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1975 u118 118),Z6798,(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3209 126),Z4528⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1177 u88 88) u119 119),Z5769,(R (R Z1177 u88 88) u119 119),(R (R Z1177 u88 88) u119 119)⟩,⟨Z2332,(R Z7040 u75 75),Z2332,Z2332⟩,Z3547⟩,⟨⟨(R u71 Z331 71),(R (R Z5040 u14 14) u78 78),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1553,Z6139,Z1553,Z1553⟩,⟨(R Z2581 u52 52),(R (R Z7205 u28 28) u75 75),(R Z2581 u52 52),(R Z2581 u52 52)⟩,Z3805⟩,⟨⟨(R Z593 u75 75),Z5262,(R Z593 u75 75),(R Z593 u75 75)⟩,⟨Z1757,Z6718,Z1757,Z1757⟩,⟨(R u121 Z2955 121),(R (R Z7578 u28 28) u88 88),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4075 u14 14) u78 78) u100 100)⟩,⟨⟨Z882,Z5468,Z882,Z882⟩,⟨(R u120 (R u104 Z2070 104) 120),(R Z6833 u88 88),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,Z3323,(R Z4719 u117 117)⟩⟩,⟨⟨⟨Z160,(R (R Z4959 u14 14) u78 78),Z160,Z160⟩,⟨(R (R Z1310 u28 28) u30 30),Z5821,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R u126 Z2380 126),Z7076,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3615⟩,⟨⟨Z387,(R (R Z5069 u84 84) u117 117),Z387,Z387⟩,⟨(R u93 Z1594 93),(R Z6310 u28 28),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R u116 Z2642 116),(R (R (R Z7256 u28 28) u75 75) u119 119),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3859⟩,⟨⟨(R u7 Z723 7),Z5296,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1822,Z6741,Z1822,Z1822⟩,⟨(R u57 Z3019 57),(R (R Z7689 u28 28) u88 88),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R Z938 u23 23),Z5610,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u121 Z2126 121),(R Z6884 u75 75),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3373,Z4803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z5707 u100 100),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u108 (R u107 Z2221 107) 108),(R Z6911 u75 75),(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,Z3443⟩,⟨⟨(R Z268 u14 14),(R (R (R Z4997 u14 14) u78 78) u100 100),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1391 u75 75),Z5923,(R Z1391 u75 75),(R Z1391 u75 75)⟩,⟨(R u107 Z2446 107),(R (R Z7127 u88 88) u119 119),(R u107 Z2446 107),(R u107 Z2446 107)⟩,Z3703⟩,⟨⟨Z481,(R Z5142 u84 84),Z481,Z481⟩,⟨(R u1 Z1668 1),(R Z6446 u119 119),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u62 Z2780 62),Z7416,(R u62 Z2780 62),(R u62 Z2780 62)⟩,Z3885⟩,⟨⟨(R Z808 u78 78),(R Z5368 u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R Z1948 u40 40),Z6780,(R Z1948 u40 40),(R Z1948 u40 40)⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4286 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4924 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1102 u30 30),Z5741,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2304,Z6963,Z2304,Z2304⟩,Z3517⟩,⟨⟨(R u71 Z318 71),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u93 Z1481 93),(R Z6058 u88 88),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u57 Z2509 57),(R Z7180 u75 75),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3763⟩,⟨⟨Z548,(R (R Z5188 u84 84) u117 117),Z548,Z548⟩,⟨Z1723,Z6618,Z1723,Z1723⟩,⟨(R u57 Z2941 57),Z7494,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R (R Z4050 u14 14) u78 78) u84 84)⟩,⟨⟨(R u65 Z851 65),(R Z5398 u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1993 7),(R Z6808 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z3232 u64 64),Z4566⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5775 u117 117),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R Z2344 u125 125),(R Z7046 u75 75),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3566⟩,⟨⟨(R u7 Z335 7),(R (R Z5045 u14 14) u78 78),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1577 u23 23) u29 29),(R Z6187 u75 75),(R (R Z1577 u23 23) u29 29),(R (R Z1577 u23 23) u29 29)⟩,⟨(R Z2586 u52 52),(R Z7219 u75 75),(R Z2586 u52 52),(R Z2586 u52 52)⟩,Z3818⟩,⟨⟨(R u93 Z641 93),Z5269,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1761 u100 100),Z6723,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u121 Z2962 121),(R Z7589 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z897,Z5492,Z897,Z897⟩,⟨Z2083,(R Z6841 u28 28),Z2083,Z2083⟩,Z3331,(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z4964 u14 14) u78 78),Z164,Z164⟩,⟨Z1353,Z5827,Z1353,Z1353⟩,⟨(R u126 Z2391 126),Z7087,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3633⟩,⟨⟨(R u1 Z396 1),(R (R Z5077 u84 84) u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1604,Z6338,Z1604,Z1604⟩,⟨Z2655,(R Z7265 u75 75),Z2655,Z2655⟩,Z3863⟩,⟨⟨(R u71 Z740 71),Z5302,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1871,(R Z6748 u75 75),Z1871,Z1871⟩,⟨(R u57 Z3031 57),(R Z7709 u88 88),(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R Z4150 u84 84)⟩,⟨⟨Z954,Z5638,Z954,Z954⟩,⟨Z2143,Z6888,Z2143,Z2143⟩,Z3385,(R Z4838 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4848 u100 100),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z967 u84 84),(R Z5661 u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2160 u44 44),Z6893,(R Z2160 u44 44),(R Z2160 u44 44)⟩,Z3413⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R (R Z4984 u14 14) u78 78),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R Z1364 u28 28),Z5837,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,Z7099,Z2409,Z2409⟩,Z3649⟩,⟨⟨(R u65 Z430 65),(R (R Z5087 u84 84) u90 90),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z6363 u28 28),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7356 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3874⟩,⟨⟨Z777,(R Z5342 u90 90),Z777,Z777⟩,⟨Z1899,(R (R Z6754 u28 28) u75 75),Z1899,Z1899⟩,⟨(R u121 (R u107 Z3047 107) 121),(R (R Z7753 u28 28) u119 119),(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4910 u14 14) u78 78) u84 84),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1060 93),(R Z5713 u117 117),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6932,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3471⟩,⟨⟨Z292,(R (R Z5004 u14 14) u78 78),Z292,Z292⟩,⟨Z1430,Z5970,Z1430,Z1430⟩,⟨(R (R Z2477 u44 44) u64 64),(R (R Z7136 u28 28) u119 119),(R (R Z2477 u44 44) u64 64),(R (R Z2477 u44 44) u64 64)⟩,Z3715⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5153 u84 84) u117 117),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1695 65),(R Z6510 u88 88),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2836,(R Z7444 u28 28),Z2836,Z2836⟩,Z3935⟩,⟨⟨(R u1 Z817 1),(R Z5375 u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u104 Z1954 104),Z6785,(R u104 Z1954 104),(R u104 Z1954 104)⟩,(R u62 (R u57 Z3129 57) 62),Z4347⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4930 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z1125 u88 88) u118 118),Z5752,(R (R Z1125 u88 88) u118 118),(R (R Z1125 u88 88) u118 118)⟩,⟨Z2318,(R (R Z6982 u28 28) u88 88),Z2318,Z2318⟩,Z3525⟩,⟨⟨(R u71 Z324 71),(R (R Z5031 u14 14) u78 78),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R u93 Z1496 93) u125 125),Z6110,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u121 Z2541 121),(R (R Z7192 u28 28) u75 75),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3780⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5197 u90 90),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1735,Z6662,Z1735,Z1735⟩,⟨(R u57 Z2946 57),(R Z7516 u88 88),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z869,(R Z5406 u90 90),Z869,Z869⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z6819 u28 28),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,(R (R (R Z3259 u119 119) u125 125) u128 128),(R Z4635 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z4950 u14 14) u78 78) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u57 Z1244 57),Z5782,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u62 Z2351 62),Z7060,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3574⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5052 u14 14) u78 78) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1583 93),(R Z6206 u75 75),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2611 u118 118),(R (R Z7240 u75 75) u88 88),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3825⟩,⟨⟨(R u7 Z710 7),Z5275,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1771,(R Z6731 u75 75),Z1771,Z1771⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7606,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,(R (R Z4098 u14 14) u78 78)⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5504 u117 117),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2105 u43 43),Z6850,(R Z2105 u43 43),(R Z2105 u43 43)⟩,Z3351,(R (R Z4744 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4867,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z973,(R Z5685 u100 100),Z973,Z973⟩,⟨(R u108 Z2173 108),(R Z6900 u119 119),(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3425⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4989 u14 14) u78 78),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1369,Z5845,Z1369,Z1369⟩,⟨Z2430,(R Z7107 u88 88),Z2430,Z2430⟩,Z3661⟩,⟨⟨Z450,(R (R Z5127 u84 84) u100 100),Z450,Z450⟩,⟨Z1638,(R Z6409 u28 28),Z1638,Z1638⟩,⟨Z2735,(R Z7401 u28 28),Z2735,Z2735⟩,Z3878⟩,⟨⟨Z783,(R (R Z5357 u90 90) u100 100),Z783,Z783⟩,⟨(R Z1921 u117 117),(R Z6761 u75 75),(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R u121 Z3057 121),Z4231⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z4915 u14 14) u78 78) u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1079,Z5726,Z1079,Z1079⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6939,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3501⟩,⟨⟨(R Z297 u78 78),(R (R (R Z5008 u14 14) u78 78) u117 117),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R Z1445 u84 84),(R Z5990 u28 28),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u108 (R u104 Z2485 104) 108),(R Z7151 u119 119),(R u108 (R u104 Z2485 104) 108),(R u108 (R u104 Z2485 104) 108)⟩,Z3738⟩,⟨⟨Z514,(R Z5170 u84 84),Z514,Z514⟩,⟨(R u65 Z1703 65),(R Z6538 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2849 u23 23) u56 56),(R Z7450 u28 28),(R (R Z2849 u23 23) u56 56),(R (R Z2849 u23 23) u56 56)⟩,Z4018⟩,⟨⟨(R u1 Z827 1),(R Z5380 u90 90),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u104 Z1963 104),(R Z6792 u119 119),(R u104 Z1963 104),(R u104 Z1963 104)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R Z4498 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4935 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1167 71),Z5766,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2323,(R Z6994 u28 28),Z2323,Z2323⟩,Z3534⟩,⟨⟨(R u71 Z328 71),(R (R Z5036 u14 14) u78 78),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z6130 u28 28),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R Z2556 u117 117),(R Z7199 u75 75),(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3789⟩,⟨⟨(R u108 Z590 108),(R Z5206 u90 90),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1746,(R Z6714 u75 75),Z1746,Z1746⟩,⟨(R u121 Z2951 121),(R Z7525 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨Z878,(R (R Z5414 u90 90) u117 117),Z878,Z878⟩,⟨(R u71 Z2021 71),(R Z6830 u88 88),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3319,Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4955 u14 14) u78 78),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u121 Z1277 121),Z5817,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u62 Z2362 62),(R Z7072 u28 28),(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3610⟩,⟨⟨(R u71 Z365 71),(R (R Z5061 u84 84) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u93 Z1590 93),Z6298,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2635 u52 52),(R (R Z7250 u28 28) u75 75),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3850⟩,⟨⟨(R u7 Z719 7),(R Z5288 u117 117),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),(R Z6737 u88 88),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R (R Z7633 u28 28) u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R (R (R Z4105 u14 14) u78 78) u117 117)⟩,⟨⟨Z919,(R (R Z5594 u100 100) u117 117),Z919,Z919⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6860,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3357,(R (R Z4749 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4892,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5697 u100 100),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R (R Z6906 u75 75) u88 88),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,Z3434⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1388 u75 75),(R Z5859 u117 117),(R Z1388 u75 75),(R Z1388 u75 75)⟩,⟨(R u107 Z2440 107),(R Z7120 u88 88),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3672⟩,⟨⟨(R Z462 u14 14),(R (R Z5136 u84 84) u100 100),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1659,Z6422,Z1659,Z1659⟩,⟨Z2744,(R Z7412 u88 88),Z2744,Z2744⟩,Z3882⟩,⟨⟨Z804,(R Z5365 u90 90),Z804,Z804⟩,⟨Z1931,(R Z6769 u28 28),Z1931,Z1931⟩,Z3071,(R (R Z4266 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4920 u14 14) u78 78) u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1097 u30 30),Z5736,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u108 (R Z2294 u100 100) 108),(R Z6949 u28 28),(R u108 (R Z2294 u100 100) 108),(R u108 (R Z2294 u100 100) 108)⟩,Z3509⟩,⟨⟨(R u7 Z308 7),(R (R Z5014 u14 14) u78 78),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u93 Z1476 93),(R Z6026 u119 119),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R u104 Z2495 104),Z7160,(R u104 Z2495 104),(R u104 Z2495 104)⟩,Z3759⟩,⟨⟨(R Z519 u43 43),(R Z5178 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1714,(R Z6599 u119 119),Z1714,Z1714⟩,⟨(R u57 Z2938 57),Z7468,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R Z4034 u117 117)⟩,⟨⟨(R u65 Z845 65),(R Z5395 u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1977,Z6799,Z1977,Z1977⟩,(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z4530⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1193,Z5772,Z1193,Z1193⟩,⟨Z2336,(R Z7041 u75 75),Z2336,Z2336⟩,Z3550⟩,⟨⟨(R u71 Z332 71),(R (R Z5041 u14 14) u78 78),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1560,(R Z6166 u119 119),Z1560,Z1560⟩,⟨(R Z2582 u52 52),(R Z7207 u75 75),(R Z2582 u52 52),(R Z2582 u52 52)⟩,Z3806⟩,⟨⟨Z599,(R Z5264 u117 117),Z599,Z599⟩,⟨Z1758,Z6719,Z1758,Z1758⟩,⟨(R u121 Z2956 121),(R Z7580 u88 88),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4078 u14 14) u78 78)⟩,⟨⟨Z884,(R Z5469 u117 117),Z884,Z884⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R Z6838 u88 88) u119 119),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,Z3325,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z161,(R (R Z4960 u14 14) u78 78),Z161,Z161⟩,⟨(R (R Z1311 u28 28) u30 30),Z5822,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u126 Z2382 126),Z7079,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3616⟩,⟨⟨(R u1 Z389 1),(R Z5071 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u93 Z1595 93),(R Z6311 u28 28),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R u116 Z2643 116),(R Z7257 u75 75),(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3860⟩,⟨⟨(R u7 Z725 7),Z5298,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1839 u40 40) u44 44) u52 52),Z6742,(R (R (R Z1839 u40 40) u44 44) u52 52),(R (R (R Z1839 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z3020 57),(R (R Z7690 u28 28) u88 88),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4119 u14 14) u78 78)⟩,⟨⟨(R Z940 u23 23),Z5612,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u121 Z2128 121),Z6885,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3375,Z4806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1046 u23 23),Z5709,(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨(R u108 (R u107 Z2223 107) 108),(R Z6914 u75 75),(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,Z3445⟩,⟨⟨(R Z269 u14 14),(R (R (R (R Z4998 u14 14) u78 78) u100 100) u117 117),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1392 u75 75),Z5954,(R Z1392 u75 75),(R Z1392 u75 75)⟩,⟨Z2451,(R Z7129 u28 28),Z2451,Z2451⟩,Z3708⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z5144 u84 84) u117 117),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),(R Z6454 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2781 62),(R Z7424 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3895⟩,⟨⟨Z809,(R (R Z5369 u90 90) u117 117),Z809,Z809⟩,⟨Z1949,Z6781,Z1949,Z1949⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z4925 u14 14) u78 78) u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1108,Z5742,Z1108,Z1108⟩,⟨Z2306,Z6964,Z2306,Z2306⟩,Z3519⟩,⟨⟨(R u71 Z319 71),(R (R Z5019 u14 14) u78 78),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1484 93),Z6070,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u57 Z2512 57),(R Z7181 u75 75),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3765⟩,⟨⟨Z551,(R (R Z5189 u84 84) u117 117),Z551,Z551⟩,⟨Z1724,(R Z6626 u119 119),Z1724,Z1724⟩,⟨(R u57 Z2942 57),(R Z7502 u28 28),(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R u65 Z853 65),(R Z5401 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1995 7),Z6810,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R Z3233 u64 64),Z4567⟩⟩,⟨⟨⟨Z87,(R (R (R Z4945 u14 14) u78 78) u90 90),Z87,Z87⟩,⟨(R (R Z1206 u23 23) u56 56),Z5777,(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R Z2345 u125 125),(R Z7047 u75 75),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3568⟩,⟨⟨(R u7 Z336 7),(R (R Z5046 u14 14) u78 78),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1579 u23 23) u29 29),(R (R Z6190 u75 75) u88 88),(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,⟨(R u116 Z2589 116),(R Z7220 u75 75),(R u116 Z2589 116),(R u116 Z2589 116)⟩,Z3820⟩,⟨⟨(R u93 Z644 93),Z5270,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1762 u100 100),Z6724,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u121 Z2963 121),(R Z7590 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4090 u14 14) u78 78)⟩,⟨⟨Z909,Z5494,Z909,Z909⟩,⟨(R u57 Z2089 57),(R Z6842 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3333,(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R Z4965 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1355,Z5830,Z1355,Z1355⟩,⟨(R Z2396 u78 78),Z7092,(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3642⟩,⟨⟨(R u1 Z398 1),(R (R Z5080 u84 84) u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,(R Z6346 u119 119),Z1606,Z1606⟩,⟨Z2659,(R Z7266 u75 75),Z2659,Z2659⟩,Z3864⟩,⟨⟨(R u71 Z745 71),(R Z5308 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1879,(R Z6749 u75 75),Z1879,Z1879⟩,⟨(R u57 Z3033 57),(R Z7735 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R Z4158 u84 84)⟩,⟨⟨Z956,(R Z5648 u117 117),Z956,Z956⟩,⟨Z2145,Z6889,Z2145,Z2145⟩,Z3386,(R Z4839 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4849,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z968 u84 84),(R Z5666 u100 100),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2161,Z6894,Z2161,Z2161⟩,Z3415⟩,⟨⟨Z194,(R (R Z4985 u14 14) u78 78),Z194,Z194⟩,⟨(R Z1365 u28 28),(R Z5839 u117 117),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2426 u43 43),Z7100,(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3651⟩,⟨⟨(R u65 Z431 65),(R Z5097 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6370,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u120 (R u116 Z2703 116) 120),Z7370,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩,Z3875⟩,⟨⟨Z778,(R Z5344 u90 90),Z778,Z778⟩,⟨Z1902,(R Z6756 u75 75),Z1902,Z1902⟩,(R u121 Z3048 121),(R Z4187 u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z4911 u14 14) u78 78) u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1072 u117 117),Z5715,(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u108 (R u107 Z2272 107) 108),Z6933,(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3472⟩,⟨⟨(R Z294 u78 78),(R (R Z5005 u14 14) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R Z1441 u84 84) u90 90),Z5974,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R (R (R Z2479 u40 40) u44 44) u64 64),Z7145,(R (R (R Z2479 u40 40) u44 44) u64 64),(R (R (R Z2479 u40 40) u44 44) u64 64)⟩,Z3733⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z5156 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1698 65),(R Z6522 u88 88),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2839,(R Z7445 u28 28),Z2839,Z2839⟩,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R u1 Z819 1),(R Z5376 u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1957,Z6786,Z1957,Z1957⟩,(R u62 (R u57 Z3130 57) 62),Z4364⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4931 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1126 u88 88) u118 118),Z5761,(R (R Z1126 u88 88) u118 118),(R (R Z1126 u88 88) u118 118)⟩,⟨Z2319,(R Z6984 u88 88),Z2319,Z2319⟩,Z3528⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R u93 Z1497 93) u125 125),Z6114,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u121 Z2542 121),(R Z7193 u75 75),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3782⟩,⟨⟨(R u108 Z585 108),(R Z5202 u90 90),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1736,(R Z6670 u119 119),Z1736,Z1736⟩,⟨(R u57 Z2947 57),(R Z7522 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨Z873,(R Z5407 u90 90),Z873,Z873⟩,⟨(R u104 (R u71 Z2012 71) 104),Z6822,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,(R (R Z3260 u125 125) u128 128),Z4651⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4951 u14 14) u78 78) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5784 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 Z2354 62),Z7065,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3575⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1586,(R Z6222 u75 75),Z1586,Z1586⟩,⟨Z2613,(R (R Z7241 u75 75) u88 88),Z2613,Z2613⟩,Z3830⟩,⟨⟨(R u7 Z713 7),Z5276,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1787 u43 43),Z6733,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7611 u119 119),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R Z915 u90 90),(R Z5505 u117 117),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6855 u119 119),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3352,(R (R Z4745 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4881,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z976,(R Z5686 u100 100),Z976,Z976⟩,⟨(R u108 Z2175 108),(R Z6902 u75 75),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3427⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4990 u14 14) u78 78),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,(R Z5849 u117 117),Z1372,Z1372⟩,⟨(R u107 Z2433 107),(R Z7108 u28 28),(R u107 Z2433 107),(R u107 Z2433 107)⟩,Z3663⟩,⟨⟨Z456,(R (R Z5128 u84 84) u100 100),Z456,Z456⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6410 u28 28),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨Z2740,Z7403,Z2740,Z2740⟩,Z3879⟩,⟨⟨Z794,(R (R (R Z5359 u90 90) u100 100) u117 117),Z794,Z794⟩,⟨(R Z1922 u117 117),(R (R Z6763 u75 75) u119 119),(R Z1922 u117 117),(R Z1922 u117 117)⟩,(R u121 (R u107 Z3058 107) 121),(R Z4239 u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z4916 u14 14) u78 78) u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1082,(R Z5728 u117 117),Z1082,Z1082⟩,⟨(R u108 Z2281 108),Z6940,(R u108 Z2281 108),(R u108 Z2281 108)⟩,Z3503⟩,⟨⟨(R Z298 u78 78),(R (R Z5010 u14 14) u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1446 u84 84) u90 90),Z5998,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u108 Z2487 108),Z7152,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3739⟩,⟨⟨(R Z515 u43 43),(R Z5171 u84 84),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1704 65),(R Z6546 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2850 u23 23) u56 56),Z7461,(R (R Z2850 u23 23) u56 56),(R (R Z2850 u23 23) u56 56)⟩,Z4022⟩,⟨⟨(R u1 Z828 1),(R Z5381 u90 90),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u104 Z1965 104),(R Z6795 u88 88),(R u104 Z1965 104),(R u104 Z1965 104)⟩,(R u126 Z3205 126),Z4514⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4936 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1169 71),Z5767,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2326,Z7002,Z2326,Z2326⟩,Z3545⟩,⟨⟨(R u71 Z329 71),(R (R Z5037 u14 14) u78 78),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z6131 u28 28),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨Z2560,(R Z7202 u75 75),Z2560,Z2560⟩,Z3801⟩,⟨⟨(R u108 Z591 108),(R Z5207 u90 90),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1755,Z6715,Z1755,Z1755⟩,⟨(R u121 Z2952 121),(R (R Z7530 u28 28) u119 119),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4071 u14 14) u78 78)⟩,⟨⟨Z879,Z5458,Z879,Z879⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z6831 u88 88),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,Z3321,Z4688⟩⟩,⟨⟨⟨Z141,(R (R Z4956 u14 14) u78 78),Z141,Z141⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5818,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u62 Z2365 62),Z7074,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3611⟩,⟨⟨(R u104 (R u71 Z367 71) 104),(R Z5062 u84 84),(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R u93 Z1591 93),(R Z6306 u88 88),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2636 u52 52),(R (R Z7251 u28 28) u75 75),(R Z2636 u52 52),(R Z2636 u52 52)⟩,Z3854⟩,⟨⟨(R u7 Z720 7),Z5291,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1802 107),(R Z6738 u28 28),(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7644 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨Z926,Z5602,Z926,Z926⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6863,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3359,(R (R Z4750 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4899 u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5703 u100 100) u117 117),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R u108 (R u107 Z2217 107) 108),(R (R Z6907 u28 28) u75 75),(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,Z3437⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1389,Z5862,Z1389,Z1389⟩,⟨Z2441,(R Z7121 u88 88),Z2441,Z2441⟩,Z3675⟩,⟨⟨(R Z466 u14 14),(R Z5138 u84 84),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u1 Z1663 1),Z6426,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2745,(R Z7413 u28 28),Z2745,Z2745⟩,Z3883⟩,⟨⟨(R Z806 u78 78),(R Z5366 u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R Z1945 u40 40),Z6773,(R Z1945 u40 40),(R Z1945 u40 40)⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4275 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z4921 u14 14) u78 78) u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1098 u30 30),Z5737,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2295,(R Z6960 u88 88),Z2295,Z2295⟩,Z3512⟩,⟨⟨(R u7 Z315 7),(R (R Z5015 u14 14) u78 78),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1478 93),Z6030,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z7162 u119 119),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,Z3760⟩,⟨⟨Z546,(R Z5181 u84 84),Z546,Z546⟩,⟨Z1715,Z6602,Z1715,Z1715⟩,⟨(R u57 Z2939 57),(R Z7491 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4042⟩,⟨⟨(R u65 Z847 65),(R Z5396 u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1990 7),Z6800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3211,Z4531⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1194,Z5773,Z1194,Z1194⟩,⟨Z2339,(R (R Z7043 u28 28) u75 75),Z2339,Z2339⟩,Z3563⟩,⟨⟨(R u71 Z333 71),(R (R Z5042 u14 14) u78 78),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1563,(R Z6174 u75 75),Z1563,Z1563⟩,⟨(R Z2584 u52 52),(R (R Z7216 u75 75) u88 88),(R Z2584 u52 52),(R Z2584 u52 52)⟩,Z3808⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z5266,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1759 u100 100),(R Z6720 u88 88),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u121 Z2957 121),(R Z7581 u88 88),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z887,Z5471,Z887,Z887⟩,⟨(R u120 (R u104 Z2076 104) 120),(R Z6839 u28 28),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,Z3326,(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R (R Z4961 u14 14) u78 78),Z162,Z162⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5824 u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u126 Z2386 126),(R Z7081 u119 119),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3619⟩,⟨⟨(R u1 Z392 1),(R Z5072 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1597,Z6318,Z1597,Z1597⟩,⟨(R u116 Z2647 116),(R Z7258 u75 75),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3861⟩,⟨⟨(R u71 Z733 71),(R Z5299 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z6745,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,⟨(R u57 Z3022 57),(R (R (R Z7696 u28 28) u88 88) u119 119),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z942 u23 23),Z5615,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨Z2136,Z6886,Z2136,Z2136⟩,Z3382,Z4828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4906 u14 14) u78 78) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R Z1049 u23 23) u29 29),Z5710,(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨(R u107 Z2226 107),(R (R Z6916 u75 75) u119 119),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3447⟩,⟨⟨Z270,(R (R (R Z5000 u14 14) u78 78) u100 100),Z270,Z270⟩,⟨(R Z1393 u75 75),Z5958,(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨Z2454,(R Z7130 u28 28),Z2454,Z2454⟩,Z3710⟩,⟨⟨(R Z488 u78 78),(R Z5146 u84 84),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u65 Z1689 65),(R (R Z6494 u28 28) u88 88),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 Z2789 62),Z7427,(R u62 Z2789 62),(R u62 Z2789 62)⟩,(R (R Z3899 u14 14) u78 78)⟩,⟨⟨(R Z810 u78 78),(R Z5371 u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R Z1950 u40 40),(R Z6782 u88 88),(R Z1950 u40 40),(R Z1950 u40 40)⟩,(R u116 (R u108 Z3105 108) 116),(R Z4308 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4926 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1110,Z5746,Z1110,Z1110⟩,⟨Z2310,Z6965,Z2310,Z2310⟩,Z3521⟩,⟨⟨(R u71 Z320 71),(R (R Z5020 u14 14) u78 78),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u93 Z1487 93),Z6074,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u57 Z2518 57),(R Z7185 u75 75),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3775⟩,⟨⟨Z557,(R Z5192 u84 84),Z557,Z557⟩,⟨Z1726,Z6630,Z1726,Z1726⟩,⟨(R u57 Z2943 57),(R (R Z7512 u28 28) u88 88),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4053 u14 14) u78 78)⟩,⟨⟨Z859,(R Z5402 u90 90),Z859,Z859⟩,⟨(R u7 Z1996 7),Z6811,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R Z3234 u64 64),(R Z4575 u117 117)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4946 u14 14) u78 78) u90 90),Z88,Z88⟩,⟨(R (R Z1207 u23 23) u56 56),Z5778,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R Z2346 u125 125),(R Z7050 u75 75),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3569⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5047 u14 14) u78 78) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1580 93),(R (R Z6191 u75 75) u88 88),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u116 Z2590 116),(R (R Z7228 u28 28) u75 75),(R u116 Z2590 116),(R u116 Z2590 116)⟩,Z3822⟩,⟨⟨(R Z647 u78 78),Z5271,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1764 u100 100),Z6725,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7591 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩,(R (R Z4091 u14 14) u78 78)⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5498,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R Z6845 u28 28),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3337,(R (R (R Z4739 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R (R Z4979 u14 14) u78 78) u100 100),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1358,Z5831,Z1358,Z1358⟩,⟨Z2401,Z7095,Z2401,Z2401⟩,Z3644⟩,⟨⟨(R u65 Z418 65),(R (R Z5081 u84 84) u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1614,Z6350,Z1614,Z1614⟩,⟨(R Z2665 u119 119),(R (R Z7271 u75 75) u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3866⟩,⟨⟨(R u71 Z746 71),(R Z5309 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1893,(R Z6750 u75 75),Z1893,Z1893⟩,⟨(R Z3043 u43 43),(R Z7741 u28 28),(R Z3043 u43 43),(R Z3043 u43 43)⟩,(R Z4162 u84 84)⟩,⟨⟨Z961,(R Z5649 u117 117),Z961,Z961⟩,⟨Z2154,(R Z6890 u88 88),Z2154,Z2154⟩,Z3388,(R Z4841 u100 100)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24643 ok24643)
