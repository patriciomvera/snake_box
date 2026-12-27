import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1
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
private def s43297 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3195163) (lf 891803996422455334) (lf 90117)) (node (lf 56628540203047) (lf 954875280517398604) (lf 56628540203047) (lf 56628540203047)) (node (lf 55531042054213) (lf 8412697182392592056374) (lf 55531042054213) (lf 55531042054213)) (node (lf 140202699612367) (lf 101165404733448) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 352267) (lf 3162443) (lf 828759099868315690) (lf 352267)) (node (lf 7449485359) (lf 8265042148516679974936) (lf 7449485359) (lf 7449485359)) (node (lf 14698520779) (lf 8412670172889455689804) (lf 14698520779) (lf 14698520779)) (node (lf 131407143526599) (lf 7231790286609372577804) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 10403111059) (lf 3375485) (lf 10403111059) (lf 10403111059)) (node (lf 100617327796375) (lf 1035953265466703912) (lf 100617327796375) (lf 100617327796375)) (node (lf 14027448521) (lf 1103492969312894996) (lf 14027448521) (lf 14027448521)) (node (lf 974931) (lf 747685509006147604) (lf 974931) (lf 974931))) (node (node (lf 1302559) (lf 900814488306286599) (lf 1302559) (lf 1302559)) (node (lf 140200686117039) (lf 125357211287616) (lf 140200686117039) (lf 140200686117039)) (node (lf 15101239449) (lf 1103496269726875696) (lf 15101239449) (lf 15101239449)) (node (lf 69826975227999) (lf 891800697216483350) (lf 69826975227999) (lf 69826975227999)))) (node (node (node (lf 1204359) (lf 3227943) (lf 891820489096872004) (lf 1204359)) (node (lf 1333091880732508196) (lf 1008926172627337306) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 125908377182341) (lf 9150503897146556252218) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345490641) (lf 122056528871432) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 918828891648401546) (lf 3473749) (lf 909831590682116158) (lf 918828891648401546)) (node (lf 16040583343) (lf 1026915279751708712) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082885) (lf 9150611997831264501844) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040878251) (lf 6272586616372495335436) (lf 16040878251) (lf 16040878251))) (node (node (lf 30238247673875) (lf 100064618266635) (lf 30238247673875) (lf 30238247673875)) (node (lf 136351858475160) (lf 8043600165833586163756) (lf 136351858475160) (lf 136351858475160)) (node (lf 1745107) (lf 134702523695130) (lf 1745107) (lf 1745107)) (node (lf 1859795) (lf 7231862348601457147924) (lf 1859795) (lf 1859795))) (node (node (lf 14966841503) (lf 13691347020) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 126457528238156) (lf 175926223028272) (lf 175926223028272)) (node (lf 122610245066955) (lf 1103490773510832196) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105599) (lf 909828289865531414) (lf 2105599) (lf 2105599)))) (node (node (node (lf 2483134469) (lf 3211569) (lf 7305703376888051138596) (lf 2483134469)) (node (lf 1417261) (lf 1116976278524985368) (lf 1417261) (lf 1417261)) (node (lf 13893181639) (lf 9371864829330008408128) (lf 13893181639) (lf 13893181639)) (node (lf 1892579) (lf 101166881308680) (lf 1892579) (lf 1892579))) (node (node (lf 1433739) (lf 3490145) (lf 8191246189211708604484) (lf 1433739)) (node (lf 106114751766673) (lf 864791188308672552) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465227) (lf 16443179016) (lf 5436465227) (lf 5436465227)) (node (lf 1648386740299874350) (lf 1071944681640542220) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 13745439023113) (lf 1026904286984699928) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015911276699) (lf 8412670155297269645356) (lf 105015911276699) (lf 105015911276699)) (node (lf 14295916693) (lf 134705073881182) (lf 14295916693) (lf 14295916693)) (node (lf 7986798647) (lf 828759098391920660) (lf 7986798647) (lf 7986798647))) (node (node (lf 2885984291) (lf 16644104312) (lf 2885984291) (lf 2885984291)) (node (lf 106115288670369) (lf 136354475212896) (lf 106115288670369) (lf 106115288670369)) (node (lf 6241820749) (lf 738667307118723080) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 882793498230161434) (lf 3326211) (lf 3326211)))) (node (node (node (lf 581639) (lf 3408193) (lf 7305703377987562766374) (lf 581639)) (node (lf 103915460059301) (lf 139648178307096) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512069) (lf 8043735289215570313288) (lf 13490512069) (lf 13490512069)) (node (lf 1099004218327990436) (lf 999906875724562440) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 10805715085) (lf 3309935) (lf 10805715085) (lf 10805715085)) (node (lf 34638307680295) (lf 981894675969933352) (lf 34638307680295) (lf 34638307680295)) (node (lf 16040714443) (lf 134702523580428) (lf 16040714443) (lf 16040714443)) (node (lf 140203773452463) (lf 882806691430170636) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 6107389979) (lf 116557292929064) (lf 6107389979) (lf 6107389979)) (node (lf 69823350956087) (lf 139650191573046) (lf 69823350956087) (lf 69823350956087)) (node (lf 16577716423) (lf 101166210834470) (lf 16577716423) (lf 16577716423)) (node (lf 2039993) (lf 7453376399873705295892) (lf 2039993) (lf 2039993))) (node (node (lf 10773096719422698307588) (lf 1035927978913873974) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13356277955) (lf 8265006136212335362102) (lf 13356277955) (lf 13356277955)) (node (lf 69825364451407) (lf 909808493555515400) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326221) (lf 891813891624452122) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 155659) (lf 3326235) (lf 882802294725836848) (lf 155659)) (node (lf 88859811120685952419553286) (lf 1026932871938015243) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681079912863791333380) (lf 9371954895824997842998) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9371954918371161129118) (lf 936833390257324040) (lf 9371954918371161129118) (lf 9371954918371161129118))) (node (node (lf 1400971) (lf 3342667) (lf 855785096081817648) (lf 1400971)) (node (lf 4228243495) (lf 8412634115505134338072) (lf 4228243495) (lf 4228243495)) (node (lf 1679437) (lf 8412724216084984234060) (lf 1679437) (lf 1679437)) (node (lf 135805189808295) (lf 8191020978444014092300) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161240211) (lf 3473789) (lf 14161240211) (lf 14161240211)) (node (lf 7010591510958326464662) (lf 102266124582956) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101206733) (lf 134700913049622) (lf 15101206733) (lf 15101206733)) (node (lf 1007667) (lf 855771900063236116) (lf 1007667) (lf 1007667))) (node (node (lf 4228112407) (lf 12214919222) (lf 4228112407) (lf 4228112407)) (node (lf 140200551866551) (lf 112163608428616) (lf 140200551866551) (lf 140200551866551)) (node (lf 1117015867118911640) (lf 134702926594110) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 14093884496544902398014) (lf 6493992586751244533782) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1335435) (lf 3408169) (lf 1071964474192019524) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1026943869671735392) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8412670170696942895236) (lf 9371927876426256826426) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 123709890896033) (lf 101166075904008) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 385041) (lf 3391835) (lf 891820490707484740) (lf 385041)) (node (lf 35737416622121) (lf 12482723880) (lf 35737416622121) (lf 35737416622121)) (node (lf 112713566560397) (lf 8486529214475047567450) (lf 112713566560397) (lf 112713566560397)) (node (lf 15973761194) (lf 7453178237092054122508) (lf 15973761194) (lf 15973761194))) (node (node (lf 10256632912558071889926) (lf 119855827861515) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 34638576050203) (lf 7379562415175108132908) (lf 34638576050203) (lf 34638576050203)) (node (lf 1794259) (lf 134701315784742) (lf 1794259) (lf 1794259)) (node (lf 991349) (lf 8781388850795878055956) (lf 991349) (lf 991349))) (node (node (lf 106113677861009) (lf 14630838362) (lf 106113677861009) (lf 106113677861009)) (node (lf 21475369008) (lf 123159530176596) (lf 21475369008) (lf 21475369008)) (node (lf 999920078253867162) (lf 1103512763743715396) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 17249018081) (lf 7305766419586253045782) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630814725) (lf 3408183) (lf 909828290805055524) (lf 4630814725)) (node (lf 59926403964941) (lf 9371720692151699734552) (lf 59926403964941) (lf 59926403964941)) (node (lf 15503843527) (lf 8486484164185122619456) (lf 15503843527) (lf 15503843527)) (node (lf 1859747) (lf 104465953177608) (lf 1859747) (lf 1859747))) (node (node (lf 1695879) (lf 3391845) (lf 8191291226307494019142) (lf 1695879)) (node (lf 864788446912544912) (lf 1116992771199516712) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 5302214727) (lf 134703730999304) (lf 5302214727) (lf 5302214727)) (node (lf 1958095) (lf 828753600296828940) (lf 1958095) (lf 1958095))) (node (node (lf 88520954929301) (lf 94567328481320) (lf 88520954929301) (lf 88520954929301)) (node (lf 855787295844221082) (lf 9150611975841031946284) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 9003002017000365523092) (lf 1103478676735262756) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 855785094202769428) (lf 17114783975) (lf 17114783975))) (node (node (lf 11476967587) (lf 17046683659) (lf 11476967587) (lf 11476967587)) (node (lf 7121298999747529801888) (lf 139653278580836) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 14832853205) (lf 101164465094664) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 6125057707475405668378) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209157) (lf 3547567) (lf 891813892429758502) (lf 40133852209157)) (node (lf 97318390243469) (lf 7527091320773662916632) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 8265123239698251857992) (lf 14027399365) (lf 14027399365)) (node (lf 65427854647335) (lf 936859778536783880) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 14027071633) (lf 3391859) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503578646) (lf 981896874993221672) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8781650092566125297862) (lf 1103492968776024076) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17248936145) (lf 7231979437793722482700) (lf 17248936145) (lf 17248936145))) (node (node (lf 120409073868947) (lf 123154362794024) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823216705583) (lf 116560715481146) (lf 69823216705583) (lf 69823216705583)) (node (lf 1108007568218308758) (lf 1103492970520854566) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 1007725) (lf 7674755343157132083220) (lf 1007725) (lf 1007725))) (node (node (lf 94569074278532) (lf 918836583665713163) (lf 94569074278532) (lf 94569074278532)) (node (lf 13624729795) (lf 8043681236124437119030) (lf 13624729795) (lf 13624729795)) (node (lf 12913288357382577569822) (lf 87970996731912) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260687) (lf 765702107344224292) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548883) (lf 3490077) (lf 107764488863812) (lf 548883)) (node (lf 1035923583015338118) (lf 1008922874092453972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 125907840311491) (lf 9372062982216054931510) (lf 125907840311491) (lf 125907840311491)) (node (lf 1585320401457348688) (lf 93469226123272) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 81000834017446539126980612) (lf 3178833) (lf 7305766433879904206896) (lf 81000834017446539126980612)) (node (lf 11879702695) (lf 9371900836136794882072) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 9371972922318135263308) (lf 42336231399437) (lf 42336231399437)) (node (lf 1892553) (lf 6272568601973985820684) (lf 1892553) (lf 1892553))) (node (node (lf 5704458261) (lf 3383707) (lf 5704458261) (lf 5704458261)) (node (lf 9076653869361651826838) (lf 116559775957036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 123709085524113) (lf 134702523662358) (lf 123709085524113) (lf 123709085524113)) (node (lf 111830139851395718072385586) (lf 936836693356052500) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10805829783) (lf 12482723851) (lf 10805829783) (lf 10805829783)) (node (lf 140200551833759) (lf 125357748158536) (lf 140200551833759) (lf 140200551833759)) (node (lf 104576584825608357357961242) (lf 134704134553680) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 140204310257855) (lf 828753600967917590) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3195179) (lf 6272640672762163413028) (lf 1597603)) (node (lf 11745468587) (lf 1144037459715145824) (lf 11745468587) (lf 11745468587)) (node (lf 56629748359235) (lf 7527172407557188288576) (lf 56629748359235) (lf 56629748359235)) (node (lf 141302345375905) (lf 765703198936973320) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 647215) (lf 3162463) (lf 1071964475802632260) (lf 647215)) (node (lf 91880723694654925561987088) (lf 14227767336) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 121510062301325) (lf 134699569741832) (lf 121510062301325) (lf 121510062301325)) (node (lf 7315693645) (lf 765699906978791436) (lf 7315693645) (lf 7315693645))) (node (node (lf 100615582834835) (lf 10201686040) (lf 100615582834835) (lf 100615582834835)) (node (lf 11585104749883086422042) (lf 7527172396562072010796) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 14698569875) (lf 16443179168) (lf 14698569875) (lf 14698569875)) (node (lf 2007269) (lf 7305658332095684329492) (lf 2007269) (lf 2007269))) (node (node (lf 864779649745617040) (lf 15033491552) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 106115691389105) (lf 139652204838996) (lf 106115691389105) (lf 106115691389105)) (node (lf 1810525) (lf 1103496271471706186) (lf 1810525) (lf 1810525)) (node (lf 17248821441) (lf 7674737329858134196246) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7674728330355460833316) (lf 11074183301)) (node (lf 11068262641749675245580) (lf 109961363914776) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 40136939708425) (lf 9372062987713613070400) (lf 40136939708425) (lf 40136939708425)) (node (lf 13134604257418382426180) (lf 114361557975048) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 7600842271574581133446) (lf 3539301) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3959840787) (lf 981886979388424232) (lf 3959840787) (lf 3959840787)) (node (lf 7449731143) (lf 666609718516678668) (lf 7449731143) (lf 7449731143)) (node (lf 17114718415) (lf 7674593209172499939340) (lf 17114718415) (lf 17114718415))) (node (node (lf 12416393367) (lf 100064618266664) (lf 12416393367) (lf 12416393367)) (node (lf 12953559227) (lf 109963377180726) (lf 12953559227) (lf 12953559227)) (node (lf 1827015) (lf 1103490771363348516) (lf 1827015) (lf 1827015)) (node (lf 16577781943) (lf 936849887495585812) (lf 16577781943) (lf 16577781943))) (node (node (lf 12013854883) (lf 918834384642424843) (lf 12013854883) (lf 12013854883)) (node (lf 9445602264933327044768) (lf 7379535399074901999670) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 14832804045) (lf 675621309442588680) (lf 14832804045) (lf 14832804045)) (node (lf 3227913) (lf 6272640667264605274138) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926082057) (lf 3342661) (lf 1071957877524906022) (lf 40134926082057)) (node (lf 792728653582860428) (lf 7527109335172172431384) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99739700883462732043010058) (lf 8412724213885960978504) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13208400242012120989734) (lf 5682263784414951669772) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1543675923) (lf 3408249) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957911) (lf 1144026463994478632) (lf 101717107957911) (lf 101717107957911)) (node (lf 53331750395977) (lf 87970863341588) (lf 53331750395977) (lf 53331750395977)) (node (lf 2105521) (lf 6124994653782087483412) (lf 2105521) (lf 2105521))) (node (node (lf 981886983751221386) (lf 136348502523944) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 96114251522628260181950494) (lf 126456320278586) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1745049) (lf 134702523826218) (lf 1745049) (lf 1745049)) (node (lf 2105589) (lf 6272586621870053474326) (lf 2105589) (lf 2105589))) (node (node (lf 1026915284114751620) (lf 1035930178205564986) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15235375299) (lf 9371846809433940754486) (lf 15235375299) (lf 15235375299)) (node (lf 123710025195679) (lf 101165136265224) (lf 123710025195679) (lf 123710025195679)) (node (lf 3211543) (lf 882795697656070180) (lf 3211543) (lf 3211543))))) (node (node (node (node (lf 1138821) (lf 3195173) (lf 122058140024926) (lf 1138821)) (node (lf 26940786663461) (lf 1035944471588290644) (lf 26940786663461) (lf 26940786663461)) (node (lf 112713432342661) (lf 8265006138411358617658) (lf 112713432342661) (lf 112713432342661)) (node (lf 123710025212113) (lf 107762877497352) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 112711552835717) (lf 3342673) (lf 7674737344151785357360) (lf 112711552835717)) (node (lf 12819226795) (lf 9150620972045170425880) (lf 12819226795) (lf 12819226795)) (node (lf 100344827939109294114947140) (lf 8412697198885266473044) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16711983305) (lf 7453160222693544607756) (lf 16711983305) (lf 16711983305))) (node (node (lf 954846693886673028) (lf 3539327) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 136901614297241) (lf 126455380754476) (lf 136901614297241) (lf 136901614297241)) (node (lf 1728595) (lf 1103496267982045206) (lf 1728595) (lf 1728595)) (node (lf 2007219) (lf 6272631656766815633428) (lf 2007219) (lf 2007219))) (node (node (lf 12819095707) (lf 13422362631) (lf 12819095707) (lf 12819095707)) (node (lf 9371810785588751483038) (lf 116561923440716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 122610379350219) (lf 1103489673596534846) (lf 122610379350219) (lf 122610379350219)) (node (lf 1153061708849987774) (lf 7305703369191469744150) (lf 1153061708849987774) (lf 1153061708849987774)))) (node (node (node (lf 1409359877) (lf 3391789) (lf 828755800930730020) (lf 1409359877)) (node (lf 11745452195) (lf 1117019160485757030) (lf 11745452195) (lf 11745452195)) (node (lf 12027736542807803314182) (lf 9371846814931498893376) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 15504023779) (lf 936839987327189000) (lf 15504023779) (lf 15504023779))) (node (node (lf 1302673) (lf 3342687) (lf 1071965575314260038) (lf 1302673)) (node (lf 11215908654132547092496) (lf 15435874344) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 990906280989769868) (lf 10738425864) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 1957999) (lf 882793497290637324) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 918817895927611416) (lf 12282159251) (lf 12282159251)) (node (lf 103916399648939) (lf 9371846803936382615596) (lf 103916399648939) (lf 103916399648939)) (node (lf 12544308438262509879316) (lf 134703329050692) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147495) (lf 6494019607249497178132) (lf 8121147495) (lf 8121147495))) (node (node (lf 8265006124671624741008) (lf 15301959780) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 141300197744801) (lf 136354072559706) (lf 141300197744801) (lf 141300197744801)) (node (lf 761947) (lf 1103512765488545886) (lf 761947) (lf 761947)) (node (lf 3227907) (lf 747685509408800794) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1105927) (lf 3309887) (lf 6494019617145101828134) (lf 1105927)) (node (lf 11068532859376786243596) (lf 123155503644696) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1477224663142154248) (lf 8412634141893413404744) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 13134604257418382180388) (lf 891817184522125320) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 5435957261) (lf 3309933) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 1116998268757737512) (lf 12550824099) (lf 12550824099)) (node (lf 14966989007) (lf 134700912967692) (lf 14966989007) (lf 14966989007)) (node (lf 16040911023) (lf 7010555458514021908492) (lf 16040911023) (lf 16040911023))) (node (node (lf 12416458905) (lf 102263909990440) (lf 12416458905) (lf 12416458905)) (node (lf 1564735) (lf 123157516910646) (lf 1564735) (lf 1564735)) (node (lf 1630359) (lf 1103503965503078436) (lf 1630359) (lf 1630359)) (node (lf 206716307161204) (lf 7305793440084505690132) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 8338730055520019054755) (lf 1008906381149601846) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5033730115) (lf 8412553067204515938358) (lf 5033730115) (lf 5033730115)) (node (lf 69825498701915) (lf 792714901499052040) (lf 69825498701915) (lf 69825498701915)) (node (lf 3178765) (lf 7010528444612839030810) (lf 3178765) (lf 3178765)))) (node (node (node (lf 79791760605869320014209030) (lf 3260743) (lf 7674728331454972461094) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 7527136356769936703512) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 9150620998433449492552) (lf 120410416455883) (lf 120410416455883)) (node (lf 16040911015) (lf 6272559594774731063308) (lf 16040911015) (lf 16040911015))) (node (node (lf 10134659219) (lf 3506553) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 1144030862041055272) (lf 101717107859607) (lf 101717107859607)) (node (lf 12396644407632502292496) (lf 101165002874900) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 974965) (lf 7674521155976508391444) (lf 974965) (lf 974965))) (node (node (lf 156136825372692) (lf 11543085067) (lf 156136825372692) (lf 156136825372692)) (node (lf 140200686117051) (lf 112163071557696) (lf 140200686117051) (lf 140200686117051)) (node (lf 2040009) (lf 1103486374122078256) (lf 2040009) (lf 2040009)) (node (lf 2007229) (lf 792721505414152214) (lf 2007229) (lf 2007229))) (node (node (lf 30239724216359) (lf 918844284206678088) (lf 30239724216359) (lf 30239724216359)) (node (lf 55530505150531) (lf 8043735279319965663286) (lf 55530505150531) (lf 55530505150531)) (node (lf 140202833862815) (lf 999881586956746760) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326231) (lf 765703206855852070) (lf 3326231) (lf 3326231)))))) (node (node (node (node (node (lf 155653) (lf 3244315) (lf 936839992696242214) (lf 155653)) (node (lf 88858040197222780681601030) (lf 981896878281670732) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 8486484158687564480566) (lf 55531042086981) (lf 55531042086981)) (node (lf 140202699612319) (lf 882790193923571720) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 614411) (lf 3195211) (lf 882806693443436586) (lf 614411)) (node (lf 3154468903) (lf 8486403077401597247512) (lf 3154468903) (lf 3154468903)) (node (lf 14698537163) (lf 9150539935839179931724) (lf 14698537163) (lf 14698537163)) (node (lf 127008828350631) (lf 7305577262904345001996) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 105015642742935) (lf 1117019159478976552) (lf 105015642742935) (lf 105015642742935)) (node (lf 15101206735) (lf 936830094205911060) (lf 15101206735) (lf 15101206735)) (node (lf 974899) (lf 765699907515662356) (lf 974899) (lf 974899))) (node (node (lf 2080595991) (lf 1026915279751708683) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117023) (lf 126456722931776) (lf 140200686117023) (lf 140200686117023)) (node (lf 14295834777) (lf 1103503966308384816) (lf 14295834777) (lf 14295834777)) (node (lf 69826438225983) (lf 936836693490270230) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1335431) (lf 3260711) (lf 909834887606386756) (lf 1335431)) (node (lf 1333088032240467976) (lf 1026940568519524363) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8412670172896167502018) (lf 8265096210403906191418) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 123710025113761) (lf 130852622024712) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 918828891447050372) (lf 3490133) (lf 936853188446388286) (lf 918828891447050372)) (node (lf 8781505959783715651750) (lf 1116987273641295912) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 121510062301387) (lf 9372062998708729348180) (lf 121510062301387) (lf 121510062301387)) (node (lf 16040681643) (lf 6493947545257412608012) (lf 16040681643) (lf 16040681643))) (node (node (lf 30238650343447) (lf 102263909990407) (lf 30238650343447) (lf 30238650343447)) (node (lf 1116998273120780440) (lf 8264961094718503436332) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 14698586323) (lf 1103489671180615706) (lf 14698586323) (lf 14698586323)) (node (lf 1859763) (lf 7305649324896429572116) (lf 1859763) (lf 1859763))) (node (node (lf 106113677910169) (lf 14228185172) (lf 106113677910169) (lf 106113677910169)) (node (lf 21475369022) (lf 136353133035596) (lf 21475369022) (lf 21475369022)) (node (lf 122610245001371) (lf 1103492972534120516) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249067233) (lf 936849887629803542) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 7674638258362913259556) (lf 4630618117)) (node (lf 26941055131685) (lf 94568200896536) (lf 26941055131685) (lf 26941055131685)) (node (lf 15503794375) (lf 8043735284817523802176) (lf 15503794375) (lf 15503794375)) (node (lf 15504007363) (lf 882802288551657480) (lf 15504007363) (lf 15504007363))) (node (node (lf 1695883) (lf 3514795) (lf 8191291225207982391364) (lf 1695883)) (node (lf 12953460909) (lf 954863182198259752) (lf 12953460909) (lf 12953460909)) (node (lf 5436465223) (lf 134702925594632) (lf 5436465223) (lf 5436465223)) (node (lf 13503584176538181550126) (lf 828752500785184780) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 153933305790484) (lf 1035911486239457304) (lf 153933305790484) (lf 153933305790484)) (node (lf 105015911211163) (lf 9371900847131911159852) (lf 105015911211163) (lf 105015911211163)) (node (lf 14832804037) (lf 134706147623022) (lf 14832804037) (lf 14832804037)) (node (lf 17114800375) (lf 7231916391796985692180) (lf 17114800375) (lf 17114800375))) (node (node (lf 2886000675) (lf 16643981323) (lf 2886000675) (lf 2886000675)) (node (lf 141300197695665) (lf 139653010145376) (lf 141300197695665) (lf 141300197695665)) (node (lf 761941) (lf 747674506507681800) (lf 761941) (lf 761941)) (node (lf 3350935) (lf 891800697484918810) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3440961) (lf 7674638259462424887334) (lf 1237127)) (node (lf 95119232770189) (lf 6863008534118911098904) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 8265096218100487585864) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1071964470836232200) (lf 1892455) (lf 1892455))) (node (node (lf 11879456909) (lf 3342703) (lf 11879456909) (lf 11879456909)) (node (lf 34638307581975) (lf 1026930672914726952) (lf 34638307581975) (lf 34638307581975)) (node (lf 14966972615) (lf 101164466003980) (lf 14966972615) (lf 14966972615)) (node (lf 2105583) (lf 891813890684928012) (lf 2105583) (lf 2105583))) (node (node (lf 85232590957989897410068490) (lf 116553870016523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823350956079) (lf 105565599039546) (lf 69823350956079) (lf 69823350956079)) (node (lf 14966907031) (lf 1103486373450989606) (lf 14966907031) (lf 14966907031)) (node (lf 1040507) (lf 7674737328758622568468) (lf 1040507) (lf 1040507))) (node (node (lf 88255274378863047984037892) (lf 1116992772475125814) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 8412580088802280210486) (lf 13624713411) (lf 13624713411)) (node (lf 69825364451359) (lf 936830091722391560) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162383) (lf 909828290133966874) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 286731) (lf 3375389) (lf 891809493980594224) (lf 286731)) (node (lf 88859811120685952352403462) (lf 1026932874555457612) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 97926681115943859833552900) (lf 8486529194683838267446) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 999883785980035080) (lf 1843297) (lf 1843297))) (node (node (lf 1663115) (lf 3391821) (lf 882806693846089776) (lf 1663115)) (node (lf 7449468967) (lf 9150503878454858579992) (lf 7449468967) (lf 7449468967)) (node (lf 44535388921925) (lf 9150593979034708475980) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870067985174806694) (lf 8781316788803793485836) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7748434236364146507923) (lf 3506557) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9076653869361651925158) (lf 105564659515436) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085556881) (lf 1103472078725873686) (lf 123709085556881) (lf 123709085556881)) (node (lf 811091) (lf 882793497827508244) (lf 811091) (lf 811091))) (node (node (lf 6375596055) (lf 12214255627) (lf 6375596055) (lf 6375596055)) (node (lf 140200551866543) (lf 116561655005256) (lf 140200551866543) (lf 140200551866543)) (node (lf 1794139) (lf 104465953677374) (lf 1794139) (lf 1794139)) (node (lf 14093884496544365527102) (lf 828752501456273430) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1597579) (lf 3457321) (lf 936857584882286662) (lf 1597579)) (node (lf 10994466657705893576714) (lf 1035951068658057312) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8412670172895966150788) (lf 9371954898024021098554) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 17248821457) (lf 882795691481792520) (lf 17248821457) (lf 17248821457))) (node (node (lf 253963) (lf 3440987) (lf 909834889216999492) (lf 253963)) (node (lf 35737416605737) (lf 12885426216) (lf 35737416605737) (lf 35737416605737)) (node (lf 121509793849485) (lf 9150621008329054142554) (lf 121509793849485) (lf 121509793849485)) (node (lf 15973564586) (lf 8781343810401557757964) (lf 15973564586) (lf 15973564586))) (node (node (lf 10256632915856673923078) (lf 126452897726475) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 11585104751532957909034) (lf 7822284272944942678060) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1728707) (lf 134701584220202) (lf 1728707) (lf 1728707)) (node (lf 958565) (lf 6494001592850987663380) (lf 958565) (lf 958565))) (node (node (lf 123705863905425) (lf 14630469643) (lf 123705863905425) (lf 123705863905425)) (node (lf 106115691421881) (lf 125358553464916) (lf 106115691421881) (lf 106115691421881)) (node (lf 999920078253801626) (lf 1103496271203270726) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 17249018049) (lf 7305793441184017317910) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 10000375941) (lf 3424567) (lf 936849888569327652) (lf 10000375941)) (node (lf 26941055082509) (lf 100065759117336) (lf 26941055082509) (lf 26941055082509)) (node (lf 8486430125394151096454) (lf 9371927879724791709760) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1876069) (lf 107764488110088) (lf 1876069) (lf 1876069))) (node (node (lf 1433759) (lf 3424613) (lf 8191291228506517274698) (lf 1433759)) (node (lf 1466419) (lf 1144014369366392872) (lf 1466419) (lf 1466419)) (node (lf 6375989323) (lf 134704133701640) (lf 6375989323) (lf 6375989323)) (node (lf 1958063) (lf 7231871351402665394188) (lf 1958063) (lf 1958063))) (node (node (lf 101715094462613) (lf 1105960) (lf 101715094462613) (lf 101715094462613)) (node (lf 855787295844155546) (lf 9371972904725949218860) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1827027) (lf 134702523777060) (lf 1827027) (lf 1827027)) (node (lf 2089207) (lf 882806691967041556) (lf 2089207) (lf 2089207))) (node (node (lf 12013838499) (lf 17046790270) (lf 12013838499) (lf 12013838499)) (node (lf 9445602264933595545776) (lf 136354877866086) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14832853197) (lf 882782497342062600) (lf 14832853197) (lf 14832853197)) (node (lf 3383707) (lf 6272631660065350516762) (lf 3383707) (lf 3383707)))) (node (node (node (lf 22541666230281) (lf 3178821) (lf 909828290939273254) (lf 22541666230281)) (node (lf 103915728511117) (lf 9371765728147973521432) (lf 103915728511117) (lf 103915728511117)) (node (lf 1646789) (lf 8412697192288196706376) (lf 1646789) (lf 1646789)) (node (lf 13208400242012121219142) (lf 999913472794427400) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 14027202705) (lf 3424627) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 1008918473160097832) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1712209) (lf 1103496267310956556) (lf 1712209) (lf 1712209)) (node (lf 17248936113) (lf 7453376395475658784780) (lf 17248936113) (lf 17248936113))) (node (node (lf 837756402512576650) (lf 125353386082344) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 69823216705567) (lf 119859250413626) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843413) (lf 1103496269055787046) (lf 1843413) (lf 1843413)) (node (lf 1007709) (lf 8191291198819703324692) (lf 1007709) (lf 1007709))) (node (node (lf 125355869642914) (lf 918836587893719098) (lf 125355869642914) (lf 125355869642914)) (node (lf 14161600707) (lf 8265042165009354391606) (lf 14161600707) (lf 14161600707)) (node (lf 15101321435) (lf 738672804676943880) (lf 15101321435) (lf 15101321435)) (node (lf 3293455) (lf 792723705108496420) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 548899) (lf 3522845) (lf 108864000491590) (lf 548899)) (node (lf 1035927981061849222) (lf 1026937272333533268) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 125908377182403) (lf 7379562422871689527354) (lf 125908377182403) (lf 125908377182403)) (node (lf 193520556818512) (lf 96767761055752) (lf 193520556818512) (lf 193520556818512))) (node (node (lf 95117487743109) (lf 3211601) (lf 7305793455477668479024) (lf 95117487743109)) (node (lf 12819243183) (lf 8412697165899917639704) (lf 12819243183) (lf 12819243183)) (node (lf 59928820162629) (lf 9371981929517390020684) (lf 59928820162629) (lf 59928820162629)) (node (lf 16711999689) (lf 6493929530858903093260) (lf 16711999689) (lf 16711999689))) (node (node (lf 83572884127876) (lf 3408255) (lf 83572884127876) (lf 83572884127876)) (node (lf 9076653868811560468630) (lf 119858310889516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027399313) (lf 1103489670912180246) (lf 14027399313) (lf 14027399313)) (node (lf 2023669) (lf 999887088139354132) (lf 2023669) (lf 2023669))) (node (node (lf 12819112095) (lf 12483387450) (lf 12819112095) (lf 12819112095)) (node (lf 7084410014100092207262) (lf 126457259802696) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 104576584825608357357895706) (lf 114361558327376) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140203773386943) (lf 7305658333195195957270) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3244331) (lf 828753601907441700) (lf 7158066364012550996100)) (node (lf 102815948431523) (lf 1117018061242564708) (lf 102815948431523) (lf 102815948431523)) (node (lf 56630151028807) (lf 8043681241621995257920) (lf 56630151028807) (lf 56630151028807)) (node (lf 9445746397716005126304) (lf 101166210138120) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 81605370723245044590002182) (lf 3277151) (lf 909835988728627270) (lf 81605370723245044590002182)) (node (lf 11215841098488869093392) (lf 14630469672) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 121509793800333) (lf 134700240912392) (lf 121509793800333) (lf 121509793800333)) (node (lf 7315693613) (lf 792721504743063564) (lf 7315693613) (lf 7315693613))) (node (node (lf 10268893331) (lf 819738704125280280) (lf 10268893331) (lf 10268893331)) (node (lf 105016045559987) (lf 8043681230626878980140) (lf 105016045559987) (lf 105016045559987)) (node (lf 1744981) (lf 12349341819) (lf 1744981) (lf 1744981)) (node (lf 2007253) (lf 7453232284685629177876) (lf 2007253) (lf 2007253))) (node (node (lf 1008894837821472912) (lf 15033171979) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 106115691389089) (lf 123159932829786) (lf 106115691389089) (lf 106115691389089)) (node (lf 6510321755) (lf 1103512764146368586) (lf 6510321755) (lf 6510321755)) (node (lf 3162371) (lf 8191246163922941165590) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 7674737337554715590692) (lf 13221666949)) (node (lf 11068532859376786292772) (lf 112160387203096) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 44535120453641) (lf 7822338331533634011208) (lf 44535120453641) (lf 44535120453641)) (node (lf 13134604257418382426148) (lf 122058139484168) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1187857) (lf 3359079) (lf 1187857) (lf 1187857)) (node (lf 12550856883) (lf 1116994970222805032) (lf 12550856883) (lf 12550856883)) (node (lf 7449862223) (lf 1103463281961631756) (lf 7449862223) (lf 7449862223)) (node (lf 17114718383) (lf 828755799320117260) (lf 17114718383) (lf 17114718383))) (node (node (lf 101715631349909) (lf 100059182333963) (lf 101715631349909) (lf 101715631349909)) (node (lf 12685107373) (lf 112162400469046) (lf 12685107373) (lf 12685107373)) (node (lf 2023647) (lf 1103492970386636836) (lf 2023647) (lf 2023647)) (node (lf 2023607) (lf 999900282278887444) (lf 2023607) (lf 2023607))) (node (node (lf 15235080355) (lf 918834388870463542) (lf 15235080355) (lf 15235080355)) (node (lf 9445602263833815416992) (lf 7527109351664846848054) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1008927827197329612) (lf 87970862497800) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3260681) (lf 828753601236353050) (lf 3260681) (lf 3260681)))) (node (node (node (lf 79790579942186610048679940) (lf 3162439) (lf 7231979452087373643814) (lf 79790579942186610048679940)) (node (lf 846773498580123788) (lf 8043618169236979400728) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12175202411205714526218) (lf 8486511190180933402696) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 15504007367) (lf 720657313635139596) (lf 15504007367) (lf 15504007367))) (node (node (lf 1812127763) (lf 3424633) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 981901273039798312) (lf 105015777091751) (lf 105015777091751)) (node (lf 53331750363153) (lf 1103472078591655956) (lf 53331750363153) (lf 53331750363153)) (node (lf 1712305) (lf 828744804740546580) (lf 1712305) (lf 1712305))) (node (node (lf 8043618172539877081226) (lf 139647037456424) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 106115691405495) (lf 136351925076026) (lf 106115691405495) (lf 106115691405495)) (node (lf 1843401) (lf 1103512761998884906) (lf 1843401) (lf 1843401)) (node (lf 2105565) (lf 828747003898052630) (lf 2105565) (lf 2105565))) (node (node (lf 125355869642884) (lf 981890281211904064) (lf 125355869642884) (lf 125355869642884)) (node (lf 8338874188302428700867) (lf 7822338321638029361206) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 17114603743) (lf 882787994900283400) (lf 17114603743) (lf 17114603743)) (node (lf 3227927) (lf 891802896910827556) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 1204357) (lf 3227941) (lf 882809991307231294) (lf 1204357)) (node (lf 22542605918217) (lf 1117009265149542484) (lf 22542605918217) (lf 22542605918217)) (node (lf 125908377247941) (lf 8412580091001303466042) (lf 125908377247941) (lf 125908377247941)) (node (lf 15101321425) (lf 108862389141512) (lf 15101321425) (lf 15101321425))) (node (node (lf 774698310208405636) (lf 3375445) (lf 8191246178216592326704) (lf 774698310208405636)) (node (lf 16040452267) (lf 11543085096) (lf 16040452267) (lf 16040452267)) (node (lf 100344827939109294114947084) (lf 9371927890719907987540) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 2040009) (lf 7674521151578461880332) (lf 2040009) (lf 2040009))) (node (node (lf 116558232961156) (lf 83571943604235) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897432) (lf 136350985551916) (lf 105565532897432) (lf 105565532897432)) (node (lf 6107603027) (lf 1103512760656707606) (lf 6107603027) (lf 6107603027)) (node (lf 2023651) (lf 6493992585651732906004) (lf 2023651) (lf 2023651))) (node (node (lf 14966579355) (lf 13422878792) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 119860458373196) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 122610379350171) (lf 1103490773108179006) (lf 122610379350171) (lf 122610379350171)) (node (lf 1153061708313116862) (lf 855785094336987158) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 7010528450110397169700) (lf 2483101701)) (node (lf 12550791339) (lf 1144050654123114616) (lf 12550791339) (lf 12550791339)) (node (lf 12027736546106405347334) (lf 7822338327135587500096) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1876195) (lf 999890383049900040) (lf 1876195) (lf 1876195))) (node (node (lf 1433745) (lf 3375457) (lf 936859785516154954) (lf 1433745)) (node (lf 106114751783085) (lf 16643981352) (lf 106114751783085) (lf 106114751783085)) (node (lf 990904631520952460) (lf 134701180551176) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 69826438291535) (lf 891800696545394700) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282224791) (lf 954846692946640920) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 7822338316140471222316) (lf 103916399648923) (lf 103916399648923)) (node (lf 102762974726246480931749908) (lf 134703463268422) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8121147447) (lf 828755799856988180) (lf 8121147447) (lf 8121147447))) (node (node (lf 1008911880453030032) (lf 15435874311) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 106115557171377) (lf 139652607492186) (lf 106115557171377) (lf 106115557171377)) (node (lf 6510321749) (lf 666609712007053320) (lf 6510321749) (lf 6510321749)) (node (lf 3252619) (lf 765699907918315546) (lf 3252619) (lf 3252619)))) (node (node (node (lf 73735) (lf 3326271) (lf 828755801064947750) (lf 73735)) (node (lf 97318390292645) (lf 125354526933016) (lf 97318390292645) (lf 97318390292645)) (node (lf 1477224663142137864) (lf 8486421118188385828936) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15369789637) (lf 999903577189629960) (lf 15369789637) (lf 15369789637))) (node (node (lf 3288473609) (lf 3162479) (lf 3288473609) (lf 3288473609)) (node (lf 12550824083) (lf 1144019866924613672) (lf 12550824083) (lf 12550824083)) (node (lf 16040730831) (lf 1103472078054785036) (lf 16040730831) (lf 16040730831)) (node (lf 17114718415) (lf 7231916387398939181068) (lf 17114718415) (lf 17114718415))) (node (node (lf 828750302635278484) (lf 109960223064104) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 35738356244535) (lf 125356540198966) (lf 35738356244535) (lf 35738356244535)) (node (lf 2023575) (lf 1103512761596231716) (lf 2023575) (lf 2023575)) (node (lf 206716307161204) (lf 7453367392674450538516) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 1351717) (lf 1008906381418037302) (lf 1351717) (lf 1351717)) (node (lf 5033746499) (lf 9150422830154240180278) (lf 5033746499) (lf 5033746499)) (node (lf 53332690034719) (lf 101165002031112) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195149) (lf 828759098794573850) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1138699) (lf 3293511) (lf 7453376409769309945894) (lf 1138699)) (node (lf 3288719403) (lf 9371810764144247308312) (lf 3288719403) (lf 3288719403)) (node (lf 13893214411) (lf 9371981927318366765128) (lf 13893214411) (lf 13893214411)) (node (lf 16577781959) (lf 6493920523659648335884) (lf 16577781959) (lf 16577781959))) (node (node (lf 10403094675) (lf 3539321) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 1026940568519524392) (lf 135802102669479) (lf 135802102669479)) (node (lf 12396644407632502259728) (lf 1103486372243030036) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 958515) (lf 720660612706942996) (lf 958515) (lf 958515))) (node (node (lf 156136825372684) (lf 11543863340) (lf 156136825372684) (lf 156136825372684)) (node (lf 106115691372719) (lf 116561118134336) (lf 106115691372719) (lf 106115691372719)) (node (lf 1646745) (lf 1103489672657010736) (lf 1646745) (lf 1646745)) (node (lf 1810621) (lf 101165808402454) (lf 1810621) (lf 1810621))) (node (node (lf 56628003282983) (lf 981894679258415176) (lf 56628003282983) (lf 56628003282983)) (node (lf 55531042021443) (lf 8265096208204882935862) (lf 55531042021443) (lf 55531042021443)) (node (lf 14967070927) (lf 87971265200136) (lf 14967070927) (lf 14967070927)) (node (lf 3424537) (lf 792724804620124198) (lf 3424537) (lf 3424537)))))) (node (node (node (node (node (lf 286725) (lf 3277083) (lf 891806195445710890) (lf 286725)) (node (lf 88859811084653856798556166) (lf 1008918476045942860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 55531042021381) (lf 9371927874227233570870) (lf 55531042021381) (lf 55531042021381)) (node (lf 17114587343) (lf 891797393312530440) (lf 17114587343) (lf 17114587343))) (node (node (lf 1155211) (lf 3244363) (lf 891813892698193962) (lf 1155211)) (node (lf 4228243499) (lf 9150485864056349065240) (lf 4228243499) (lf 4228243499)) (node (lf 14698504387) (lf 9150566957436944203852) (lf 14698504387) (lf 14698504387)) (node (lf 135805726941383) (lf 7453151215494289850380) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 14161207443) (lf 3416479) (lf 14161207443) (lf 14161207443)) (node (lf 135802505322663) (lf 1144050653250650152) (lf 135802505322663) (lf 135802505322663)) (node (lf 123709085556937) (lf 936830094608564244) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007715) (lf 792721505279934484) (lf 1007715) (lf 1007715))) (node (node (lf 4228112411) (lf 1026915282369413164) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309487) (lf 136352327729216) (lf 105015911309487) (lf 105015911309487)) (node (lf 15101141145) (lf 1103512762401538096) (lf 15101141145) (lf 15101141145)) (node (lf 14093884496544902529118) (lf 999887088273571862) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1597575) (lf 3309863) (lf 936856485370658884) (lf 1597575)) (node (lf 1333091880732491784) (lf 1117012563684425818) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 7822338331541218279556) (lf 9371900854828492554298) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15101305041) (lf 765702099425329160) (lf 15101305041) (lf 15101305041))) (node (node (lf 139275) (lf 3539285) (lf 999903583229689918) (lf 139275)) (node (lf 1450033) (lf 1144008871808172072) (lf 1450033) (lf 1450033)) (node (lf 114912724082829) (lf 8486511200076538052698) (lf 114912724082829) (lf 114912724082829)) (node (lf 15235375275) (lf 828747003226963980) (lf 15235375275) (lf 15235375275))) (node (node (lf 84022336846697872777953286) (lf 112159246352395) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 136352328261784) (lf 8412535047308448284716) (lf 136352328261784) (lf 136352328261784)) (node (lf 14295916739) (lf 1103492969715548186) (lf 14295916739) (lf 14295916739)) (node (lf 1728691) (lf 7674584206371291693076) (lf 1728691) (lf 1728691))) (node (node (lf 123705863954585) (lf 14227767307) (lf 123705863954585) (lf 123705863954585)) (node (lf 175926223028272) (lf 139651667968076) (lf 175926223028272) (lf 175926223028272)) (node (lf 120410684874907) (lf 1103496271069052996) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249067201) (lf 999900282413105174) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 2483200005) (lf 3309873) (lf 855785095276511268) (lf 2483200005)) (node (lf 26941055131661) (lf 7527046284777389129752) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893165251) (lf 8265096213702441074752) (lf 13893165251) (lf 13893165251)) (node (lf 15504007331) (lf 891809487940616200) (lf 15504007331) (lf 15504007331))) (node (node (lf 1302663) (lf 3539297) (lf 7674755370644922777670) (lf 1302663)) (node (lf 11879686289) (lf 1026920777309929512) (lf 11879686289) (lf 11879686289)) (node (lf 6376005711) (lf 134703328296968) (lf 6376005711) (lf 6376005711)) (node (lf 1958119) (lf 7010501415318493364236) (lf 1958119) (lf 1958119))) (node (node (lf 153933305790472) (lf 1116976279532273688) (lf 153933305790472) (lf 153933305790472)) (node (lf 102816351084699) (lf 9371927868729675431980) (lf 102816351084699) (lf 102816351084699)) (node (lf 14832803989) (lf 1103473179177041956) (lf 14832803989) (lf 14832803989)) (node (lf 2040055) (lf 7305703368091958116372) (lf 2040055) (lf 2040055))) (node (node (lf 87650737709102135901454371) (lf 16644137080) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 141300197695649) (lf 126459138850916) (lf 141300197695649) (lf 141300197695649)) (node (lf 761933) (lf 765688905285599240) (lf 761933) (lf 761933)) (node (lf 3449251) (lf 936836693758705690) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1368199) (lf 3506497) (lf 855785095410728998) (lf 1368199)) (node (lf 103915460059277) (lf 7084369463003828371480) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 8412670170690432434248) (lf 14027399367) (lf 14027399367)) (node (lf 56631493189671) (lf 936857579513495560) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 14026940557) (lf 3482023) (lf 14026940557) (lf 14026940557)) (node (lf 65425170161703) (lf 1117002666804314152) (lf 65425170161703) (lf 65425170161703)) (node (lf 16040714439) (lf 1103489670241091596) (lf 16040714439) (lf 16040714439)) (node (lf 1958097) (lf 909828289194442764) (lf 1958097) (lf 1958097))) (node (node (lf 120407194820755) (lf 119855827861544) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956063) (lf 109963645616186) (lf 69823350956063) (lf 69823350956063)) (node (lf 16577716375) (lf 1103489671985922086) (lf 16577716375) (lf 16577716375)) (node (lf 1007707) (lf 8191246162823429537812) (lf 1007707) (lf 1007707))) (node (node (lf 125905692565667) (lf 1144014370239397942) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161584323) (lf 9150449851752004452406) (lf 14161584323) (lf 14161584323)) (node (lf 12913153249393756454942) (lf 999880487445102600) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3211535) (lf 936849887898239002) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 548875) (lf 3391773) (lf 936845490254381104) (lf 548875)) (node (lf 127005875364007) (lf 1117004867103031372) (lf 127005875364007) (lf 127005875364007)) (node (lf 112713432342723) (lf 9371972910223507357750) (lf 112713432342723) (lf 112713432342723)) (node (lf 1585320401457348688) (lf 90170691190792) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 1155085) (lf 3457357) (lf 891813893100847152) (lf 1155085)) (node (lf 7449600047) (lf 9371864807339775852568) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921869) (lf 8486529206778466173004) (lf 44535388921869) (lf 44535388921869)) (node (lf 1892581) (lf 720658413146783756) (lf 1892581) (lf 1892581))) (node (node (lf 1220629) (lf 3539325) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925142) (lf 109962706092076) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027432081) (lf 1103473178237517846) (lf 14027432081) (lf 14027432081)) (node (lf 811059) (lf 891800697082265620) (lf 811059) (lf 811059))) (node (node (lf 6375858207) (lf 12214951990) (lf 6375858207) (lf 6375858207)) (node (lf 140200551866527) (lf 119860189937736) (lf 140200551866527) (lf 140200551866527)) (node (lf 52232909840411) (lf 134703329247300) (lf 52232909840411) (lf 52232909840411)) (node (lf 140204310388959) (lf 7305649325995941199894) (lf 140204310388959) (lf 140204310388959)))) (node (node (node (lf 1335443) (lf 3522857) (lf 999907979665588294) (lf 1335443)) (node (lf 10994520702000933650442) (lf 1117015861950873696) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8412670172896167501956) (lf 9371972912422530613306) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15101206689) (lf 891802890870751240) (lf 15101206689) (lf 15101206689))) (node (node (lf 385055) (lf 3490139) (lf 936856486981271620) (lf 385055)) (node (lf 26941055115281) (lf 13422362664) (lf 26941055115281) (lf 26941055115281)) (node (lf 121510062301381) (lf 9372063002007264231514) (lf 121510062301381) (lf 121510062301381)) (node (lf 15168258218) (lf 738678309214519308) (lf 15168258218) (lf 15168258218))) (node (node (lf 10256632915856606773254) (lf 83571943735320) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11585104751532957909018) (lf 8043645201829859950636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1728659) (lf 134701986873392) (lf 1728659) (lf 1728659)) (node (lf 958549) (lf 828753600833699860) (lf 958549) (lf 958549))) (node (node (lf 123708011454617) (lf 14630871130) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115691421873) (lf 126458065109076) (lf 106115691421873) (lf 106115691421873)) (node (lf 990912328639266970) (lf 1103503967784779846) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105569) (lf 7453367393773962166294) (lf 2105569) (lf 2105569)))) (node (node (node (lf 11074117765) (lf 3522871) (lf 1071957877390688292) (lf 11074117765)) (node (lf 59926672416781) (lf 102264782405656) (lf 59926672416781) (lf 59926672416781)) (node (lf 1646665) (lf 9371954901322555981888) (lf 1646665) (lf 1646665)) (node (lf 59930162520133) (lf 108863999754248) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 1695903) (lf 3457381) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 864793387331960872) (lf 3959873587) (lf 3959873587)) (node (lf 7449731147) (lf 134705073340424) (lf 7449731147) (lf 7449731147)) (node (lf 17114718439) (lf 7305658327697637818380) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715631349911) (lf 327691) (lf 101715631349911) (lf 101715631349911)) (node (lf 846779546229620890) (lf 102266795671606) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1728711) (lf 1103486373316771876) (lf 1728711) (lf 1728711)) (node (lf 17114783927) (lf 891813891221798932) (lf 17114783927) (lf 17114783927))) (node (node (lf 15235063971) (lf 837769595577647158) (lf 15235063971) (lf 15235063971)) (node (lf 9445602264933595545760) (lf 139653412798566) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15101305045) (lf 909804095508938760) (lf 15101305045) (lf 15101305045)) (node (lf 3178761) (lf 6493992588950267789338) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852274697) (lf 3195205) (lf 936849888703545382) (lf 40133852274697)) (node (lf 103915460010125) (lf 7084387477402337886232) (lf 103915460010125) (lf 103915460010125)) (node (lf 1712329) (lf 8486484168583169130568) (lf 1712329) (lf 1712329)) (node (lf 13208400242012121219110) (lf 1071978764487606280) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 936845490254913676) (lf 3252619) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015777091763) (lf 1026932871938015272) (lf 105015777091763) (lf 105015777091763)) (node (lf 44535523156041) (lf 1103512759985618956) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040730801) (lf 8781559983183671934988) (lf 16040730801) (lf 16040730801))) (node (node (lf 981871590588432522) (lf 126452897726504) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 69823216672815) (lf 123157785346106) (lf 69823216672815) (lf 69823216672815)) (node (lf 1745097) (lf 1103503965637296166) (lf 1745097) (lf 1745097)) (node (lf 893021) (lf 8781587009179482718228) (lf 893021) (lf 893021))) (node (node (lf 1026915284114751620) (lf 1026922976333217803) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 15235342531) (lf 8486403093894271664182) (lf 15235342531) (lf 15235342531)) (node (lf 123710025195727) (lf 747680004065902600) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326223) (lf 101166076919844) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359011) (lf 111063023747146) (lf 77978150488493595035746308)) (node (lf 1035927981531652230) (lf 1026937269984591883) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 117111747322053) (lf 7822284280641524072506) (lf 117111747322053) (lf 117111747322053)) (node (lf 193520556802128) (lf 12349341704) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 112709673787525) (lf 3244369) (lf 7453367408067613327408) (lf 112709673787525)) (node (lf 16040468655) (lf 9150593950447406153752) (lf 16040468655) (lf 16040468655)) (node (lf 44535388872717) (lf 9372062994310682837068) (lf 44535388872717) (lf 44535388872717)) (node (lf 2040037) (lf 7231799293808627335180) (lf 2040037) (lf 2040037))) (node (node (lf 954846693886673028) (lf 3441023) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 106115288719513) (lf 123156845821996) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101206673) (lf 1103490770423824406) (lf 15101206673) (lf 15101206673)) (node (lf 2007267) (lf 1071944682177413140) (lf 2007267) (lf 2007267))) (node (node (lf 14966595743) (lf 12885426187) (lf 14966595743) (lf 14966595743)) (node (lf 9371810785588751548590) (lf 136352864600136) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 104576584816600607743361050) (lf 134705074077790) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 1153061708850118878) (lf 6494019608349008805910) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 1089541) (lf 3309867) (lf 7305658340891777351716) (lf 1089541)) (node (lf 11611234467) (lf 1144039658134208523) (lf 11611234467) (lf 11611234467)) (node (lf 12027628456416746422278) (lf 8486403099391829803072) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1859683) (lf 882796790993436680) (lf 1859683) (lf 1859683))) (node (node (lf 1187979) (lf 3293535) (lf 936857586492899398) (lf 1187979)) (node (lf 11215908654132681342992) (lf 15033172008) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 990906280989769924) (lf 10738376712) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7315497005) (lf 101165808320524) (lf 7315497005) (lf 7315497005))) (node (node (lf 100615985504407) (lf 819738704393715736) (lf 100615985504407) (lf 100615985504407)) (node (lf 105016045559979) (lf 8265042159511796252716) (lf 105016045559979) (lf 105016045559979)) (node (lf 46734814781461) (lf 104464343015486) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 7674593213570546450452) (lf 2023543) (lf 2023543))) (node (node (lf 1008911880453079192) (lf 15033524320) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691323553) (lf 125358956118106) (lf 106115691323553) (lf 106115691323553)) (node (lf 6241869909) (lf 1103503968455868496) (lf 6241869909) (lf 6241869909)) (node (lf 3187075) (lf 7674755344256643710998) (lf 3187075) (lf 3187075)))) (node (node (node (lf 13221798021) (lf 3522875) (lf 8191246171619522560036) (lf 13221798021)) (node (lf 11068532859376786292748) (lf 116558433779736) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 44535120437257) (lf 8043699260418551283784) (lf 44535120437257) (lf 44535120437257)) (node (lf 13134604253569890156580) (lf 130854232637448) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1140957193) (lf 3457383) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 1144016568389681192) (lf 12282388643) (lf 12282388643)) (node (lf 14027448523) (lf 666609718919331852) (lf 14027448523) (lf 14027448523)) (node (lf 17114718439) (lf 7453250294686092181516) (lf 17114718439) (lf 17114718439))) (node (node (lf 10805780629) (lf 100064886702120) (lf 10805780629) (lf 10805780629)) (node (lf 12953559213) (lf 116560447045686) (lf 12953559213) (lf 12953559213)) (node (lf 1826967) (lf 1103496268921569316) (lf 1826967) (lf 1826967)) (node (lf 2039929) (lf 1071957876316946452) (lf 2039929) (lf 2039929))) (node (node (lf 12013887651) (lf 954863185889493046) (lf 12013887651) (lf 12013887651)) (node (lf 1597507) (lf 7822257256844736544822) (lf 1597507) (lf 1597507)) (node (lf 1826911) (lf 738671705165299720) (lf 1826911) (lf 1826911)) (node (lf 3293449) (lf 6494019610548032061466) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79791760533807327459983364) (lf 3211591) (lf 7305766428382346068006) (lf 79791760533807327459983364)) (node (lf 846771849111306380) (lf 8486340027006813945880) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 12175256455500821782538) (lf 9371954905720602493000) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 15504007335) (lf 6051198665889813790732) (lf 15504007335) (lf 15504007335))) (node (node (lf 3422740499) (lf 3449251) (lf 3422740499) (lf 3422740499)) (node (lf 105015777091735) (lf 1008922871206674472) (lf 105015777091735) (lf 105015777091735)) (node (lf 101553310987325458780586000) (lf 1103473178103300116) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17248690353) (lf 7231799298206673846292) (lf 17248690353) (lf 17248690353))) (node (node (lf 1812111373) (lf 139646432772107) (lf 1812111373) (lf 1812111373)) (node (lf 106115691405487) (lf 139650460008506) (lf 106115691405487) (lf 106115691405487)) (node (lf 2040033) (lf 101166881873968) (lf 2040033) (lf 2040033)) (node (lf 2105533) (lf 738678309885607958) (lf 2105533) (lf 2105533))) (node (node (lf 1368103) (lf 1008911878707740736) (lf 1368103) (lf 1368103)) (node (lf 1613893) (lf 8412634131997808754742) (lf 1613893) (lf 1613893)) (node (lf 15101321375) (lf 891795194289242120) (lf 15101321375) (lf 15101321375)) (node (lf 3277079) (lf 936838893184614436) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 1335429) (lf 3162407) (lf 891817190561988670) (lf 1335429)) (node (lf 26940786663433) (lf 1144030862913814612) (lf 26940786663433) (lf 26940786663433)) (node (lf 117111747289221) (lf 9150449853951027707962) (lf 117111747289221) (lf 117111747289221)) (node (lf 17248821471) (lf 111061412429832) (lf 17248821471) (lf 17248821471))) (node (node (lf 918813498284261508) (lf 3391829) (lf 882809992917844030) (lf 918813498284261508)) (node (lf 12819226791) (lf 837764092583575592) (lf 12819226791) (lf 12819226791)) (node (lf 100344827939107644646129676) (lf 8412724220483030745172) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136354878750920) (lf 6051225687487578062860) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 116558434312324) (lf 9060024331) (lf 116558434312324) (lf 116558434312324)) (node (lf 136352328261814) (lf 139649520484396) (lf 136352328261814) (lf 136352328261814)) (node (lf 5704933443) (lf 134700913082394) (lf 5704933443) (lf 5704933443)) (node (lf 2023635) (lf 828752501322055700) (lf 2023635) (lf 2023635))) (node (node (lf 12819095703) (lf 13422362635) (lf 12819095703) (lf 12819095703)) (node (lf 9371806279240076607646) (lf 123158993305676) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 121510733439179) (lf 1103496270666399806) (lf 121510733439179) (lf 121510733439179)) (node (lf 1148553160883421374) (lf 882806692101259286) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4630585349) (lf 3522861) (lf 828759099465662500) (lf 4630585349)) (node (lf 12550758563) (lf 10200875032) (lf 12550758563) (lf 12550758563)) (node (lf 12027736546106338197510) (lf 8412634137495366893632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15369789635) (lf 792726996127137800) (lf 15369789635) (lf 15369789635))) (node (node (lf 1695889) (lf 3408225) (lf 999913478834339920) (lf 1695889)) (node (lf 11879702701) (lf 17046683688) (lf 11879702701) (lf 11879702701)) (node (lf 990906280989720716) (lf 134701314785288) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 69826438291503) (lf 909815095054909452) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 6715326495144419672198) (lf 981868290710913048) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916399583387) (lf 9150503889449974857772) (lf 103916399583387) (lf 103916399583387)) (node (lf 12544308438262509764628) (lf 134703731703882) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 8523800679) (lf 7231889370199221420052) (lf 8523800679) (lf 8523800679))) (node (node (lf 1335331) (lf 15436144742) (lf 1335331) (lf 1335331)) (node (lf 106115557171361) (lf 125359358771296) (lf 106115557171361) (lf 106115557171361)) (node (lf 6510321741) (lf 693631310173929480) (lf 6510321741) (lf 6510321741)) (node (lf 3260675) (lf 101165808435226) (lf 3260675) (lf 3260675)))) (node (node (node (lf 188423) (lf 3350935) (lf 828759099599880230) (lf 188423)) (node (lf 103915728511147) (lf 126454038577176) (lf 103915728511147) (lf 103915728511147)) (node (lf 114912455614661) (lf 9150503904843137646664) (lf 114912455614661) (lf 114912455614661)) (node (lf 15369789605) (lf 909834881834975240) (lf 15369789605) (lf 15369789605))) (node (node (lf 5435957257) (lf 3244399) (lf 5435957257) (lf 5435957257)) (node (lf 837769598262853778) (lf 918844280247222312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 13893198023) (lf 1103473177566429196) (lf 13893198023) (lf 13893198023)) (node (lf 17114718383) (lf 7674638245168773726220) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269787) (lf 112159246352424) (lf 1269787) (lf 1269787)) (node (lf 69823350956091) (lf 126456051843126) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967005383) (lf 1103478676869480486) (lf 14967005383) (lf 14967005383)) (node (lf 25233924212) (lf 7674728321559367811092) (lf 25233924212) (lf 25233924212))) (node (node (lf 24741763391523) (lf 1026920777309929483) (lf 24741763391523) (lf 24741763391523)) (node (lf 5570617411) (lf 7379562420672666271798) (lf 5570617411) (lf 5570617411)) (node (lf 69825498701903) (lf 882786895388639240) (lf 69825498701903) (lf 69825498701903)) (node (lf 3244301) (lf 855785094605422618) (lf 3244301) (lf 3244301)))) (node (node (node (lf 106507) (lf 3342663) (lf 7674737338654227218470) (lf 106507)) (node (lf 3288719399) (lf 7527172385566955733016) (lf 3288719399) (lf 3288719399)) (node (lf 120410282221763) (lf 9372062992111659581512) (lf 120410282221763) (lf 120410282221763)) (node (lf 16577781927) (lf 828743704692031500) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 105015642841255) (lf 1144034160575987752) (lf 105015642841255) (lf 105015642841255)) (node (lf 123709085573325) (lf 1103489670777962516) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007735) (lf 7305604288900155785236) (lf 1007735) (lf 1007735))) (node (node (lf 1279072873453092876) (lf 819749699509993516) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691372703) (lf 119859653066816) (lf 106115691372703) (lf 106115691372703)) (node (lf 2039961) (lf 1103490772168654896) (lf 2039961) (lf 2039961)) (node (lf 140753864720572) (lf 855771900197453846) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 56628540153895) (lf 1026930675263766600) (lf 56628540153895) (lf 56628540153895)) (node (lf 46734412161093) (lf 8486457137089800208438) (lf 46734412161093) (lf 46734412161093)) (node (lf 17114587355) (lf 738675003700232200) (lf 17114587355) (lf 17114587355)) (node (lf 3490073) (lf 101166211137574) (lf 3490073) (lf 3490073)))))) (node (node (node (node (node (lf 548869) (lf 3293467) (lf 101166882226224) (lf 548869)) (node (lf 88859811120682653817520134) (lf 1026932874287022156) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926090784102505085681668) (lf 9150593966940080570422) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 17114587295) (lf 909811792090447880) (lf 17114587295) (lf 17114587295))) (node (node (lf 1269899) (lf 3293515) (lf 936849888971980842) (lf 1269899)) (node (lf 7449468971) (lf 9371846792941266337816) (lf 7449468971) (lf 7449468971)) (node (lf 8043708269824413548682) (lf 9371927886321861476428) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407143297191) (lf 7674512144379207122956) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013756563) (lf 3441021) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322647) (lf 100067101294636) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027432137) (lf 1103512760522489876) (lf 14027432137) (lf 14027432137)) (node (lf 1007699) (lf 101165808386068) (lf 1007699) (lf 1007699))) (node (node (lf 6375596059) (lf 1116987274916986924) (lf 6375596059) (lf 6375596059)) (node (lf 105015911309471) (lf 139650862661696) (lf 105015911309471) (lf 105015911309471)) (node (lf 16711950489) (lf 104465953628222) (lf 16711950489) (lf 16711950489)) (node (lf 14093884496544902529086) (lf 6272631657866327261206) (lf 14093884496544902529086) (lf 14093884496544902529086)))) (node (node (node (lf 1204363) (lf 3326247) (lf 999906880153960516) (lf 1204363)) (node (lf 1400875) (lf 1144034161448697946) (lf 1400875) (lf 1400875)) (node (lf 8412634141899923931268) (lf 8265123232001670463546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15101304993) (lf 792723697592205320) (lf 15101304993) (lf 15101304993))) (node (node (lf 253969) (lf 3359067) (lf 1071961177267748926) (lf 253969)) (node (lf 26941189365801) (lf 12214255656) (lf 26941189365801) (lf 26941189365801)) (node (lf 121509793849541) (lf 9150593986731289870426) (lf 121509793849541) (lf 121509793849541)) (node (lf 15973761226) (lf 7305604284502109274124) (lf 15973761226) (lf 15973761226))) (node (node (lf 10256524826167014998022) (lf 116557292929035) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1531963) (lf 7379535393577343860780) (lf 1531963) (lf 1531963)) (node (lf 14295916691) (lf 134701181567012) (lf 14295916691) (lf 14295916691)) (node (lf 1108019663920054450) (lf 8191093040436098662420) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 123708011454623) (lf 14228217940) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926223028272) (lf 119860995244116) (lf 175926223028272) (lf 175926223028272)) (node (lf 999920078253867210) (lf 1103503967650562116) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 2105593) (lf 1071957876451164182) (lf 2105593) (lf 2105593)))) (node (node (node (lf 4630683653) (lf 3359031) (lf 891813892295540772) (lf 4630683653)) (node (lf 24741897609229) (lf 8412490000317058220056) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503777987) (lf 9371900858127027437632) (lf 15503777987) (lf 15503777987)) (node (lf 1859779) (lf 936845484885409800) (lf 1859779) (lf 1859779))) (node (node (lf 1433735) (lf 3375461) (lf 8191264204709729747014) (lf 1433735)) (node (lf 12953460881) (lf 1035927976698888232) (lf 12953460881) (lf 12953460881)) (node (lf 7449747535) (lf 134703462531080) (lf 7449747535) (lf 7449747535)) (node (lf 2089199) (lf 7231862344203410636812) (lf 2089199) (lf 2089199))) (node (node (lf 153933305774088) (lf 1143997877296545816) (lf 153933305774088) (lf 153933305774088)) (node (lf 855787295844221098) (lf 9150593961442522431532) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14295802005) (lf 1103475378200330276) (lf 14295802005) (lf 14295802005)) (node (lf 16712130743) (lf 7674638249566820237332) (lf 16712130743) (lf 16712130743))) (node (node (lf 11208532131) (lf 17046757502) (lf 11208532131) (lf 11208532131)) (node (lf 141300197630113) (lf 136354743648356) (lf 141300197630113) (lf 141300197630113)) (node (lf 15101305051) (lf 792710503452475400) (lf 15101305051) (lf 15101305051)) (node (lf 3514795) (lf 999887088542007322) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1630343) (lf 3522881) (lf 882806693175001126) (lf 1630343)) (node (lf 103915728511141) (lf 7379517368183718068248) (lf 103915728511141) (lf 103915728511141)) (node (lf 1646791) (lf 9150539933640156676168) (lf 1646791) (lf 1646791)) (node (lf 61029808136231) (lf 999907975236206600) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 11879587985) (lf 3359091) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578662) (lf 954875276826345512) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16040845519) (lf 1103490769752735756) (lf 16040845519) (lf 16040845519)) (node (lf 1958065) (lf 936849886958714892) (lf 1958065) (lf 1958065))) (node (node (lf 120409073901723) (lf 119856096297000) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823216705591) (lf 112162668904506) (lf 69823216705591) (lf 69823216705591)) (node (lf 16577519767) (lf 1103490771497566246) (lf 16577519767) (lf 16577519767)) (node (lf 1007675) (lf 8781541973183208931348) (lf 1007675) (lf 1007675))) (node (node (lf 125905692565637) (lf 918836587625283642) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235326147) (lf 7527172402059630149686) (lf 15235326147) (lf 15235326147)) (node (lf 12913288357932668928030) (lf 1071938082556772360) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244303) (lf 747687708834709540) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 286739) (lf 3440925) (lf 104465953980478) (lf 286739)) (node (lf 819750800901554310) (lf 981901276328181844) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 117111747289283) (lf 9371981917422762115126) (lf 117111747289283) (lf 117111747289283)) (node (lf 193520556818524) (lf 91270202834952) (lf 193520556818524) (lf 193520556818524))) (node (node (lf 5167751181) (lf 3490125) (lf 936849889374634032) (lf 5167751181)) (node (lf 11879702699) (lf 8043735262827291246616) (lf 11879702699) (lf 11879702699)) (node (lf 59928551710789) (lf 9150611993433217990732) (lf 59928551710789) (lf 59928551710789)) (node (lf 2040039) (lf 6051207673089068548108) (lf 2040039) (lf 2040039))) (node (node (lf 5704425491) (lf 3359103) (lf 5704425491) (lf 5704425491)) (node (lf 9076626847213796245654) (lf 112161729380396) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101206729) (lf 1103478675795738646) (lf 15101206729) (lf 15101206729)) (node (lf 679987) (lf 909815095591780372) (lf 679987) (lf 679987))) (node (node (lf 10805829787) (lf 12483354682) (lf 10805829787) (lf 10805829787)) (node (lf 140200551833775) (lf 123158724870216) (lf 140200551833775) (lf 140200551833775)) (node (lf 104576584825608357357961290) (lf 134703463465030) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 140204310388927) (lf 8191093041535610290198) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3162411) (lf 936859783905542218) (lf 1597587)) (node (lf 102816082665643) (lf 1117015860944044043) (lf 102816082665643) (lf 102816082665643)) (node (lf 1630279) (lf 9372062984415078187066) (lf 1630279) (lf 1630279)) (node (lf 17248821409) (lf 936838887815544840) (lf 17248821409) (lf 17248821409))) (node (node (lf 647199) (lf 3539291) (lf 999906881764573252) (lf 647199)) (node (lf 35737416572945) (lf 13690830888) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912724033677) (lf 9150621011627589025888) (lf 114912724033677) (lf 114912724033677)) (node (lf 130857051963562) (lf 747685508469276684) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 87421443301523) (lf 10201653272) (lf 87421443301523) (lf 87421443301523)) (node (lf 11585104751532957843482) (lf 9371810775139363586092) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14698569923) (lf 12349341813) (lf 14698569923) (lf 14698569923)) (node (lf 2040053) (lf 7231871355800711905300) (lf 2040053) (lf 2040053))) (node (node (lf 123708011454609) (lf 15033171975) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115691421857) (lf 136353669906516) (lf 106115691421857) (lf 106115691421857)) (node (lf 999919527894007962) (lf 1103512763877933126) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 2105537) (lf 7674728322658879438870) (lf 2105537) (lf 2105537)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7305793448880598712356) (lf 13221601413)) (node (lf 59926403915789) (lf 105563317338136) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535120453701) (lf 9371972915721065496640) (lf 44535120453701) (lf 44535120453701)) (node (lf 59930162274341) (lf 111063023042568) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 1695919) (lf 3506533) (lf 1695919) (lf 1695919)) (node (lf 3959840803) (lf 954865381221548072) (lf 3959840803) (lf 3959840803)) (node (lf 6375989319) (lf 134706147213320) (lf 6375989319) (lf 6375989319)) (node (lf 16040911023) (lf 7453232280287582666764) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805780631) (lf 1138728) (lf 10805780631) (lf 10805780631)) (node (lf 855786745484361882) (lf 105565330604086) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1728663) (lf 1103489671851704356) (lf 1728663) (lf 1728663)) (node (lf 2023655) (lf 909828289731313684) (lf 2023655) (lf 2023655))) (node (node (lf 11476983971) (lf 864791193341919286) (lf 11476983971) (lf 11476983971)) (node (lf 9445602264933595480224) (lf 139654620758136) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 15101305037) (lf 936825693675814920) (lf 15101305037) (lf 15101305037)) (node (lf 3211529) (lf 828752501724708890) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926016521) (lf 3227973) (lf 999900283486847014) (lf 40134926016521)) (node (lf 846773498580123812) (lf 7379535382582227583000) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1663051) (lf 9150566955237920948296) (lf 1663051) (lf 1663051)) (node (lf 13208400238163494748198) (lf 5534689831825006821388) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1204243) (lf 3375481) (lf 1204243) (lf 1204243)) (node (lf 101717107957927) (lf 1117004865827602472) (lf 101717107957927) (lf 101717107957927)) (node (lf 53331750412361) (lf 134700913033236) (lf 53331750412361) (lf 53331750412361)) (node (lf 2105553) (lf 720658413683654676) (lf 2105553) (lf 2105553))) (node (node (lf 981886983952621706) (lf 126453166161960) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 96111964126363120197550110) (lf 125356808634426) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 2040021) (lf 1103512761730449446) (lf 2040021) (lf 2040021)) (node (lf 1711434936395595868) (lf 720660612841160726) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 125355399856260) (lf 1026922978950807610) (lf 125355399856260) (lf 125355399856260)) (node (lf 14161633475) (lf 9150485880549023481910) (lf 14161633475) (lf 14161633475)) (node (lf 140202833862875) (lf 792716001010696200) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162391) (lf 855774099891798052) (lf 3162391) (lf 3162391))))) (node (node (node (node (lf 1106053) (lf 3178789) (lf 114361558630480) (lf 1106053)) (node (lf 8486322024707295297670) (lf 1026937272601968724) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840344261) (lf 8043645209526441345082) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101321437) (lf 104464342564872) (lf 15101321437) (lf 15101321437))) (node (node (lf 112711552868493) (lf 3293521) (lf 7674728336952530599984) (lf 112711552868493)) (node (lf 11745452199) (lf 9150611964845915668504) (lf 11745452199) (lf 11745452199)) (node (lf 59928551661581) (lf 8265123246295321624660) (lf 59928551661581) (lf 59928551661581)) (node (lf 1876169) (lf 7305586270103599759372) (lf 1876169) (lf 1876169))) (node (node (lf 116558434312338) (lf 3506559) (lf 116558434312338) (lf 116558434312338)) (node (lf 136902151184567) (lf 125355869110316) (lf 136902151184567) (lf 136902151184567)) (node (lf 8265082710607389065360) (lf 1103492969447112726) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007251) (lf 6125057704176870785044) (lf 2007251) (lf 2007251))) (node (node (lf 10671579287) (lf 12886040640) (lf 10671579287) (lf 10671579287)) (node (lf 9371810785588751548574) (lf 139651399532616) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 104576584825607806998102042) (lf 134706147819630) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1153061708850118846) (lf 828759098526138390) (lf 1153061708850118846) (lf 1153061708850118846)))) (node (node (node (lf 872488965) (lf 3326251) (lf 6494019616045590200356) (lf 872488965)) (node (lf 12550774955) (lf 1144039659006836836) (lf 12550774955) (lf 12550774955)) (node (lf 98531217785703672605851654) (lf 9150485886046581620800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6913040483) (lf 891803990382395400) (lf 6913040483) (lf 6913040483))) (node (node (lf 1187975) (lf 3318163) (lf 999907981276201030) (lf 1187975)) (node (lf 11215908654132681310224) (lf 15301640232) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 936861435992506508) (lf 16442982408) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1639370194458083372) (lf 855771899526365196) (lf 1639370194458083372) (lf 1639370194458083372))) (node (node (lf 12282175639) (lf 900803497418096664) (lf 12282175639) (lf 12282175639)) (node (lf 105016045559963) (lf 8412616112101741101100) (lf 105016045559963) (lf 105016045559963)) (node (lf 12544308438262509879364) (lf 134702926397502) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 8523817079) (lf 8781397857995132813332) (lf 8523817079) (lf 8523817079))) (node (node (lf 1008911880453079184) (lf 15301640203) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 141300197744817) (lf 126458467762266) (lf 141300197744817) (lf 141300197744817)) (node (lf 6241869901) (lf 1103512764549021776) (lf 6241869901) (lf 6241869901)) (node (lf 3195139) (lf 738678310154043418) (lf 3195139) (lf 3195139)))) (node (node (node (lf 882795696851353733) (lf 3277119) (lf 8191291207615796346916) (lf 882795696851353733)) (node (lf 11068532857727317475340) (lf 119856968712216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 1477224663142154308) (lf 8265060189303468556360) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 107598678076771388835266596) (lf 882809985133166600) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 3288473613) (lf 3539303) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 954868679756480552) (lf 12282388627) (lf 12282388627)) (node (lf 14027448519) (lf 87970326421516) (lf 14027448519) (lf 14027448519)) (node (lf 16040911055) (lf 828759097855049740) (lf 16040911055) (lf 16040911055))) (node (node (lf 12416393365) (lf 102263641554984) (lf 12416393365) (lf 12416393365)) (node (lf 105565801365676) (lf 119858981978166) (lf 105565801365676) (lf 105565801365676)) (node (lf 2023623) (lf 936838890701586468) (lf 2023623) (lf 2023623)) (node (lf 206716307161204) (lf 7305766418486741418004) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 15235113123) (lf 981884783653765174) (lf 15235113123) (lf 15235113123)) (node (lf 4765294659) (lf 8264979114614571089974) (lf 4765294659) (lf 4765294659)) (node (lf 53332690034767) (lf 747678904554258440) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326217) (lf 828755800259641370) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760605864921497911300) (lf 3227975) (lf 7305793449980110340134) (lf 79791760605864921497911300)) (node (lf 846773498580074636) (lf 9371783742546483036184) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 12175256455500754599946) (lf 9150611991234194735176) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911047) (lf 6124985642184786214924) (lf 16040911047) (lf 16040911047))) (node (node (lf 5570224147) (lf 3473785) (lf 5570224147) (lf 5570224147)) (node (lf 135802505339063) (lf 1026937269984591912) (lf 135802505339063) (lf 135802505339063)) (node (lf 12396576851988690042896) (lf 134702523645972) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 140753461969072) (lf 7305586274501646270484) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 1279072873453092876) (lf 11543085063) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 106115691405471) (lf 109964048269376) (lf 106115691405471) (lf 106115691405471)) (node (lf 1843353) (lf 134702523875376) (lf 1843353) (lf 1843353)) (node (lf 2007261) (lf 747685509140365334) (lf 2007261) (lf 2007261))) (node (node (lf 30239321546787) (lf 1144019867797536832) (lf 30239321546787) (lf 30239321546787)) (node (lf 42336097181763) (lf 9150503894947532996662) (lf 42336097181763) (lf 42336097181763)) (node (lf 140202833862863) (lf 936831191234035720) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293463) (lf 1071946882005975076) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 1597573) (lf 3211559) (lf 936853186835775550) (lf 1597573)) (node (lf 26940786647049) (lf 1008926169741606923) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 9371846811632964010042) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321377) (lf 114359947362312) (lf 15101321377) (lf 15101321377))) (node (node (lf 7527046280383705464964) (lf 3424597) (lf 891817192172601406) (lf 7527046280383705464964)) (node (lf 16040452263) (lf 918828887084204072) (lf 16040452263) (lf 16040452263)) (node (lf 100344827939109294114897932) (lf 9150593983432754987092) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040878283) (lf 6125012663782550487052) (lf 16040878283) (lf 16040878283))) (node (node (lf 1237015) (lf 1105931) (lf 1237015) (lf 1237015)) (node (lf 1116998273120780440) (lf 7379517379178834346028) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 5704933395) (lf 1103472078994309146) (lf 5704933395) (lf 5704933395)) (node (lf 2023603) (lf 7010501419716539875348) (lf 2023603) (lf 2023603))) (node (node (lf 14966579351) (lf 13690830859) (lf 14966579351) (lf 14966579351)) (node (lf 1581121) (lf 125358016593996) (lf 1581121) (lf 1581121)) (node (lf 121510733373595) (lf 1103512763341062206) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249067257) (lf 891813891356016662) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1409392645) (lf 3178801) (lf 7010555471708161441828) (lf 1409392645)) (node (lf 6862972516324592599178) (lf 900803493189976088) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13490512067) (lf 9150503900445091135552) (lf 13490512067) (lf 13490512067)) (node (lf 15369789603) (lf 101166478606344) (lf 15369789603) (lf 15369789603))) (node (node (lf 1302667) (lf 3440993) (lf 1071971072872398928) (lf 1302667)) (node (lf 12953460911) (lf 837769590141796392) (lf 12953460911) (lf 12953460911)) (node (lf 1695823) (lf 134701985955848) (lf 1695823) (lf 1695823)) (node (lf 1648378493358686254) (lf 936836692819181580) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1253401) (lf 1008889888475185176) (lf 1253401) (lf 1253401)) (node (lf 105015911276715) (lf 9371864818334892130348) (lf 105015911276715) (lf 105015911276715)) (node (lf 14295916741) (lf 134704134357072) (lf 14295916741) (lf 14295916741)) (node (lf 8523800631) (lf 7305676346494193844244) (lf 8523800631) (lf 8523800631))) (node (node (lf 2617548835) (lf 15435874315) (lf 2617548835) (lf 2617548835)) (node (lf 106115557105825) (lf 126458870415456) (lf 106115557105825) (lf 106115557105825)) (node (lf 794717) (lf 87970325561352) (lf 794717) (lf 794717)) (node (lf 3318163) (lf 855771900465889306) (lf 3318163) (lf 3318163)))) (node (node (node (lf 319495) (lf 3375425) (lf 7231916401692590342182) (lf 319495)) (node (lf 97318390292621) (lf 136349643374616) (lf 97318390292621) (lf 97318390292621)) (node (lf 13490512069) (lf 9371864833728054919240) (lf 13490512069) (lf 13490512069)) (node (lf 15369543845) (lf 936856480001851400) (lf 15369543845) (lf 15369543845))) (node (node (lf 5436219409) (lf 3285391) (lf 5436219409) (lf 5436219409)) (node (lf 1499191) (lf 954873077803057192) (lf 1499191) (lf 1499191)) (node (lf 14966972619) (lf 1103478675124649996) (lf 14966972619) (lf 14966972619)) (node (lf 140203773452495) (lf 855785093665898508) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3959644179) (lf 112159514787880) (lf 3959644179) (lf 3959644179)) (node (lf 35738356211759) (lf 136351656640566) (lf 35738356211759) (lf 35738356211759)) (node (lf 14161600663) (lf 134702523793446) (lf 14161600663) (lf 14161600663)) (node (lf 2040055) (lf 8781532965983954173972) (lf 2040055) (lf 2040055))) (node (node (lf 55528357437477) (lf 1026920779927552054) (lf 55528357437477) (lf 55528357437477)) (node (lf 6644359235) (lf 7822284278442500816950) (lf 6644359235) (lf 6644359235)) (node (lf 69825498701855) (lf 891794094777597960) (lf 69825498701855) (lf 69825498701855)) (node (lf 3293453) (lf 882806692369694746) (lf 3293453) (lf 3293453)))) (node (node (node (lf 221195) (lf 3457353) (lf 8191246172719034187814) (lf 221195)) (node (lf 4228259887) (lf 8043681219631762702360) (lf 4228259887) (lf 4228259887)) (node (lf 13758980291) (lf 8265096220299510841420) (lf 13758980291) (lf 13758980291)) (node (lf 15503777959) (lf 7010429357724455305228) (lf 15503777959) (lf 15503777959))) (node (node (lf 14161191059) (lf 3219847) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841239) (lf 1117015860944044072) (lf 105015642841239) (lf 105015642841239)) (node (lf 14027448525) (lf 1103490770289606676) (lf 14027448525) (lf 14027448525)) (node (lf 974947) (lf 738678309751390228) (lf 974947) (lf 974947))) (node (node (lf 156136825323532) (lf 837764098019508268) (lf 156136825323532) (lf 156136825323532)) (node (lf 140200686117047) (lf 123158187999296) (lf 140200686117047) (lf 140200686117047)) (node (lf 15101239497) (lf 1103492971191943216) (lf 15101239497) (lf 15101239497)) (node (lf 2089087) (lf 882793497961725974) (lf 2089087) (lf 2089087))) (node (node (lf 56628540137507) (lf 954875280248963148) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530505183301) (lf 9371900852629469298742) (lf 55530505183301) (lf 55530505183301)) (node (lf 14967070879) (lf 765696601867108360) (lf 14967070879) (lf 14967070879)) (node (lf 3522841) (lf 882796797167697958) (lf 3522841) (lf 3522841)))))))
set_option maxRecDepth 524288 in
private def p43297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x491602d80b30fc623f43e68077000a07ca921c2c501a1490607381b2a47f0f040d8523d8ad6109291dc0650522034291bc18500fe48da91cc2e3230148de079923585c61eea919c6670fd548c624484f6a45f00dc048522d829a06c23f5c0b30fd622dc47086c2a457470c4195117843a445a913c4c100b60f6c913522980b6489e2298436a22f445c8bd521da43a02ca912c8fd112213da911c05b08a610ea910c50d01a1487e0728276a43b1f9c8e180768fdb1fb4059521b8f0617a290cc78306e1485e34681eea42b1f8c05952138d1a07aa908c241056507ce0f98204a22f445c15b520f82b2478e3b0831e91d324144748710904b478c4124abf86ba2afa906c0512417055c089520980b6086c01d8072a35b470c421518180b646b445b88250406003c0029180a35b016c3ea87f7235946868d0820890af237c42b520784820b228c7c0150166463c3db4835916e20d2437c8ed10dd48160e4827290fb217443e481d903a02ca901c04d04c648060e481e8a3ff1f9405951fda3c20ea28fdc2c304e546660e39198a3f3054c19251f7a3861f72114c329045145b6032916ca3eb0a4c1cc51f3810208a2415c82b23b547c68ee88f6a3b71ca48ed482b905623da8f7c2ab075147b61ae83a0905723944158220a3d7244c428c90510a147a602881c7058607a28f3c89910ba1f828f2c0510225478e45b87dea30b02140718269230947864798862a3bf1d8419247598eb21dbc478890512054776472882aa3a3021c8e8475b8e521d6a3e3c7c7114545b6148916ca3b71cdc3ac48a9920a22a2479c8f511e547663f580b2a3af1ca439b875b8eb6146c2da88f10a722276482889ca3ab142437b51d383320e728e8c0fb02e1473e1668367065947360709172921f24444879158a397136c06851c989ce18228e3c063033a0bd409e48318166463c418482f91fa20ba8e2c39f056d20864768820a38723b43e851bd80be08748de412780ba049a3ddc05d0f75213e488884ea38303a431681b8a35303341ce47dba3521f6a8dfc831235346a415951bd807201ca8ddc8ff0fb5439e388876f21ce239a3e5c7290f9645628d8c8ff106146868d08820a337017c8d8481d8fc623f43ec47c381ae092c15947bf90fa02cc3e187ec8f6b207441287b50f7e1f3443d919aa3731f9c059519ba33601da8dbc0b3086e1f9c8dac8ed10ed46ce41288b710f546c60e18204a35f0f6c21e51ad80e6000c09251ab8fb646a647f8840a34f022c8d2c4d501a1468e8d180b2a33f467c05947f391da1fca8d1c7f3234323b43f3519f8fd2442409247bb81661f9c3dd87f30259467605987eb056a21163df8844a337001c21b5173810a45ca3f7c8fd0fdd462602e9188a2eb01cc05991750f99466614e806505e6083a402c8df100945fe8bf881ca32f060c092519591fa2072400c8ff100121ce47e8872a32702cc3f387bb10ee10d28c8c0b31002463e47f87e4a31b0ed41cc518b81720b228c4c0f3230f02cc3f387bb0fe6049a8c2c04d0135460e07c813c8feb1fd446f8822a303049403987ef22ff23f43e6517d8f7e20920f9c82501661efc3f541eb83d600740f9416f810e05ba8bdc1c3040545e61589177816620fc8bac8fd0fc545ce025809aa2e302e405d839ca2df019414e916d838e083a8b5c547023145a639b91630f0d459e00f803103d1436e3c387cb921e1f2c480c9010edd05ce0438172872f1cdc86d4395872e032c1ca484d8f421b343cb47c98f9221328b2c1d103a61c9a3e3c7c711f1458e48787cb11de1d5a8b0c5bf0c1d457e09b830ea2bb1ce43ab515b82c205e28acc737229144f689e884e8f8b23cc3e288630741455e15283a0a2ab03a40db515391821f1c43283a2a2a343fc01947898e7e1e228a7c3a305d2453642f88479222211a8a5c89d120a22f28a4c7630f11451e0fe82e6a28b143437b5143901e227e47a889e914f229c488880aa2831d0c3cb47fd8f8e1ff289fc911114d44f648888eea277039c16451398f8a212c17451378b2223ae38888ab11ea23aa89ac2c7057e0342899c299047d44c62e58481096944be306912d91e623d445f512b8e7e0d841735129803600bc2125127839607241a651258392098411f512386f20d22890c5630aba042a88fc7730ef617340da81b303260f2a876c3e921d944760a480f90225446e089802d03dd44661599117903a23f441f511586a60d32889c7a522230d543be510f817a03340d9510d80ce1d3c225510b90f2442646f87f4a20f019c26e9105889619ee339867b0e4d440e395865922031dbc46588f5120d43fe0e581cd0e4d43f63b090fb82b2162287cc4e701a143de2e784b8a1eb176430850f382aa1622458c8fd116143c62e784bc837702dc06281b6836b06ec05c81b4a1df032c0db50ed8116137424346318c6218a43be46218c4218643be50eb81160f8c875445d89ae019c22e83e1089543ae25084d5090d43a63b783a11206241443050e792222402872c1cf047d438e39487590ca623c4464c90511914386129883b8ede20ec4728908a1bf173c3be45978eca17842cb84cd0f0943762d98590a1b71d643c390d991de435e488890ea1ab04240b6475d8e521d72869c7290e761d6a293c5250a4e00ca868c767059a0d6c19550cf839e0a5c10b50cd83fa08823abc7290ead) (q (ReplayFast.packedGroup 6 0x48b293fd309239a012c13581b5023a1ccc31850cb807601da863c64924fd431686384c5099e4312863d0cb0986431a985c6810d0a1c9a984c0e70096027408e85d10e660f1a983c0e703614c1606581b0a60709ac3be53018e9a1e5297fc3ed07d61c9a97ec87d086920c60408285065220c297dd1b104594be62e784b4a14345fc1024fa19f4242821e3c3c7077e1df297bc4d708954bd64108202a5e706440d852f1837e48248bf8202a5df118422552ed80c6067406852eb8e6207aa974c62303714b9e1dd877ca5cb1d2c3d185f30f3148b60c8922ca5c71bc43be522d878248b28a6d14d07414b8636d8794a5bf09ac04d52dd8d8e1aaa950c2830386020402f91b923b2208441a92a0a5b716cc3e0525f80c6497a37ac6f50ef94b6614391b8a5af033c28b52d58c4606da969c7a50f2d4b460d08392a59f17443be52cd8ec21622965c39b05a60d32964c37701a14b1e14981a124a943e60d090f8a58b0f5c21a52c38d920342960c05508494afe90d8428a57b0c1c17f8726a1f30a8487c52bb8c761ab295cc65d0e4d4ade01881ee8f7b44243de52b589ae145a959c6ef0ef94ac6136877ca55f0394258809ca55b00c421352ab91861fb43e6887d00ee4aa60038434a54f237c3605295a52a0e4a952c18301e6446a951c02303d14a86101822d05be4a7e1938392a457091401b922aa53b43fc0f8529ba38601da94cc4e507c2112a94bc3b303614a561508794a527080c16f831aa5230f5c21b528f8482026a946c3b306354a2e3a58794a51303e409e5287830603cc093528583d207343565265809a0384136809aa4af1e4c150839aa4a3440432b524f8cbe10a2925c327073e0e4a915c22b245601ca91bc0e9036546fe13d81c1237e08aa917c76f2453219c1d1521b87ce0f943935215830e230a8e7c7a30e9617cc3ca51b381d2145a8d7c823221204b28d0c0e5013545a63a98312a2371fcc096430986121c7c1885117a36610da883c0f30259207603e881c83e7017c0f9510580be468286ec0672209244606f9250921b1324927490b84fa445a3dac0610f6924261f491068453020411449078106492a482c4d32435240e144923691ff132c8d747cb8ec61f2a1cbc763072d23f6028911a91eb019c92b48ed898648a2472c07d245d238e3b391ce91c31d8c8b447898ec61e2203bc05b00ed01ce02d807280eb016c03a407980b601e22c9c7650b25163e3b2858e8cab1cac32a46578e56195a101c05f0405024603e809084570204115416380fe058a21cc061087110de030843688e7020c239443580c210d221ec061087910ee030843a840f017c103420b80be082a102c05f0409082602f8208825b0174096412980ba04a2095c05d0255049602e812488e3020c2384475810611d229ec72d0a7914ee396853a8a731cb429c422d810208b223bc08308ed1e163b1878486571d9c19545958eca16522c8c7650b21236e3b290dc86631d9c198432f8ece0cba196c767065914de39685368f0f1d8c3c3478b8ec61e2a32cc72b0cb1194639586508ca71cac32948d9829a4992425c8f510951fee47a87fa919723d446548d5920a2362445c905111520e64828838901b241440647b991da1ee240dc8ed1035230e47e92148f6723f43d9488191fa236a434c8fd1101219e434886690ab21a442a483d90d220f2416c8691059204e43488128fff21a43ff48c191862302456c8c31159228e46188a2911f230c447481191862042469c8e511a92236472888c90ff239443f48cd91ca2332388c9110e21071648881c491732444469485d90ba238a45bc85d1171226642e889890e3217443846b7916e1ada46fc8b711c122ce46f88b28f6f23fc3db486d91fe21b240cc8ff10311dbe486876e91cf242c3b748d992061dba40ac9090edd1f06483876e8e23239c38846b791b21ada0e2c815038900563e080148f7b1ef400a47b98f7200523dbc7b700291ece3d98014a5070ca40c2828506dd45ee02f917aa32f03cc02e9196a2670224899512581124492243c08b090d028e04280a2813f021404f420f80ca083a10bc065042d084e032821284230194108421580ca085211fc089047d439604490e48897019c225413d80c604f204ec0850139026e042809a8143021405046618e6219822a4c7330a91435604390d482db021c0b6416b810e05aa0b8c08702e1433e03290cea5031e8c3be518380c606440a6813c829306440318149230549fe32380328fa31f444768843056d46f606d91bca4fb0d54137527b8cbe109a93cc1950c3e06ca93bc27f056949d62a2811ca4e71824938c5290b5949be363926d8f421e6a42cc8b710b10f463b9877b07950f261e8877507913e8683582e31f41222642e8888a4d7136c25c5269805e10aa933c08703364952932c06503220be409e5263838e0a7c930c0650cf2084292fc19101a11fa60e381ee816702cc3f488df11661792418c8310459497607081b0a4b7136437b52598fd202ca92bc0eb09ae034292ac0eb24a71364068481d903a0242928c45309ed21de04087ba8fcf02cc3f388ed10ee488a912c8730f991f8e05992250fc5493e02d80830f7e489a926c80110e9445e02d9116a2d7014c8b547e58166220c3f2524b87b611da8d0d1a1016545ee141917aa49321d4441c8ff1105491e044828f01a1) (ReplayFast.packedGroup 6 0x21c1dd944b288e3f2c751c085010e091c1218ea2a88f0eac0b0944728922792a25c3ab0776090400c802903d23a740b09443288e51261948fbe9d8b3b14122903ea88f509ca22d4351359253e4a781df13713c0e04580850a1212e2758c08b010e17bc2d549e58112279475881751e053ac604280891d61510e0448fe8a883022c043877d0e2e16b44d6808702c234720a5c08b01121acc0a5543fa0763e1c1719030a87b146c29c54358116021c2e49434a8774c544eb5439926204444d3543788ca112a7e5cea104963f5274ec0850112021c74e8fcb048a3f32a1ac5230b595046a0882e31edd50ce01b8072a8631e943cc41498292009c05f813d0afa2712a08c0871f7127de9928274939f20544668650829302fc013941102920d6409e808b0112273c4fb8fbb8dce1aaa4fbc77b0ee60f440a683ce93cb02240438fba939f264c0a489f313ee27941ae89ce93ef0d6c1b389f6a85f289c1b389d6a3f718e43934a0b84ea214e00c802903dd0ba6042808923f5052e95d8a0a829302fc06089932822214c0a4839d029650bca1485b1023e1ca43b388d50ede212442a832d02c20ba44eb54298116021c29485fd0b5d3f763b388d4829750444c988530296047c166941c93e7022c04492dc82971dec0428089283e47ec4be4149804e02fc09e89f30ef61dcc0a58149079927ce0138fbf230602140438fdc85d31cec1744853931a02fc06083931326009c09e80b50116214c4f99315036e3efc0a5900e9f7f02140438eb79d6e3efa429c73b059a047c42954119326009c05f813d02a250a40a79410a85f0b344c654298ab61554a118993023e275c4f987af059a50741ac83670f32289aa0ec73b28513ade78481751d6d27ce4c989d7023e50744f9542d90a22122a15c3db278950460b09410a8530ba43ab91398f9223ea429c161065a44e44295427804e006408d541f81160224359941e8f9717541b387caa84b17642c854238116021c9385421806e01d48fb88e4a83f4aec4ef541d8e760b341ad914ea8370d5416183d2a6c34d843e05419a72614daa0bc77b07a5505636386f6a8271ca43ab88f11192235438286529fbb3f7476f81751e9150460438fbca81f0a5c0e7821095ef0a44a034adf95ee2b9c1ff8adea81b07540eb8726a81722a445e860ea813020413d91d8a80f071c108540589920f6c21e924908ed1ece02f81bf0f654bbe1f092eea807039c1e082c8a80313341ed93ff8cce10f29fec66708754fee04184cb11854fe6144818d23714fde06b8dbea7eb086c0df81e0a087036c06e9042a7e706641a1816aa7e31cf43c353ef81ce4fb60c980d0a7d7039c9f4c19501a14f9e7a884551e954f96147825b27c7072411f53e1a026423484f819305260ed41c94a0787820ecc848490f921e23ba4fed3c901a2021c1a649f993fa27e42008a0693fb100c1fe89fca7bf12342458e80a7bb0c8c0c9857503714f6e2728794a7b303a40708e869e6f09f41408f36a7af15441f687950d02112a907c3b305be483a9eac58d08e14f4e0288118a7a31a1c10b53b180824ec29e7c29307254f3646088e6a79703742609186a793022414c80d0a78f03c40798e70a78b1edc3e753c390c20e8a8c3c05d230d4f0612281c323e54efe02a93bd8cbe07ba9ddc05500654ee63d18794a76f190c3a88726a76b0b041aa809704e54ece13d81c1048608aa9d8c48d275f092c3ed8090885b137421651a3a34604aa9d6c19906860a641c953ab868644ca9adc5bb26b618329d4c56b0ae610929d3c37305a60d1a86cc36721a643648a453a583fa41929d1c6370ca54e864608916a73f1eac3be539d8b9a1df208ec0fb02d5045e08e801b022d4e6e14d9124885b0fa422544238846007c21653998f4e1df29cbc0e5013d4e5602784a907c610929c9c8a311cd4e462ec85b30c1d4e3e44e88c90ca24e363858536a7171704201849ca713148c2a4538786ba0cba9bdc5cb0e6e18ec24085a726f61a9a9c2c41b0a914e0e44588bca70304dc9bfc7530ad14df63a9830ca6f71ae42ea8784a6f3106c330537789024c529bac753026e0c329b9c23722294dc62ea85a8a6df18ec353536d86b20d229b5c5cb0902169a9b4d12d0ead4d9e2ec8592a6cb228c47c8756a6c701fc04193370a3622ac9b0c89f0a714d7e14c8398a6bb23c43ab535b917a22fc44e88f30a721c043ab535987ea19429abc63f0c7a00ca9aac7030ead4d4e29185a6a6a314a42d45243857a490a9a7c3530ef94cde2da9336a69b1b4c068534ba3c20e8a9a4c74b0f314d1e1ac83a2a68b213c4055343846e1aa29a0c237068d4cfe3638796a67b16fc03f807d02f54cee4798756a673136428a80d0a66f146c2ca51d385320d0c8e9533580be21ec8da917d2372002c1025333810613344615331810a0384068532f803607a2996c5cb0b594cae027809ca6530ca41b852d581d24b52993c437244a01da929c19501d2494a885c05d11fe442c09653258e6207ba991c6410d4d3bb601e8451086e489403a4eeb9dda199c7755321804205b298fc5fb0a52169a98ec197020205aa98dc74b0f2d4c660c482e3024948ae06d821d0506070c91553178cbe11ac21353158a52171c2f585a6a627063c0b5531181b2010c24a8090a61f05ac0b781090b4d46fe12191bea61b1f3403b522d81ce))) (q (ReplayFast.packedGroup 6 0x1bcc05b8017004607bc0628021289a0de416e87270c6a06cca25896112ca25b44a889570e5a146c3a08a1ca89b1bcc37280b7002e008c0f780c5037225aca25c0651c2a51247fe496b818a02dc0dc896aa893087410d903ca88f004c21e5445843a24b24b5c025002e10a4033806512b625844b5896d080240a47ff86672041510e0338e4d043a4232a1fc017004607baa1dc0c9004a128ca18c59f090d27de3bc89f6a85f1f4c43c8453086a001c03a542984fa4cd2a13c27d03e51ed63da8204a29f060c0c2914ea83f0b4c1a98348a82306fc9d3c28b04094e6e27a929ba5362252942c4e5089549a632086aea43319fca0351378f424b82883c0cd017a053c0dc50e7895242c61f18486a143039c1da861f036d41663a68796a0930a0406b91b8910f11cc35f88df110d40c62c681629ff3063414692189fb3060c8834fd580ba062c8ec4fd181c2026a7e5c52b07e21c9a7dfc28304153dc60c4812c9e07172c23c931e855b0184333808303860ab41028eb19d62209a156c2ad1dd308ac41b8eb190ba1afa156c2ad12ab255435f4dff884201443304a3ba6961d72519c351274d28a652d81111755289e08889a2944b0194108802901a1288647888c90ca128762dc8765059a058489b48a7914e05ea50dc3510ef9285e36687490f2928462908a0f8ea61c9a4f7c6b113dd28363d89110940b04dc3a9857b13e1280e3a6837f286127c629485a7085a15a24f7c3ff0ca1278e0c993c893bf10049c745358e1614d432b49db8c764aec9cd86a693af120425d49d58c7608c435449cd902a223424f458f8b6617642c74987803649a212cc6b303be0aac12c497f86c20e8a4afc04f014525668588e5508a242e249ace3320ce1144834492385d205223e5d0a100ed0f162ea861082971ca42df875882930f140a5897f139a05240608085003200a410789590f9607e40fe89f10d1a27bc0f681df1c523b0c06a8f8b010e3f3c045904913e2248c4e680c1017e01ec1719045073a060c3bf86cd12be41323e5c97f0116021400c80890052416c764906b048a091c82e90330de607b432f84b720da419c24589ea829724d42ba89350f96052c1e289871402022c0428089010e283404792bb13ae275451249d79466283406080bf010a00ac00c94350b8e3ac450d842b073a28ec20183671dd124d60a58935138927560b08ea4909b1d2442649d384963b4a4c6c1df0cb124d62b789350f96052406080bf016a009c00c857d036604546ff898c92fb25f474d848b1d2925f624684911f5d24d60608029041d1f2e0a589e30f9624d44eb87ab078a030405f80b5284650a42be877b073a06cc1e6494fa79a183a49ac0bf016a009c00c808702c215bc2be89d5126a06cc08a81111df51f2e1e2894f02c21f2c4be494f811650ea0a5c3c5011625ec4ef814b13b6253ca1d89d50b86507c394876702c21dbc4098a0113a6023c0bd4a018b9e3c0a4a7d43513ae05843e5c08b010a006404480871fae3a9412392851f9d052e0a483c512f6052ca228729018202140448029010e16e40b082cd0ece3f5c7528f7304921dbc42a832d05c6083c7e94505835a0f4a0a5c9df136a25ec1e2894f01160214044808702964aec2828a1714021acc04785c51d4a05845078eb10b561f2c50e414b92f60f144a785c30a0a0b3439d87290ece022c0428089010e1aac35686b90e4218d42d6814b0d6a023c75286c712020584a178a2721ae1e1a282c08b01124aec042802b003214124a7c97b13be28142e785c70b620b3439d87670e520f1404580850032022401492bb0d5a18d40f6814b011e253c761414b82962804873851b140528162d882cd0e761ca43b3808b0112284450285cb1442146c95d86ad145218d435990e6940b0f14502808f1422022c042802b0032022495d8a290856100c7704a37914614da4efc5bf12f61ca43b3808b01123a8c7b8873b0eae23c447788d521ae1acc4f986ab146e277c7ddc6b90f0d3dc62df8729283e3b6646a8ec591e21d72751c08b01124aea4f2c5c71d610f161e289e48a0b12ec25c850508513a7639d8e318e521d624f2c2e912f5264e0428019011200a40f78274931b27947df83291d39259e042808904e50ba61aa82e8878b0f144c9495f899a1faa4aac8df23b10f160a480850112021c1e2898d1c6225544f29427286a17444b3895f02c2023c750495587820ecc4aa816112ce05647514e318052090400c81e91c620304014820f048202248188ec5206e08747124ec58182500ca214e31818200a4107824101123b14718821f20b2500c7fc4ec58182022410d943f28063842751c0bf016a17242e39427036627921cbc72906ce0e5a4efc9df06ce28da4c6c08b01123eec4c64e9d810e50447df498d878a1dec3b980c1017e26341e78dff93e60e724c6c241010a006401483b3131a0ca476c81e91d89263612080190052511a1e2c149003200a47e583c1076626344aa8ea31d3a4c941e24955818200a41078089010e3dc47e88fd51fb237fc1718954a87f086c10c8e3c92ab08744aa4ed9848e090c76c43c5877a0f143be498d877a0f141d983c1018200a410782410116021400c808903d22634a1f83292576253c762543f8482006401481e9011250fc4a794418e621df27e5cfcb0f5e5102a23cea303d23a727e5c0850112) (q (ReplayFast.packedGroup 6 0x423279fc0671c9a018c7cf814100ca41a490490471c17197ca1f42698cbe09a40f649519f8605d475d41f994721154199844d126e019c0fc813f1c16396c4a890209c1707e409f8a390666031405b81b309df019c0318f8102823c320fcca3908aa0ccc27784f3089a019c01280171c1624b42b881f908523cfa0fcc1f908aa019c79fc159204107e6033806502b207e48004efd8b9624a20fcc1590cbe196c033806303f23e024a0c91d118507e60ac87310c96019c4a08efd04823cfc03380590f9a1f3c3f78819024e04ac0048003001e03c44618f2303f2078a77ec0671dfa1f3479fd2091fe53bf6033805900461fbc093812b001203c407982e311863bf47ab828327563cfa4a0c15900ce008401180ad0312060c80e8ff31f8640b410d85530a964bc439382df06820b72496c455066613c42268937128a24e43ae88f111ee23bc46488d321ae24b44a08589128f14842e89384925b24b44a192330d721b344a393218e6e1e12496c7390c6e19bc32a821b125948ce03380650e9e482e320868a9cdb1db42d885bb0b6624ec49e85210a92106c4a086510c6a18dc4a186c51c7712043534e0b926e055c4a28df98eba23e4460916094730ccc0338a3902b2386a51cc0670666031405b81b31c351efe3df843c94330ecc0dc495182ae151c2c4433389e613c4277845306661ebc371844d0f4237e47058a1912a238ea50cc0c5016e01947198e0f13c305640dc49518a5225442d18a1892a3031c062806700c639b42b486670ea61d3c1cd895113c1286649b8025002e482c2b884290d1a28643338e5502b2388a50cca3914324c9c3ae520b8b16031405b81b91c4638741ed9401249211c28c4c35d22b1398e1458667110f0f6c4434e3b889e114c06280b71c964c842b881b91c31382e22684f309de114c22783330ee61ebc3d086e31bf2032406280b700ca018c9a892731c16392c71a8df31cc6380c990828b0ae206e48c44e0b818a02dc0318e0b0ae206e471d8e23051637a471d8dfb2313031c062807f01e6060c48187bb05be0e6c70b4e3b80ca383a705c025002e12042124df981920314032806300b2182471d8df91cda0a2c33391891c1601fc0c18954a3130324062860900ca38ec736866700ce018c8c48951241615a43a9874f13c1482e033806500c61c7439087250d160c4c4f05189804203140b980c700ce018c1a1839b0ea615a439086a88667113c22984ef09e6032406280210666392c7309321241618248c4877f00c637cc0328e3500b201fc0c189031cae1e4c731828b2465482e01080170a4617249058548a8e3008400b8112a643113c229844d21fa38628d1c3db08e146260b68e0291d7199c361433388a613bc27884f3089a24dc032806328e2162409f833311d638cc7298df128de51ac2fe89291c0224ae0c1918891d751c4226893709e613c4277845306661d2c2c4813f004a005c214868d0cb61cc487e8e210a9617f439382cb125201940318e0f1bd237ec47581831206462470b828b0f26388a494c0c5264123ae041807f1256249c49493370cca19a439687650a3623aa199c3331ca643f47104333926e162401280170852196c39884250192031c06280630042152c2a986090e4e172c3be91a306660e641d583af0236056a8d1c589027e51f4032806300b238cc6f8946f1c9251ac0c482e3234551f606480c50c12152c0128017084a51f41698481018a00840b5932ca8fb008401182dd06a20c72a3cc0c7018a51e2993c8f911824c9aa3cc3ab073551c62a1854728e2114ca3c893728f715c419254798e661df406280b70042005c50d83bd06aa026c0b594779ba651d66df81751bf551c622784530e66031405b8021002e392c2a385431bb651c43d78a1b0efa0d5404d816b1b9205d47005473818a02dc09f81b928a151c606280b70ae206e470a546f80fa020c4928dc90952393aa36d1870ae2246aa35c28b04fa39543738e40a8a7518472653278b76183a8c7c013000a4c9a49bc7610ade24da436c03d00ea102443687ce931b1acc4c64937a31e15f4a2983110af2019c0128017126e114c22a8695085242a28c7c5791336514c01280170afa24ec34a8429231e2502a34c11903665142a32c06728ca519e22984551eb1519603394639bbe113c6ee518f8802392a090c1230242463aa30c45308aa42a2a2fc7cd10e610d2a2ed2090f9a08044614eed87ae3bb2a2dc69b1335516603380651c6e40d410f9060a0c7087c8315457a35a0acaa2ac21d12950c461889453827e15bc72d87611f4a5146031944f9c2a3c1c0a08f7aa35f46bc1054fa58042005c08c4f5382823e8a72dc0c5016e06ca4a8c0631bf20b8c72d49339ca63e940a08f52862315e4a27875f0ec225440328063004a005c2be856f127e251c49b893b0e7a16ec30688bb21ae45241ac831112661a544968941085207f42009066a89f15f43478942a89b23042df860ca897219c48c4a2781e2461a4a8c76112a1287612d82c892db0d441e7496b944e24ba4b2c2d3062525462bc856f12a1256e033901292a315f40338065004a005c0118695085207bc4a890b520da3944856904b08a2086c4ad4951802e008c3a1869503de1a3c3cf872f0dca1bcc8a087950a9617f44a8837f12d6255ca248e29043239024abc0651c66417410f903292a3) (ReplayFast.packedGroup 6 0x133c496844d08a63bdc20d895b0c163cba4adcf3112b6018c6e8818b0912031405b80591ece037c6e98dd902b248fa798c07d010636ec2548de09def2584229892d089a009400b84291ba605642b58e5a92c324b4309806712c23ccc7b18ef70c163cdc7864ef780ce377c7a2876100c63bdc0c584c501ba0194798844d00b2009400b8f5f1e7a46e43f691c3104222647ab8427091213e27abc65f1e46086c0df9209040604fc78682df05c60c7c1d98f569ecf1fb444c84f89ebf162c0338ddf1e8a018c77b818b098a037402c8f5f01650ef61de81b09ec306fc1014f5f816e019c00b807d01063a0c7b084a901393d1603280671e6209f41458f450dce3d9a79ec0c900ce01f40418e8321ce3d82799cf3d12593bce3e3875c92d3019c03187210e3615a24b0c92d12c23cf4033862d1e1925862268067125a184c06480b700c6145c2508f3d1dee3d840c584cb12c215c40338e5b1e19258603380c9016e145c79e84af1d061d840338ddf00fa018c77b80651e6201642c4813f290a1bcc7a2492d80ce5244a45892d1bb63d7c70a492d9de624b42268025002e524421483f521423e9434a86f312ae25844b889690eba16ec7994fa58aee3e92779c92d089a009400b9491084a12bc244861300ca018c02c8ef31e5a39f40c5803701aa428478e821b26b6523aa48c92d0a8e3c1c31685711cb5523e3798f40925b019c4968547291b376c7a684531ea124b64968f511ebe405a496d48d08a624b46ed548d80ce522e4968f4c9ebf05547af54898e4a521e38f8568a90b036c10e827d1186461c3e6800300e5520e6d5948188aa3682a3fc667282151f60e181f2a3370a0c8cd5035a89a036c0338065206a3b3401d9455849623948fb8072a89b0a9410e9458921f243c8ed415382a651c2a1ec5cf084950a61a9816aa75702dc00b809ca6b709f40df824b26b54e1605b801701354d6e40e809108661f74993c82104094bc610c94269e9f031c0118241047e3d3c6e082431b893d3e122824b1c4939a601280170e661cc42144a139cd212446e749ff85a60d224fcc9f913fe0ffc50947fb8b6a50f2309c6131e9e1fea842c56b1f493dae80b845320253d96810845320493d7e2a38fa49eab430c31690269e7b151c79e4f4f8ad624b279ec1571f4904562a3815702293c4e34684289bcb086c82549658ea62592309c61313611fee7a787fb00ce377c3098f3d0c261fec0338de51ec63d3c2b880671bbe51940328f31089a42847898f229e9f1fec0338f650c3e3c32799c8f1113a14f26f2c0670ff63d9430d86130ff6019c6ef80651e621bcc7a18f448ff71fec2288613089a3794799888700ca20943798f2d1e823d0e10e89689e6711442298f331eb93cf649f807112d13cce7998e0b1e493cce0328f351e27086c4b44de58ff6114c6f28f6b0c5a3c4a6f2c61b0c3e3c423fdcde50ff615dc6ed844d0ae23cbe87e8dd28ff71fec30f8dd292b701946eb828b04fa379c3738dd88c27182c4ad86131bb61fec0ac8dd29e2b21e48da91092372002409347fb9cb6374a309c60b12b607e449b8613117e23cc3fd81470cca055c0aa8e148ccb1d744a240f78de21df41dd832481eb09f402c91ff23b2509c3db917d0cd2199407a80f704061c4409088ef0eae25124aec0c5016e06cc812495b92ba256c782c15728e13bc631b86509cc71ebc50d495d83f2257403280671e623d8c37994551e8925764ad81f9089a114444388251eba398c4ae8ef1287e3c92778c0651e6a086c49b92f112e1278606280b713c125760328f35126e106c32f8f25043625c44ae875d0b7a44ba731c44d08a2221c4128f5d00ca3cd449b90a11e4a086c8424887804a005c3998731085233f2412c0c9016e145c24486f30dde1b9403280170046398c7978f5f1e8620944438f5b094612949598a1b1d020d4c0dd8f33049607a4790488780ca3cbc333828b09a2032405b85170912221a412c0651e5e3d7c333828b09a2122441288871eb520960328f2f0de63d0c10e80db1ebe0a2c24480c70046128c25292b31d023c1411f8f3d048a466c41288e49cc7122437984a1095e12b49598f151de2398c79bc1591cb53c1606280b704820d540db8f051e67036c10e827d056621048dd88e51ce53bc606280b700ca018c02c80211e563bc47998e7701b63cdc26480371e9e09041aa881d02d606dc0c18fb89e9f031c011823f0d553c5606280b700ca0d440db8f011cc7398c78a4f0f806e45d2731ce631e1d256e0fc844d019202dc033806512b63d447a68f2d0a2e11442448f4b09421b947a78f551cc71324731495b92b648ce0aa8e5a92b7113449b9233027e256c22885890a8e4042919c1f9126e48cc4a292f18eba513447c528fa16a493e22890aca46715c449650a1804a005c9274957a892255a842c97126b625827e1d429001a10f279fc06700ca41a43799442925b008400b811a83f3113449b8067066607e47269461125a3d342a390f3202524b60fc806706663934a3090b700c63e7c032906909e213cc062810d028203c479f87cd0f9e1f543f791bb108a4c6484f8fc31dc6421449690a102b524b6199806703f239340318f9f02820434496508580ce019483480b7002e4234a21827d205b4a3c1594fc380ce3934062802311ca05d412090131fc24eac8509085048a)))) (q (q (ReplayFast.packedGroup 6 0x42d403290690baa24dc0fc8a2d1c0a27d41ac82e3061227624fac067211a427c1da89f5074f0e9c8f0875c9c0b2594034806300ce01b47cf8141089a00e41fb89e1216a17540fc80651e8641a24f0c06300ce3e7c06480c5016e016431684ef0a2e1b9477184a11e7e1bcc85c807d01aa42cc039908d050213343e687d5118621140c582b7216e0e7c96a4939a47a145a277c0b7002e12bc04e406d889a3ccc734806912ca0fdc277806700c6056475d8e0b127205040368fb11f323e344f08fa91c0a281c74b4e0580c6019c03281411f26056401c80b700b201f4125927927ea3ecc40d84c527f1281e06280b7002e06c40d9809b0c4e28324f0c159018a02dc94b493992ca01a41fb84ef00ce3ccc7058e050ec2056401c80631e6a037403987cd0fde24e4a228f9901e24c64503909113c23cf430f82df2136062c092493980ce382c3b084ef007201940318f9320c203c4031806700ca3e4c06e81591236016470280730f9a1fbc7a2907504fe062446184ed098224e481a84a920f53d16031806700ca3e4c0ac83b31e7a278416f861f024a062c83f4f3d87660c7a79ac96507ee019c75d815909de019483e944521313cce1fb80c5016e05640d9896500ce0fdc75d81592906031405b86271e6318bc782c3bd0ef93aee06280b702b21ee631681b289df0f043b0815906490fde4b2806900ce404c782900b07ee4eac0338d3b1e5e12c4259902108aa40aa1fbc0671d7603540318f8101e20194800810d09de00e406380c5016e00844a8816b064e1ee480e818905120b8c98c92390fee086c42c8ff306de0e7c164824104b60fdc80247b9804203140b58327018e02dc03383b127e6401490383f780ca019c80081c30506035403e844d00b2009400b91f3106620d48e187b90fbe48244728ff309120fdc93d90209e0b01a403380631f0203c40329001021a259427780c5004246f413e87cd105e1fbc98c901d1e0a3aec4a893f302d6401419393c09e0b01a44b28067021a13bc0329001237a1f54422827d043a036c05b801720593bf60338065288641a277cc54308493bde2e584b89deb031c062833707253bbe06280b70042005ca14809a9cb33bf49594e3f9d9a386e25892b29c0b5134033945904364102315c6250c5537de033801700464c946a84de7802e4a8a4b2c06700d239344b28e1a9bc302dc00b82630135377e04081c30f6d259603380631bea03c44b24dd38efe0e6a4b2c15900ca019c71b80631bea031405b802124f206c40d98e6707820ecc316818b1c8a3964732827d01be0b8c26289030f763814490896502d52096062802102a70cdc0b54115804a005c2e6943c80d304540a980691e6e374a309c589055b1744290854880d303240a980b7089a209428b811500d2184c033806500c6016400b8cc11c9a38cc6f88e4b099e062c1eb86e50de651ac4ac8e410cce10f443e8d051b924abc25292b31c9e4e1415682651c7d209608a806900ce20947268e4b089e3942412c069022a3c144124ddd80ce374670c8e1f089e386a681c07d00b209f406b8f4f22f1054e08a806900ce340c6e88e1b02a6377a6e8cdd11bba054c70c4dd19ba218b46e9cf051ba53746227882502a6387a682c07d04fa035c3f64d03822a01a40338e4d1c963854227862d1ca118ae315877c93f3018c6f98961889e37da4aec44d13f12096a328de2822b0454412895d0c5a019c7868f052025257608a895d00ce3cdc7828f0c92bb04540338f4d2466404a412c82508aa045403390b51e0a3d8a496c74f0ad1221e1258090904b019c034811521523c147ac4115904a045409f845308a201a44ae882508a201a43168f0b104a045409f9084904b045409f845308a201a42268887027e396c808411588a6114430984cf00d2019c0328059125a062c08a928f20ce1b9437989592116199c06d821d1f86521208ac44d00d21144229811502ae15dc4124115889a01a42288453022a221c284895da10a3d72443d471104b221c4128f5c92b7179445b87f8925b018c7ce8f051de90456229845100d2113406480b700ce24b408a81570aee145c947492d9e96221c7ae88250c5a3c2a08ac45308a201a42268115210a257208ac0c9016e421428b4069889a009400b8069084a15c400b844d004a01a44968761084a14fc30985d500ce018c2b48753064101a64968021002e04544ad8dd100d214246f14069925a1d84309896112b637446f3818b0b9e1224267844d1cd201947778de11dee12bc2548f351a0a340c7a38f6901060f6c0344ef79d0e18b47394de1889a39a426784890b9e379c0c58eef0a1237847a34eef9e5e0f0c3798e87006e035477b4de780c63be43168eee9ba3256c3098961099e24b42268e6907ea01940318dd10ec2209477c8f351a0a340c0c58de71d0e12cc2548f6907b63cbc7a3808300d309f410e80db00b252148dc813f00d246d407a843d001e07fc3dd4f2f818e02dc1e182c90de24c0a6f3c44d1cd20fd44128489006e03546f08f471bce3bdc1e1c3c325cd3bde0328f35018e02dc02c82c90dce09047b6828b1039379e2a190fd1e21378606a803700ca3cd402c80170046087413e935b103a3c94120865f03d9374626780631bc6374479884a1095e062c6f08dbb00ca375c02c86e50de6379c6ec9401236a41224adc61312c2) (q (ReplayFast.packedGroup 6 0x1f5442282b312b23af4705808307b61ecc756495981e246f43e687ef263200e40108957048a05d47058fef1fd24fcc7db48eb80da1144034802302b204fc07890090ec246f410e827d0f9a1fbc440897112824c644879027203625cc3c9902909a223aa490c06d00d2008c0ac813f12420fde226845108a60fdc01c80f100ce01947b2900312b23afc70589571fe925664ac8e0b1fe925660329003007201640df93ab09523cbc817900d01060f6c9e291bc92af06fc10d807d01aa48243e687ef232a1ecc0938431015a0812490c06900da008c22984510072056409f80f1089a019c0328059004a005c7b290030a860c4485084251d7e3fd4253807d01aa48240df942b205d1e4644e853687ef39a46d243338b7e1852134c92928e907e63d0877c83771c743928312804701a408681bb28a204fc0368063004637c422981f91ea5008e03481bb0282008c034810d0376514409f806d1c96113c0fc8e50804706ec034810d28a204fc06280b7036209a41cf81bb00d20504226813f021a514466081f91ca2008c714806d0986019471981150c5e187c7298a07031637241e38a1b1c8208646814269837604fc034810d1cb651420fcc62d1cb5008e0dd8069021a113485080230ad651ca011c44d0cbe42842a181bb00d20504660810d28a204fc72d8017004628340f841bb80da01a42268063002e008c0fc8df101e20fdc728844f0986392c199818b0f2239040dd803f008a37241348e28837706ec49081f9089a01a40318df101e20fdc728806d0986113c72583330316255c3f889e100ca38cc02c8959214238a40df87b707b6393c2548dc901b251ac8c34959818a02dc2b58571036506ee0fc844d00d2018c6f880f107ee394403684c3089e392c199818b0f2239044f08cc1018a02dc0128017084a150c1e381bb0b0206c2490c1f900da0fdc728844f1c9601f4a378dc909124eaa3c8c0631be201947198025002e09f406f918728da51bc2448424866727840fc806d07ee39440328e3300ce018c729861f066624dc516892113b20c241ac890f14621e4c3c88e55061e199c391868b1455248649b8a2d1ca6018c6f880651c66019c17189211c91255e4f081f900da0fdc728806900c637c407880651c66019c98c8e491282394c30f8333126e28b4490c90f14621e4c3c88e550cce482c51543f783f20fdc49087f910fa01b472583d700ca38cc03386e512b213449ff4921889a032405b89e10c5a145c0fc89e10c5a02dc0328e3300c637c403480f12632392466080c512ae372449084a325660ebc0db49578962255a4f0c1f91c29255e31692b3075e06ea490c06d03f2393c264808309120fdc72583d700c637c40328e3319820164046893909761deca3586f31cb2390470080d7030647fa1fbc06900c607e46f880f100ca38cc660806d07ee122425084ad1c9e13241ed89390fe24c644908e490306380441292b29273220c239492183f201a403189651be10fde22680c9016e009400b893883f307e406d80d500da114c22883f7211e422c2778ed687ef1bcc0fc80d500da114c22680b700ce005c9478d911dce0c4437892df0ef90c46012801709663be20fcc06d08a6019c03281f906224a3c83692091c16412a188c06903f201b422880650622419c8de86f321150c46034803903f201cc3798e0b12ad07e63e687ef00da114c034806500c60fdc18881f91f4641b4078931921462784490861f128242f2490c06900da114c2268e69018a0094010801713ea10949d58543124127d60628021094e12a4490cee702ea06ec7f283b912412786034806d08a6018c7d180f100ca41b43e787cd0072113402c8025002e42ec04183db0f66377c82590872142197c2a184271bc212e20fcc3f706221f34440806d00ca018c4f08f910dca1bcc7d381f91f2d27862268e690f9a1fbc034803900da032405b806500c603c43168517094212b49598127025202ac057818313c23f8c4128fa093c312243e6886910e61f3c032805907b611c421e87b70b1607fc4948fd286230c440368453202d25960788126862301a4086806302b61134036845308a2032405b89e10a2e24fc7bd89650baa0c4433288f111f223244608e6d0c192786031861b1ef6259603487cd0fde03c480c89418316049a1fbc06d08a201948338453215a1f3444080670dca1bcc4ac908b03f3134433382810d7d01b603480c5016e019c032806312ca0fdc03690691f3e05040fc9461216a18b43728f3f0de642e4846828101b646f43ea8845056e0e7c0db4921943605aa0fcc06900c6019c0368f9f12ca0504032906907ee00e422680170046278485a80dd03f21f3490493bd208d07e6036896500d2018c0338f9f028203c4226803907ee278485a80dd03f2187c85b818b098a24841ac862f0c4e363c05b80170fde049416f894127c21df441283531fc2026c0ba8ee29283019c032906900b2087413e894083f325940368067089a01a401c83f700c63e7c0a089e1216a0374032906900b207e485b818b098a27d48468efd04fa46f44a087cc93eb01b44b2806900c6019c7cf814101e2113401c83f713c242d406e81f9216e062c2628921018a02dc1da81b69243018c0338f9f00ca41a402c8309213e0a241718921233d07e60368067089a2594034803907ee018c7cf814113c2) (ReplayFast.packedGroup 6 0x962268025002e0fdc789856b00d201b40118015008a199407a8761066d19961fb80230ec20114226801500d219a40a088170ad60cde19b912d0cc9205e01280171e2519a60118e0b1d760fdc3b0804507ea0054033806508b638e4717887f11ee396c30f874f12d21a2c373875d1c8e08644b843f787ee205c02283f500d2050422d887f11ee01940118ebb1c721d8403689bd0cd21d5c4e04817889a008c73483f70ec2011400a80c5016e25144a187390eae23e44608337022a3cc21fbc0230ec201141fa801500da01a42268025002e03d44a289430e721d5c47888f711f2227443f88c108b60cdc08a856b27520fdc49d84a1262a24f43c8c5b50a3614da19bc333127d03d63b0844d1cd203c406480b700ca01640a08e0f1c3e13bc3798dbf1c2600fc9fb87910b12145c244841b066e03d23c8c0651c1e09f403e80590c1618ac30d8e210316133c68287bb116e0b7c17185e71c2e1dfca3c443192d601a2188c8f10b6a146c3c84269a2c61e1204fc1bf25e101160368453089a39a400a80690046043413484311cb636fc3b083111e5e162470980df013e122425489471c3a020c1ed804501eb50fc706404580da114c0328e0f01be008c3b08cb51972130c00a806901e201140df82190f6603d4448818b147213e204fc0651c1e09f405b8025002e109c04f864b0cbe09047068045037e08640f1881710364654421820305620b7c1cf831e886309a4036844d002a008c08a84310c5e39a43edc0c5016e3c12218c025002e4ea42298dbf095238741ed8489089a39a408a84c31e5e384c06f860b09f20ef649c889284d301a40368023002a09a42a180d9007e114c2268e6900ca0ef421884890836396c707876101ee50fc7098e0d04fa08649d7461d8fb6221a218c44d077a0094034806d004600541348543007e03c400b84270ade192c03e8453089a39a40328e5b1c1e197c07b8e0d1c2606fc13e82190496078c40b91950f6610c410243bd80d201b401180150ad609a219bc1bf04fa0864443935b0fba048c97a426981b200fc046845309d61134734806500b2009400b842509120cdc25388eb21420ef47078e0d04d21dd430e92e31c42384c0c5821926b509a625386330bd609a21dec0c5016e18bc1de90de91d711349664337889a009400b842509d643dc9664015804623ac00a806502b2383a00ac06d00d2008c4758337124a24a40ac8571089a009400b84250912130c07880591c3a020c1ed90a11c1a01140df8015111211ca494c1591c3e24a40ac813f0de6255a4b9d3cd0c29255e0328e0f007e02340788e131c3a4fdc13e84c907b6255c0c181891bf6385c4b98875280228c24b9c0590042377c9f98e1092af016401f808d00fa03c4010919f13b20b8c6ef8e171c224fcca3a492982b224a42778dbe9253056470f4925866e11340128017124a15c42124925889a0cdc49288eb0046056424484a7095224a44ab8e1f00d2113419b8e6911d6008c0ac813f01b200fc1e180c7018a02dc010876125c60b24120835301220c740b587dd05be1fcc516495791d6008c0ac8dbe92530cdc2548489089a2494475802302b201b403480c50042387c7098dbf0986037c494818b030638844938dfa925300fc0328e0f04fa016440e824b1c163832493c5a302d924962508972866f23ac0118159027e01a4036895713ea249419b892687571c5c3898568866f28ac078844d016e019400b8e0f1c2609f419b861b1c42062c267918727ee129404e4337996e340c1d587750192031c06280b70a2e1b942528e2309a2281c49483371dea168c1cc82f70f29340e06480b70c56145c25192b2945738641eb8a2b09a228c63728e22924f01b447589f5124a255c0118159027e01a44938e1d09920f6c70c8a2b81e2019402c80471c1e384c70b827d03124c64171919f0fe24fdc3db8ddf037e38449018e0c924f23ac0118159124e3872513c3352249249e011806d11d6056409f8069018e031405b801709920f6c49383ab144e3bbc04e848914560e4c16f89390fe228b68cb8dfa945702dc00b83530135289e0ac80c50042054ca3a495d83d21982493c02311d627d40ac8069089a032405b892712ba145c25d85cb04d1281e0328e0f1c2637ec9fb827d0306289a4aec6250b024acc3988cc509762572493c44d124e32dc3154927819202dc28b84b1196e4aca492ca2b140e020c49284b1094a33249594925940e113406480b70a2e24942c0862b124e0ff46624a2b940e01fc041807d196236f46e6943b2565281e03f807d010203140108a071b7a371419e816a940f01fc04180b7002e3bbc04e84a51c0d27d6475802302b237724f0c7a10f2927663f8812692b30b7c9d6495791d6008c0ac86f31bb9248636183b11ba523ae0118159027e01b4034844d08a2248447584ef12ae1bcc804495780ca13bc7ff8d3901e2032405b805901b646f413e87cd0fde2504813861b0a2e1b9425884a5256640a48118eef2666060c7e048eb924201b422880690072008c0ac813f089a01944758fff1d5e382c4b980d51fce12243798ffb043e5152475c9210de62484011815900da01a4475895701aa036c7594957889a25cc2508159027e25644ab4973819202dc01280170a2e16042124957807203c475989571c163faa4acc03901e246f410e827d0f9a))) (q (ReplayFast.packedGroup 6 0x2d728abc35922ad4b4e3a8830ea55f1cb495751fb8ea647ea966c0e7260a0b22965c72d28314abe2dd8758a547142431947ff914a1ffc0a352978e5e398a947c5c30e5a3cba93dc7430f29495e3a0872b0eb1482e2e1920aa47f13ac35c86f6a47b013405143f18062007c1f8449d811e127291cc40300d148ce07582c8a4531f044658068a41717145cc51eb86a20b4c1b98348a32f0b2487a483b9076095a4aec08f11ce223c24e43f187e20f8c4ae518f8cc21a5c21251798b8616fc2e28c7ea2c7013404e515b86c248ba8a0c2a504dd44b6294937ea247204c4338353222a0d1c0ae835902f60e9404682a504e53d169c78f44a21705749a850f589aa138437b50e58a6205a42d44df18e3e37c286cc3890e9a1e6285cc7611e0d42de9c9853ca16705b49654dbf9b7e1e625fccbf906c2326a854d11521430d1c0cc816ca1374404329509182b20c3a843c2a10ded421604c82729d3f01fc03e89bf281e199c74f507f8c7241ee3a78726a0eb15b434e50618de209da824c25d0ded41063b18972a06b03341cd5031a6d2183a817c74b0e4d40b62b881129eeb0d547ba502781f6044a811c7290e562f1a810c35b1ebd3cf63cf8f3ca03b0d847af501b83320e62806c02f003e0462805d15d1799402601681728f531cbc3d4877ca00b0c946a550038e7e0d843c35001a4861bda7ffc7a50f293fd63a7868a9fe71d243454f559eaa24527f4c197020205b27f1c8f30eb93f862be81169f870e1c1864fbfa7ce376a7d9cb7706c22d427d4c13d0ad13e9628d858e9f4300cc16d8f9f8a5a1c9a7cec7210272042a7ccc52d02153e5e06f87e29f2717644874f679ece0ea27c6d13f11753e0639793988eb704443ad4f7f803e07ba7bec7ad0c653de627f84e112353dde9b2853c9eeb1cbc9cf4f6fa25a1d727b6d22911493d9e99d88629ebf4d2c8694f59883e3d5e0f386609eab23cc8ed4f538e521cb45d74f4f831e06c27a6c18f01a13d1e161891a9e6b1c6c79a4f4591e2476a4cdc01513353d0e0fe882a9e7f032c0b54f3d8e861e6279bc0fb02353cd631c89f09e67063c0db4f31a3d61e1a797c7630e6e1d62789c7370e762d82782c0dd27353bf62ab93d69df31cfc86c4ef580aa4c5a418c18510613bbe06e942e9d7b01f48244ebb81be0ada759c05f27f13a5e0c5910a92230a14994490d898e2442485c0dd1219221e06d890a808301044434e8d830e40c24ebc5cb13ad28463998a109cdb13449fe4e6985264fba72dc5b326cd08a614282289cb3133423b4e4f8992241a482c18d120923fe03088fe9c4716cc87a494380aa250a475c4c111d519960cd8664924f066c493415381c6054a710c7af2835387606d93f69c330a7c9e84e1786c21e22708c1a124ad382e072809c9c0f16d49b14e05832a4b52472c0d511c937c61a8912299731e9465c43118cea0c42513c299144d37be3d08a169bdb1e7c8a04deb852e43926f0c6670f69377e2738ddd853603426e9c763102936fe38f83469b7b071c1074d0585a60c2a681c1df129932e61bf9058996b077c35993a2951f0a4410a482983be1acc11193a3119220a251cc02d003607ba518c74b25a528b60e382129457036c3da4a2187664f72503c0e501411ed68c787b493f3139c0d087930c1127d60e18fbe93b30d6c78449718bfa4d424b4c7a30f31255e028811a929716e454749458806100456e494384b624fe32f81c903d924f629185a89277066c08e49298b72456a492c645006509a639b826892371ebc37b48eb87b2122c238481b873a0e6c1a8834c902f19dc94247db821216940b9466987324c041c9466589be168c304461d8c8e11fc35344ef8072036c03943f7803e044a19bc23704dd0c4638d87150e4245940f0c2910421054e12f8115809e026a07bc3d709864c443ee80c9a36a10d2036c1b3141a06c2034c6b10ca1016639c863714421d5a022c6b121c5009633393a68047150c3be4015804a0054011806d00c63cdc02284511bd1011601180251e6e018c00a806d00d237a479b806308a63e0c01c8063089a032405b80650a2e3aec244804509de3ddc74686f31c1603547bc8f75043e092c13e861c808b018c75d8f7e804b00540368069089a0094022845100b218ac0318e691a25016630d862d00b2018c06280211f0a061c0c68f6f02a63df202cc4510072186c316806300ca01647bf8f771f0a13bc37984cf1d1a3de403e80d5043a09f48ff88191c163dd40df824b03c10116012862d00c600546f44025802a0114031806d004a03dc7058dea81ef018c00a8045089a008c03680251cd204543b0857701ee37bc0328ded0432252a022c44d00da005401280630046114c7c181151cd218bc0ac87da804b018c4fc845108a63eba00ac06d00ce0094022845108a60fdc00a8f650c3e3d540c58310802b008c036804508a61d840348141002a0cda1fbc0231d76005403480250046043422680c9016e0fdc28b82ad259910c62e8854887ef005403480450282246c0368451004a186c1fb43118c1601a4022814100da114400a80f1099e25042b587f90aea24ec45b89450bca0c443ae43f780ca01648138fff0316133c3799485201103d62278e6a808b009400a802300d2113402292cd021a031405b8021002e14842a485d10b9206cc0b6809d28e9011600a856b0861) (q (ReplayFast.packedGroup 6 0x4828cfc05d233d3c5602e8f14a22f199c88b8024aafb115401e80749047208c3e98073000a0812495c07f12554e163959384aaf718349d09148a16f1cb485b42bb85820aec06855798f4617cc31955778b6e1f02ab5c7a30b8e55aa370c7490dc21e5aabac1610b2155ce2fc8632a69b06bcab6534ba6961d5a368c6d1269955c62fb9136a28716e428d81110a72450c494556f852a4faaab6c38307020342ab5c5ef0c6555a62ec8788aacf1aa46f5868aaacb021404584baaac7021c04585acaac304e41875501a9aa5402aafc2f70e4d5576392937ca85f1c7438f810aa54b4a9440153f7a85e4fdaaadc35d16c9298e1ae8a62a887510c2dd85c118ad556626a851698a308441844c1198223142aabd06504363922a8dc63f2a3555561b08b4caaa7527c30455518c761982aa7c25b0ded52563a99494aa9b2ea43c88bb2a92352447d2554b8d9654b437b55498bd64d429b1d363174e16dc5cc55478aee0c92aa2c41b09792cb63c88b2caa871d9c5ba5541882614942a4553f8d8a1aa2a9ec70322912f4ea988bd29f3f1d3c7cf5081810e02241a649d3a102274c81c5009a01208faa8fc08b2a3d54ee0d08348aa730d7419655378b761852a9ac30b28a20c92a99c35b16c154c6a6a8a0f8a52283aa97d2730b55549e0679526aa5b0a3c14a86a8aa570a3c11f549f8172527a8c5c0cb231554a6373936eaa4f02f41645525832e040409e55238176033c28b86f6aa4306640b9532f805a4cbaa8fc3e3006554761f190f5090d546e00e8031231d5466360885d10b5545e1618276a18b132c862551587de121aa89c13722be4df4a88c29d0421543e271844a982330bc1ad8c10aa1b0d741d1550b8c764dbc35681c929f5542623e84b4a13312149b74e479c8e425c22890989ed73dac70a4af18d6a2bc2581c66716052bfe5728aff09e22bba5f2c75129aa1c9a5edcbdb17c92f461ae8bd0959b00e403a4ac195962b541ad8ada957f2b3455f8ac0a9cf53ec9b75449a9ce38a4a249032aa0f1ad45d24afd95f21e4457e5505817602e41cc55038a96154c87f55018ea63e7aa7dc6ad0d9608fa3acc729181e1d62a6ac2d529f5031e03280c729a953fe2ad94f18a9e1c9aa73d4f129cd53f626d8516a9f70b5c01954f989b2145a566c36106ce2b32a7bc29f0421521602f9484983b16f4a7a4be5983a0d9c5f254f589e21852a79c14f13c60c22a78c21f043238ca657c7530a5a0b5c3934cab8baa09a23c5c78b27e232ac2ec8caea2bf1d4c8af54ef826e0c22a76c7530e4a0c2aa75d3810b113cc61ae8f31065d53a61ae832a94ef0d6c53b54e7a0ba51247204c1580a604625efcc1506ce2f7a5edc36106ba2f6aa72c13b26fd24564258914a9c703f407f8726a9c302f406681b8a9bf0b5c18554dd83260e62a6dc52b07e55366166912b83fa44aa418c1c31061535e57f81fd195d535603180c507320c22a69c5f5027615a2964c78f0e4d3ebe1ba92c89f573ebc6f984531f55534605d80b90735533e6078756a99b0a4c1cd54cb87122132a64c3610741531e20194c6a94f17cc6f75493a926240212cccb5294e0962a63c40118b926361ff898ca98b0e2c36987968a1717dc3cd44fd8a1613f406854c38f5e0f3aa60c7af226a0f4a492c74f0e4e190e3218924a97f103c2a454bd8e1e1642a5dc507097952e641c8860a96f14ac321907aa96b037c27b54b390d21f62a58c7a10f2d52be3028794a95b1e8482c54ab8556094aa54c70111b5529e41e88d0a94b077c51e54a388021e42a50c1fd0cd94e0ea48945489334e0c24c549f819a145aa4ec2ab2199526e14d8a30a93314ac817443f8a5610fc1f954978e523cbaa4ac52b0e4d524e89f8590a92322ac44f8790a91f23544898784a9172354489878aa9070c549ba54798baa1e62a3ac74b27fd51be35c891aa8db0ff4278853709322234450546b8baa37baa32c3fd0f2151668978756a8ab146c46d5451826e45a2a26c3731a09109600e80310849511638092caa3f71cc48fd544398a616f463154258a365092a1fc227011a095a5fec73b0e722ff2a1ec2ab074150eea0d8346981f1cdc39d8739181d50be2de85b3173550ae1a4834b0112506aa14c08701120d2aa0dc2d905b600ca9e5c083279537c66f893fea8331a8439353ff8f4a0de43cc527b8e6207e2682c7531a0943263cf927aa1871d8c39b86b11c6139ae86190c908a239aa9fec5bf02f14fe63598058994f329c2db85b31915329e65385bd19094fde5ce85b717654fd603881469db31ca476c53ef8b7e16e45d953e78e66174473153e189e218329eec723068d4f5e1698a10a7a30f8c9e6c053084d324e39b873919254f162df8bc0a78317142df8c8a952f15c454b53bd8b7e171464453af8b7e17145ce53ab8b8a2e7a9d4c5c90a464e9e02a80510a914db62ec88ab122a396c8ac815d26d94e7e39782d30e8e1c9a9cdc0cd02d9325e2dc85bf192d1f1615287c50ead4e6635c82a50ded4e4e89791daa3fb47f48ed53858d66235251bca37119d4d9e3bd816d06994d8e2da85c117354d6e107868aa653100429b531780aa10a2982c403271d4c0e3ba9196a6030444530500ba3b6402a97ac691172d42ce0b690b306954bc63a38317061522e645c88eea5cf18dc39c90e2a5c732d455d52df91aa23c48ae52d58e72) (ReplayFast.packedGroup 6 0xaf466296752cfa04c401687130e321b9c66784c702521a441089090825359d4b3e813119660b7c09f80ef0e621cbc34e86632d02331c1eb843710f2442409456818262008401387130e3219fc18984491cd159fe65b82c3003659d4b3e8131005e1cc438987190e5e1ccc22684290d3a33142278cc70cfe4242b3ec72f063a3302b3dd1e709ed34f62468d3cacf3503c57b8274acef0c949be56758e5e0c9466056738c5a1622b38c3e3085159be09f81b1064a34c2b36c2870d8159ae8c38f15222b004421a4a65a22a06641a346298c5246ca531ca6314c959a607284b129f1599e39186a110352cb6359840116592f5e1ae836117ad5996304926901a13096083816a97a30d845e84bff97fe30941ad8c46acc71ad412b56618d622cc2b2fd50303d1597625385992bc907c6214803103e141ee290907aaa5f146c0888538a897512c70b5269818602fc04580872a5d420612382451e353ede1a890809dff022c0449268893f023c24f4eaf8b7e48ba756cead1f6e05d477f4e2785a642026e3c089010e0b4c88a4dc582ea3aba4a8c9511e1937066e28e271b82090c6e34e27848a091c71340c1818202fc0a48392acb715bc214524d811602243564e3d8a8e10a2712c089010e0d441a548ff91fe49347464dc59b8a38941258e3ca0931dd436390492b1d5966018802f05b9308e2df85c31845595e017852f265a573c2d34c458b7e3112b2ac35304be0a4c1a6819901a1309e2dc85bf184d594e01981692855594623c85ed0b4d0b6e31d802f046e0b6c9a192bb222a13840b484869eaf10847ab564f846e0d4c19b964d84ea038c04e564b8bfa4a2ab24c5bf11a9591e39c8a5cac8b47dc4725643975e100c5d14d0f9a1e345468980dd1dd927de38c87790052022400c8085210227dc0a4564181ba036c6c04d0f9a321bcc687563f9aaa1bcc6a44207837e086c103563d89524caab1dcbc71576077c58d5639956a2ef40ef8b14a56f015495b842891af087469447c98f92235ab1bc35927e148969129596ac6b08dc519563383424f22b18c09704ed58be439886aac5b12a4215562b895e4caab14c637139d589e06e957cac4b0724ad156238c0a44da75dc0df1d7558863a88312ac3f15a42b69284ac3b190435454a18e825282b0dc18f2481586632086d50d5145061ad90d10742089c8a05617a65a4e3e49d85a6a6bb4e3c9ae56158e4e1a2c8b29614a55b00749565615853a0bf410756138096028ab08c6d519715406a808032aadf139cab7560f8e96181c3cc560d86ce1cec48f913923b53d161fe85c10d623d12b05c4e709be4c8aa9dc19b2a7558262949514923f07f448f4f858306061c7c2560781b6037c70f4de9830637a2158d5d9043e0ac2b02c5232b81580ead3837f20b20f240d486d0ac031ccc2e4877ca643176499055ff8b8e05b2afec77b04e557ee1b382cd065557e611b834b068e1c8c08389270d5954fe320953eabe357c475a51198496035c88c40ff81f603fc2d452f98a124be2afbc6c5264537862688de0abeb035403b55878e8207f4ac354a98bb2435c89f94a90f0957ce3d2956d0f31512ea25897e9f831cb42e188d49a3b34740ba8cd89d733f040ba8eb8abe305d47de55ef96b6077c58355d980765762af6c03b00e957ae99781129047087441155e9842a084417d9164a9c7538c08942398db208e435455e7a81a08faaf2c4df2161578e0e79260abc3162c0b655df87ce109aaeed40d22650ac68d682b0abb719d439355d9843e01caaebc2891185575601b8074aba705acae6c01b2b995746166832cab9f066c0b55177810201fc7504ebb850245dc75d55cd805e109a3f0c8710fc1572e0e78297041d5726acf8215020a032c09e55c7801a004c0f955c586222bdc33055c389a6131c30647bd85d656c402e87bcab83120499655bf8b8e17bc2d455bd853e0852addc5c31c6156e62e48970a8af036ca2b8076ab6f130427b41f180aa07c2adac5bf129d56ce2e181110a79504e39594130dfe1bf484d55b185ce0bac0c481268fff1ffc29e55af8e961e542fe95ad89be121aad5d0f50d921a9aad4c6c90d51569e0d1837d0791569635c8f469e5f1ca42e28f2ea9870d5416194c2ab470154a8f55a180c650ac08080329c13036c06f8e08945709f451551a5831e021c07491a4a31b064c8c6521d80b64872acfd16504252526044808504e22522acec67f25dd566e0c58964ab33022414b80d0ab2f13241ed843483af08fc0eb86a6ab2b040449343b987720ebc3be5593831604b2ac8c63b0d51563e36386a8927b172449e547986b251e2ac6c0db00ed562e3209342a22f2144430950c938f16f446a49bd89a206fc88b498988de1a9a45ac8591169247e16682e68bbb05744714121824207fe2b6899a828f16ec81841218e8a27043a5874f0ea61cd44c489c7137a1d5c4cd88f111f215ec44e87fd1182008400b8119125e26c44d185bb123e031405b8065036625ac29c853d22c214742ee86150286051c780803d01ba08040ff8120ab1338cc3338e4ca61b00ec3d9930cab0f0b341ad82e6ab0b1b1c9b7534186a64d02ac1d343046e4f72ac0c68729ed3bbe2618eee9d770a0475d4911830a2442862c5d5218955fe3d094c4992f170c64b433786a60cda020c0d7008155262e39548a8bb017ca2e412180ba))))) (q (q (q (ReplayFast.packedGroup 6 0x1e4cb334ced9ce6460c0a681011ce2061c0c28e891cfe0ecc51094d10be606d2670d22d1ce5313e33383d709a210f2616c461102d306e3d080d10da2496c89b478b8f0e1cdc3c54a47948e2a2635a8a88967f1acc3588b3e948b1ac45224c198a42587a45cd15d11723382606d5f11e0d2f666068c4f06b630b253dca7b17c60d9c60d4a7b86c20d745ec4a778aae153439345618aba15848b24a6b94c629dc53d4a6394c629aa608cbdb18212f865f083671831338631b866e99bb15ec1924a6586a6299266dccdb048e090c7494cdb9d1e09147c44a91a6022a4266cc5670e4d3056a6a937c924f290c0888b1091631e84b074881a7be3d7240cc8191ed212447434819892a122c74247e98fd240dc13f903a8fd309ec142903e8f67037494d8206824b0b0c0929675196e05640928cc089db1cc43f441e382a23302094c68b0d39049640c82c3024a338466d815919b1049609480dd03c61ecc01d84ed00ea1f3c8dd824128424c44244888105860b1427681e3048204a406e87b3007601d43e791bb262250843e6877903b609d402d81250e5e1ccc4588927023647e40298d38924f13b40f1824102520374a10848d09121ecc01d80750f9e46ec98887cd232a1de40ed82750e621ccc67e8d0108461a8c68384610d2233fcb3c8cf5043651fa458c8b100fa056469e8d1d124e4fcc6a08d37098a063435188c3051a350a440c7310e6622046c648b18e5e1ccc1928117026205d46988f4f1a4113b616282c30e5e04fc19287332cde045c09881411a62064468841298e5e0b0c2768325025113b6379925483c71cbc16186f303c6364419281591a7d078e3978731089a1a7437387b3024a1ccc16180dd08aa114c66e81e309da04fc1928d0d1b1e3054098855902823442276c72f0e621a7490484ed0cfe363c19281591a7513b63978d5f064a056469441e388a6115422687310e6609043e687cf116246ec472848909e213b424684231b46368426e90ed00ce15440f1858b1b4e06042f24cdd8cc6336c6768ce7027e19fc66e821b241245fca084d0d8e5e3432687d53f0d39336e397832519c11ece3d98cda9a1b0c946c647b384b61eca66dcd0f1032336c01b8d1b01aa0b0c6b7813f00ea1f5c44c82412842122468687310e660b1424684951aa6353c1f18d5b0856354402984c319e613ec0ba860b1e66347a6b7c72f2009356e2308d1b1032336c06a87310e66090421186e70912356c47284c72cf5346e40c8cdb01aa01f43bc827500b61ddc398872f0e660b141528241089a1a7437986e72c7e356c22a8453098e353c6a88df7084619fc24484b91a8a239426e828b0fb2491c0c088c29a2b0f6468a43bd877a13da4b1c04f0e621ccc4b14d1589160ef41034d0f854a58fa686c6e71a4e1c5412d86a89417014c08d496387c658b2440c46b0845206612f87b38e2a0fe637386a8840f122cadb41e38e621de41629243248e021450541258e5e0b0c09281e302ae0c920f1c1251a6205543998116825f04fc08b41298de63642092c021004e00b438987190e5e1c5c16282bd058604bc19281e3040e042c688812501a206641868d89041e292c1718d5e824b1c6438b82070216078c09482c30e5e04bc19287311472352c3798d9101ba03bc017801b005a1ccc15e8124840f1cbc161812f064a34c40c882c3025e0b140d841e382520b0c397812f064a04c416281411a224bcc698412f8de60af401681e30e321c5c097810b03321c4c161872f031e056c18e83130422066c3bb87710e6618cc33f94eb057a00b40f187190e2e04bc08581990e260b0c397818f02b60c7418986910421078e09980ef0e6228e409482bd0042009c92190912cfa12fc09f802f00361ccc0f18d5519e6342c01c8207089a01d43e687d70fde22644a084f71ab2122426f842b1aa6122c6a74207897e1cc438987330e2e10a46a784552afa1f5c44c84f70916354c26f84dd0ad1078e38c871702160b0c077873102520af4010802724864244b3e813f005e006c01687330f6604960f18429097e1cc439782a50dce1a741fc81250f9a57b4904957d08a6359433f8da0824b1cbc398869d0cc612fc3f78881040e206422486630e2a1c4c9ad82df024a02b40c581890d86243c4b184532901258e3978b949033198c6d48d6f1dda19fc6d74207a32a1fbc10d9319040e50448cd82df1b3e4eb46b943f98cc6346c6898d0f2afa19fc3e68d0d232a086ca0841e3825200ec25f80ef005e006c01687310e660af41528241089a119c03a87cd0f9e1f5c3f79195113213dc244842b0dce1a4410881e31a36345468686671a1d078e0f18d651282122c6b684df1ad1078e40c803b00b61ccc10d81bf03c636dc6d0840307f2258c3db4db7928200946d48db90916137c6d947b3825200ec07782bd0042009c92190912cfa04fc017801b005a3464b3f87cd0fde36dc2338dab128236d426f86911b62084404183db0f6635aa6dbc4bf00b61cc4397873308523694373869d1b6e198c7768dab09ba138c33f8db11b6a35ac0c5828b27f559fe094802f00361cc439787332bda48242268d6b08521a7433f8da508a236aab3ec0dd24ab34fc0ac8d90a123008401387130e2e23d492a81330ad104c6397832519ed04a609486f3199504a600d802f0e621ccc094846b085104a6b3f8cb70586) (q (ReplayFast.packedGroup 6 0x39c40c28a9d1cee017c03f80b119a23354aed912123b246e48be91b50266156474186671cda10f400983df07ba07cc10582e505c239f43888dbb11de01c43ab87611531576e3a781050206334c3208726a243040c08084d309a23a248908e82953b36e454e46898d061a24393526199a61d3caed4a9d805a083a058c0b104f200b454e820ea31b3a347424a9d81624634745828d153946360588279005a4982058ce77051239fc13e8e7b004e02c401088099cd239ca058ce7704fa39ec1448e7f04f25a14058918d1ce502c61458e8b09c23a142728e8307b6139c74482831cf20a2473f80b101de0c9c1a18e710b1a3a34404888908ed5a1614586db1d1550663c79418acff1e5438d86a6abc7063467682f51cfd563626384d1099a3a1c7418e85011623d2911c4c7051a46e2670ce7f0312338473751cb843a563288ac29523951f9e0a791c0850f0a1c0c6818b1cfe39bc7398f4f00de053c983428788a636bc2688061050e020492c88c30fda44243e6887d24461f9c3338e7715ee2a3c73a82df007601dcaf18e6f222a564a3f3c081050e13440308daf0fcd488e0308daf0fda21f4911567d850e08aa78acf1508691b0e8be89f480df36ec037967f1d0e59f474180cd08aa3a0497786770d863a2a037d67f1d0e01bc2628e892cfa40fe2a88e8280df39ccb3f8e871b5e40fc0378e770302063c0c98dbb1ce239fc03f8289248a087436190371cf540fe331967d1d0659fc743806f1cee017c0c080cd207e5a14225842d07c23a1404193df0fc540fe0378e77051240fab43d2ef1d015a16b3e84671d055a0601e8e80acfb5a04b3e5683889e4b12b40ce732cfe3a1c261806f1cee063c0c98dbb1ce239fc06e8902acff59fc6dd503fa07e39fab3fc6c32ceb1b94745566f81b647e2ac0c5591cdd55f606d8dbaa78f036caec503f832639ca54ec3ef1cfd074633f821080df01bc74586c31b7501beb3a81c7039e39e40e8806f1ce6063c0c98e71069e39fc19486e70ac339e473a8e7b04e2090c54e406f9b7601bc73780cb0d863a2c73e957d05f236f2037c0cb0ac20b7c6dd806f0d8601c47458e732afa063c0ca81c7280e4f1c74495810cc63a0cac984cf2cdd1586065820f038e36ec361957d1d1501be0c080cb1b7601bca038211281e085473a957d1cf20b7c10f903f1d1602041438e7b1cde1bcc7438e730ac203740c793c7233d01be037967d9cde0644739406f8cf23a2c33f8e8309a236ec03780cb041e071c73a8e7d2cfa1a3c18e567d9b7639f410f8e7b086f0f04739406f9d063a2c331818105be04ac3fc887d087610f4037800d0022467c1468287086e39fab3ac0cb24c155f673a821f2af959be3fc887d0875215e45988788d8739cc98c8191031e064c7378e711cfe1b0c73b8857120524462ac8e828d8739cc02e86c310af036c06e917f1cf51b0e0c98e7f051a0654744878309a6063c738807f0302032c92c87ed10ae21743618663042a503c16f89111cf159b60068e79087a198ca07563fab96020473c562d85be083ab0fc0dd243957b692a8e7a886f10dc73c52238cc6488aaf1c29115ee085481f8e74ab6f13041ec8472ab2b1b94743557d8dce39eaa40ce8b098e037c33182790ab239bc02e818928fe39dc14b8e792812237c361878325e551fe0c4805d05c646bc8dc87bb1042003c10551af8012002c8d7547d853a34f473b54218102070c6ad94269fb309e414882931cee39fc0e182e304161fd47ec53bb9d164c6626884d31d064bce2a88e88a53739bc1818e7ea4b709ec12182b2a4ab039c739524b83a2074c6698a768ac3334c26184c51d06158474451f3827a39ba158c27b04860ac492591f29f133e246dd522d88ca3a1a904ce7d233239d28fcc6f31cf545fe3798e86a26f114c30d8e86a123020414291b8a07f086c73e82f91ced40ee90d93baa06f1b9c745500584f209ec13e82811cf239dcaf18e8a9f1337dc73d80df043e00ec03b87cd10e63e2473b8d21206d3e266fb8e7b01be087c01d80770faa21143e688731f12198c80290379d161384acb8e84a00b39ec10f80df0502503c15982431cf13e269138e8509c236dc7454f69a7b236ec6fb821f00763a4a7a7c3b11cf93ba60c993069d27037403b4e8f81be13ea6fbc4531b75237669e8e77038e037c46e91b511be13440308db70cc6503ca038e79053a502473f81891cde084c6dcc2f91cf936de22984d10875368e13d80812766090c41b91b110ba21048ff966d06ca0ad23edc2871dd102a63518e8b1d12134c14782c904b608dc0548e751cee0a2c35f88dd1042504410d8dba8153503c3798e870cfe02a221bd5cb07df0bcc73e40a9851e503c3628e8b098e198c164825d07de334c74186f10efa16743ed80cd090e12242538e8107ae113c21b887b236a237c44a86bf015213da3edd40f0e3a3a0c03086c51d16131c33180651b461f6c73f8e71051a01fc0c286bf10ba1fb46d7c0dd1b75368e923935f2c1644da6cfc08128f935ce9d68e709ab708746dd4d3d9b76348606f828b043a347e2298de09a3b12847404d1b84fa017c4aa4d0d91be1afa683ce6f0ac63a223e5c00100161f2a056c489015a39fc0c281891ce2565473740ad814e02b40c08cd30f260ee41cc86a3064e13dc73c92fb112534066768e7c99ff054473e4cf58542) (ReplayFast.packedGroup 6 0x2c4017801b0042009c0378cd311121a0473d88f507623a1c1cd83931b5e1dfc3a4941b0ce619dc3938e8b021239c403f87ea8d03009473785651cfa0b8c73f86810d0b0ecc73946818d0e22cc34086850162208c3318dbb004a39bc2b282e31cfe222416f802f00360084013802d00de334c40f48b3816255f441186870cc636ec10e8d9f1cf20094737856505c639fc16f8e8b1a3622cc03f839f1ae522ceabe8d1b056e002c993884291130a4c14c8e7b1cf255f410e8d9e90af19fc34348238d0e159416f80251cde00bc00d8021004e00b40378cd3263239f47398e8b1c321a143408e7705c639fc15083b3103f3e841c948079cfe4f2473c4805804a39bc010802700de4b1c0758e7f24760b8c73b4687805e1a1c233844a90070d0c73c46878aca0b7c0128e6f016203bc01680cf017a12fc27184dd09ae085c7448e851d0e39dc0c580831b5e0b8c73f8e7d230e04fc5108e728acb009473780b101de159425f84e309ba135c7448e851d0e062c0418daf0f7515966dd85651cf6200c743802f08ce14b422580251cde03bc03785511d12062c09691090d0e04fc73993d90f711a1eabe8663004a39bc0588cd3104639dc3448687020e3a2c73884d3125515964018e870042009c037856501d644549dd4803a5e636bc01784670896198c29680251cde02c40778cd3031613143dd807f235e39c473b81070d111c4638880768feb08748e58711800a080a2b2c0251cde017405880ef005e15941488293051e39dc73f8e790312020488d91b91b5e3a1c232844b0cc63dc433dc7f513e91596010802700de158692a80d088eb138c26e8e890b1a3a12114c0b101de00b43dd814d85be084a099c2d71f3104164038859106a200c41081c305c608a410182ab2505009605880ef19a6040408181051ce201fc0998475004a3a2c14a82a105360a7c73d8e7f1cf239dcabe832900be053474185631d12215c7428e8d09964642219c1b91ce5053609980251d160a7c73b829b1cf2070c058801b052a39ec6ad805f020239c41508e7f065255f4081834f08ea01fc08280ef005a334c2b0814d02c6201c402883524b208a426782411d1207b42b292b8829b04cc0128e8b053e39dc14a8e7b1ab60a6c73c814d038602c41028dbb00be55f423a81011ce201fc2c5867b0f9e47fc26484c308663a1474391cb21d65a0233dc133004a3a2c1508101053639c473f8e7906520a7c444414d82660094745829f1cee040473882a11cfe0a6c73c8329038602c497d881e804b11d409981011ce201fc08281030162334c3888e7b052222cc012814d0cf63a0a0a6ce7700be13448ff806b9b5e45fa012c8b3103e04cc3888e7b052239dc02f81011ce20a4c73f828f1cf20ca40e18103069e11d403f80b1224247fc4838e830cce009473e8dbb00d639cc0a68a74920f04cc3888e7b052239dc02f8475020239c403f80b1116644848ff8daf1d0e033c01794369167040473881330e2239ec1498e7f051e39e41948291111339dc0e180b125f51c463888e771cfa040c082802d05f2498410947119ab655f42aa8e8909a636ec23a805f020239c403f80b1237246d48ec917d0e223a0c3338831a88e0092388c475020239c403f80b10266033c0828103005e334c3888809889a4372388d245243a198c01e968688eb0404170ce71030e11da099c91102663a2c3888027004201bc17080d1153a39dc0588e7301a64f646fb8de11b7504ce03781331cfe0404082810319a6202423a87270272599a23ac80905c2334c0378101020604140998e7f08ea3a143888027004203440698e71016203bc183839d07360c9c1cf91351cf60adc42088011d1a159474444758d3e1a8c23a87269013009c010806f05c2034406981331cfe2a7473b805f020239c403f8105020602c4669877f0f1e1e4c3938e89030e1a7c74284cb0b1a496445985e88e23009c01082e1026639fc54e8e771ab6202473d45679ab639ea23ac78f060e206a170c2e108c336bc743966f1b750b860998e7f05c239f417a8cec85c312fc54e8e7700be0404738807f016247643f688df11120b84745846109ba11d2230c1011ce201fc05884bf153a39dc02f87ed11120b8423044778aaa3a22230ce851d1612fc03f80b100be1fb444491d911be4dbc230858d1d12138c23ace830cce1afa230c4bf005e006c23b847507b60f642448e831d02118421342e1897e139427384e11d063a24742858d120d04ce09982e1041604047388a9d1cee040c082871100be334c2b287270d4220c2170c13304160404738807f0162061454e8e7700be040c08287110fda2224170880501de334c7448a991d0a163474683291cf21a84393847707b6159c7414a999ce2017c3518831906239e2388ccd30e223a2426784cb1d063a1442bc69f19b11c4666985631d061c442648e848e231a7c2b2872685c304cc10581011ce2061454e8e7700be01fc0828103016200bc92c82e11d121c4426185631d051c4609981011ce2061403f80b1153a39dc02f820b24b2009c010806f097e0f7e06883dda7b239ca172c78d0e4d0b8666984c5099e3a0c985922d2509082e010802700de034c6d780d109b63a1a099c1011ce22a7473b8021004e01bc745813301a636bc0688e8709ae136426a8e831d123a142c6940110ae2412099ce8b0202))) (q (ReplayFast.packedGroup 6 0x492c10840a581d64452035c2ef1cf9009666985651d06041473881070212009426884cf0992130c7458e891d0a3a1c34f87270f1a186c33240258042009c037806b1d1203bc0f08e8b09ce03441ee8e73045203bc0f08e8b07be01ac74480a5029a39dc2b28e83004a39bc02e80b10042009cab78df71b7639ec95580ad10f621f48be87d70fea048c03c40ad8aca3a0c6fb81e11d1601ac74482291b76009473780b100ba03bc05283df2556139c0828e71005e565c21a8e8500260f5c2d184871d02129c056422983c23a2c0a68e7700d63a2401080271ce655bc2b341e181de01ac7448021020a39c40f08e7b24ce3a1c0a68e770162159474186671bee39b4686887a83c31594741814d1cee01ac74480ef0042009c73992531b76348474340ef829a39dc2b28e83004a39bc05881e101de08a4745866728fe39fc14982991cf639e46ad947d23363a1c413887d2802313c74290eb1d0103be067814d1cee01ac74485651d06009473780ef014e36bcabe8e871cf6201414a828f025a3a2c73c87f70cce1b0a114c14d1cee009473780b101de0a8414d8e7f1cf20624171887683c3053473b806b1d12041473880251cde02c407785a31d0a020c0f082291d160a8473f8189246908a60828e7100d63a242d18e850b16053473b85651d06199ca0241e1819e01ac74480251cde03bc0538daf2afa3a1c73d8805025a1fc444181e0829b05340828e710212041c93041e1820a39c42b28e830b16168c7278e84829b05341488e7b2afa0094737829d1cfe062414b8e79010208a20a6c1051ce20424017801b0042009c0168cd3041e084433a8be4814b0084013806f01a636bc06884d91d0d01ae016806b1cee029414e962d00d639dc052829d004a39bc0c585651d0604147388109020e02c4077802d19a6564c3fc887d029a1eec0408083001a39e4742843d0cc6085c35283050e4d0536016814c814b01ac73b802d014a0784abe8e7b052205360a6820b8cc608420f0ce7f03c2159474180ef004a39bc05295930ff221f43f9806b1cee062c0828e71020e0174058802d0f7642440068e79087a0a5c331937d042d07862b28e8301de009473780a52b261fe443e87f300d639dc0c5805d016207843dd90912cd907860828e710212334cabe8e7b052257a4331814c814b01ac73b82df004a15942ea81051ce20424016892d042501ae73981e11cf61594741820b1d16199c26d80251cde062c0828e71016201bc0358081014a46bc73c947f05be39fc73e83b106860e4a26dc0251cde03bc14782931cf239fc171867b2b2501ae0f08e7b00d61594741820b1d16199c0f08e7b004a39bc0c580b101de01bca3f91871cfe39f409f83b1260d082e0f08e7b004a39bc0c580b101de01bc14a820b07be461c3dd813f05c639cc73f83b5260d07860f08dba88c3199c6ad813283c355f40128e6f0316159474180b1043a04cc3338e8b03c20f7e04080830fd639e20f0c0251cde02c40c58e7d01de461c3dd813f05be0b8c739928d1cfd04ce99a95c70879041608281e11d160084013806f052a082c2b081e11d160094737818300fe1594741805d016212fc27084db0fda3a14743887d07b637dc21a41059cf655f40128e6f030602c403f805d08c247fc8d881331cee0f7c73e82e31cfe0b7c08285e91cf204cc73b81c3016201bc11683270d0a0e4a2f4c0251cde334c037815d285e07847458e7b020a0f7c16f81331cee0b8c73f86811d1255f40c180b100fe017423087ed116e47fc40080ef0d0e1dfc2f4858d0fd71a8c742468780de0e74351832723191a060138021005e006c016879319ea3e841ce4461804a39bc0998e7707be0b8c73f82df1cf604140f08e8b02ba1594741802f00360084013806f099e13247448e850f261a8c1ce941b10350f7e73d81050aca3a0c010802700de118425f84c307bd118673d957d0d0d0416abe81e11d1604cc73b80251cde060c2b28e83016203bc03782a1053639fc73c82e3065204143438163099e130c2c58e891d0e1b7430d91c883c304cc73b80251cde060c2b28e830162199c26881e10d0239ecabe84611b760b8c4448e7e8d0307842b28e83026639dc33380251cde0a3c7ec8e7883c3159474181331cee199c0128e6f01de0084013806f03c21a040698daf2afa05340688e871cf60b8c26c84d51cfe39f47448e8507624a7c47f46818aca3a0c26881331cee199c0128e6f030601fc02e80b123b21fb48be887d0d0239ec6ad88308d03009473781331cee118473e82e31cfe159474184d1030602c403f805d23b2237c0f0866700de2482230c5650fd63a0a0f0c5651d0613440998e770cce0094737818300fe02c407782df0f7605362b28e83004a39bc0778021004e01bc0698daf01a23a1c26c84d51d123a5c7424133805a1184099957d03c239ea099c15d08c204cc016814d0d0d04ce2b28e83004a00b42688e8b053e04cc10b446188c219d433c86810aca3a0c74587eb89a21a1e0128e6f00fe060c07780b10f751a0616f95cb0d5115966dd86870cc6159416f80251cde02c40178021004e334c42b8e7705c639fc73e8681014e062c0c181231d1239cc73884e30766041c08493ad1cd239e473d81c3043a08148ca87cd101201e2340c0251cde159442b8e771cfa0b8c73f8dbb10461a1c33182df00ba) (q (ReplayFast.packedGroup 6 0x48e16f802500de04fc09191f2841304147438dbb00d602a473b827d043a0b843728e8b1d620822170c6672ce90a5626484cf1d0a3a240828e8709b236ec14a844d08a244dc68e8516852b0414743806b015239dc13e8dbb043a55f46f09674837301ac0548e7704fa55f40dc8e8b09a211820dcd595020b10bc03580a91cee09f46dd821d2afa01bc690810508a6130c74581b91cf2022414d80d100c639bc14a891d051d0a560c484331cfd06e60548e771b7601ac10e8d211d1610bc08281b91cfe0a8414a84331cde4bb404382e088670a84012806f19a6060c0c58e711d12021c06886e3104a1df42cd816c852b02a473b8081098636ec229806b04fa0874abe828f80b64aaa0dcc0a91cee070c04084c31b76114c035827d043a55f402d92ab098636ec229806b015239dc13e821d029a080c41391950f9a472c00392fc829b062433d40a980d602a414f814d054a01bc7398e7d02b2246c37b862f03710536236814c83c31194741414d81520a5c14f814d1d0619fc97b842d07da1aba0a6c0a9052e39e414f8e8b029a134414e8e7f00d655f46dd805b03c2368c73a41e1838e4efa0a6c0a9019e39cc73e87610c5a0564309851681530194035957d1b76016c03780a91d0e469c742808303c23a0c0a684c907b6087c3728e751cfa3a2ca0391991b7a0be414086631cfe39bc0c487be83c302a4743806500de135c068802b0cfe119497b414d81523a1c032806f08de053474484d92b321b94355414d81523a1c035802500de1b9474581e1029a062c143ce731cde053c09e41e185020f6c26480832afa36ec02d91b9236a10f4140957d1b76016c999883f0f9a01bc33194071cea5764056c13f1ce60a048e291c0815301ac6dd80ad1d06130c05486630cf23a2c14081e1050e087c73a88dd0d7d0a1eabe8dbb0ace00d4003803d007623b47408e7510f6197c0e38845242207b20f0cdbb0f9a21cc6db40a9815a3a0c035806f04220784512406b9cf601ac05485611ced02a68fc8e871cf601ac033806f051e02a426384c11d163a1414a808b01a102a673d90371cf615940548e79050647e47438daf1b76016c14380a91cf2070c73e8e7b0aca02bc670829307621b9c1648e8b04821f6a147c0a91cf20a0c6dd8e7d23f23a1c6d78e7b00d6159402d84bf09c613947448e8b050e578c0c58e6e850f02044aa40a99b760a1c73e821b1cea39ec21b80a8850f47e47438daf1cf601ac033856500de39f41479247050e12fc27184dd09ca39d47448e851d1606fc0419411051645f433e81f2851f39f48fc8e871b5e39ec03580670aca36ec02d806f1cf20204141919b104245f4219828f01a212fc27191d91d1219f6af18fd51cdd0a3e045828f12dd10ce73c80811b5e36ec02d829505263a2c73f8ce124450a3e33986770d5d0a1e8fc8e871cf601ac0338dbb00de491c4a184dd1d023a14077c03d08aa1eca035c6f300d63a0c2b28dbb00de3a1c6d7845309860a1c7429227236a22540778e79011248ec73b86e709ee3a2c9ef828b0f1a250c10d8e7481df3a0c2b28dbb1d0e0a1c742922710f645f421980ef1cee0a0c4fa828f121619ee16f8d011cdd03be113828700d601bc0774433844e0a1c7428e831d0e01ac03784331cee03be18880ef0d5d10ce2b28dbb244e21d48d881c30506242c3738e7d1d163384b3e8293240d0a3e2618dbb1b5e016c73e83b11cfe33841719091104227d2143c06b00de022c91d8e771d0e3a0c6dd86e71d160a2c3c6821b1cea0a1c1618de722690a1e6dd86e71d163a1c145878d043639d43788cd301520a1c3be82672b2207aa143cdbb05161e3410d8e75015239e41438e89098636bc2b2806f2cba3a04776813f0c2e10ca054c28f143901ae74185651b76334c25f867b0ef61a1c38886e70de63a2c74387eb1cee0c44b3c86c30cfa1a4434688051d0a137c74482871cf202a40358726900b36ec2298daf244e46d444a820709ee3a0424487f78a86108a3f5c241097e36ec145878d043639d412d8e7903861f6a3c6cdbb1b5e347a388c2c30d0d1b0eae5916d04e91a1ea9384371cf91a069098af68cf7334c340867b2a4d1a061208565097e334c3738e8b0de21df412e82671cf239d40e087da8cf70f0c73e456788a63a4a2b2d17f0ace1b9c74585651cee199c741866308ce10b474284cd0106019c1458dbb00b601bc6698daf0cf60a3c92382c909c6096c12e86f11d1239d43be821b00761a048ba813f260e39ca340c18b1ce639bc31391068cf736bc2b386e71d16159473b86671d06198c233842d1d0a1334041828b1b7639e40e1867b1d020f84977950f2a4e3a24120967d106a3f54ac0467b899a115468a45678aca39dc33186e70de60afc7458e870516199c74184671b5e01bcac68dbb00b6159c21684e31d0a3a240418f4f1cfe1e0c0c687ed10ba1b022f4d22500ed159e03380d10056112a2b2d17f0cc6503c73c806f0dce3a2c1488a250ac23a0c6dd8311050e3a2426f86ac8ac30a4405644db827e04f21efd165042108a6261844f252104167418e7704fa01846d784bf1a7a3a2c27084e71d0a3a2404183db1bee464c012806f031639bc6dd959710f621f48be87d700f21c4409f810483c30a940e38f891ce905360c5818d2535041616f813c81df0a7c33c8a2481630f8461640ad8cfe) (ReplayFast.packedGroup 6 0x39f473983b3001e01ac069805b004a465400588c30246060c8bd81f39ce202b69f98e788017020403f800b1cf239c44ac82028003003c03580d3020a39ec0f9839f0fa2003c03580d31b7601cc0dc8001015907ce0828e7b001e00240038e6f00d602ec6dd806f015602b40c1818b1ce23a2473993d903721f348ca82951d0634847458e110f260b7c1cc917b100506e603580071cde39cc9ec818b1d12034c6dd80791bee40fa056c1051cf6001c73794851b7502ae0038e6f00d6034c6dd808100fe02ac73c8e7112b24602007c06b1b760874af6400980d657b40048dbb001e087c10e81f31cea071c73b400f80d6034c6dd805b000e39bc73f8189015a46e441087f3037239dc1718209001e3dc20e7c1c700d602ec10741b98012001c7378e7f031236ec02d806b01a602b446187cd039e3a0405d8e731b7a06e473a40ad801239fc0038e6f00d602ec05b80250102020c0058e791d0a02b473a81c92b463a040f981cf0f9a46541048dbd1ced0826171820283e701ac05d8dbb043a083c73b41cf80d636ec0f083dc815b00240038e6f1cfe36ec10f80ad1cee0b8c4a940adac7e002673f806b015a39dc0f982091d020f7401280811cf2073c0418e8500d602dcad18e7500120b7c0038e6f09d6041473d80ed03721f343f78f70837301ac05e81b8841301acaf681f300fe39c40418e85010239e403583dd041221cc0e7806b0176503c0e8822c841336ec22a806b017a334c448940f1cfa19d43a882ef0e4e52d42d284892a2907ce0038e6f031201ac06980bb1b76016c46191b90f9a46d4104810503e639ec74081e1043e39d490c9407045b3a0c331822884130f7403541f3800e39bc0c48dbb00b601ac06988c30f9a02f405b80b5004a334c27581051cf603b473e82ef05f6053473a81b99ed25674741414d838e40ea082d25500d502b603580071cde07d473f80d3004a01bc3a98903062639c4054c2d302d5001e0359255122239ec0568e7704fa36ec10e80070f9a21cc8ca80a9020a0b8410280130871041600387cd10e602a473d80ad1cee09f46dd806b043a46540128e8701da130c21a801304060b7c8c18e7c8153001c3e680ad1cee36ec2298e8705c215540548e88800f0094037814d1cf602b473b82df08ee09f46dd821d00d6133c73993d91bee159c3fa800725fa209a056c02500de33fc6dc813c8153133c439806b1b7610ec22983dc80d701ac0828e83050e0414488406b815a3a1c0dc81051d06019c03580a91cee09f46dd821d2afa009403782091cf207cc740803d08aa078490e87cb0f9a020c0058663232a3a14216820309ba0b7c9e48e7f05c639bc2bd813c83e7082473c8089015a3a1c0dc81051d06019c03580a91cee09f46dd957d00b601bc1f081f32372020c74284dd2792034473f829b2902041474180831d0a137497741f3841239e404480ad1d0e0414741806700d601bc0f9822d08964f240688e7f05365202116c8211b76016c035957d037202a473b827d020a3a0c26e8e85010647fc400821d09c63a249fd883f056e0e7c06782091cf201bc1168e7f05461dfc1cd935f05be0c9c1a182031ce2003c23a8162854701ac0548e7704fa55f46dd805b0372041474184dd1d0a020c3f6885d09ca1b04745422d80d602a473b827d2afa36ec02d81b9020a3a0c26e8e8501061fb445b821d09c63a249fd883f09ca3a2c15b839f0f06179c73e8e730c160564a704209815a3a1c0dc81051d0601ac0548e7704fa36ec10e957d00b601bc04081c31b3e50248dc8663106a237c8e181e11d020f840f9928508963a2c0678ebb045a1b041cf835d254239fa0f9cdbb00d602a473b821d015a3a1c8e181e11d02041422f8e8283c300f422a8e92815b1b940828e8309ae019c6dd806b015239dc10e957d00de02b415193c91cf207cc331845d1d0200f40f0888523862084039812322f507860f081051d06135c0f9866308960f541048e851d1601bc05681b9004a3964239858b09124ad42198e89030e05b473844338c4639ca0f9ce8b020a3a0c26b806f00ce02b415193c91cf202a473b81b900d609f46dd821d1d62466a056c2091d0a020c0828e8309ae06e4033806b015239dc13e8dbb043a55f403780ad1b3e07cc40340ad80d602a473b827d2afa082474280831b76016c0dc8e8b266620fc0828e83043a01bc331845d1d0200f4056917483e706e403580a91cee09f46dd821d2afa016c012806f03e6441400282df05c645d426d8e6e854739fc0c4818d1a0d078608281e0841304147418209020a3a0c3318443015201bc0828e8300ce469c03582a51d1610cc1518e7f07d2022c26b81b91cee09f4abe802519a64434a3f8e6f0abe158ca06879d006600d42198e7f020a3a0c0dc806b2afa02a473b827d28fe39bc2b18e890f0606342af83e909ae36ec10e805b19a6437421b897522e910de012806f027e04f41788e7c8867041474184d70372019c03580a91cee55f403793c91cf21194216866328420a562ac82878aa239bc0c58e888413119421641b9820a3a0c033806f26323a2c0dc8e89098a132c7438e8508c6469c367842c837340fc082c295004a01bc10482df020a0a1a0a6ccff027904160dc8209029a39fc6dd806b015239dc10e827d020a3a1c170957d0f6a01bc0c58e891ce639f489b81591431)))) (q (q (ReplayFast.packedGroup 6 0x383e072962a9c1b1d8c8ad4e0b82b253ca07bc44f01ed37de06b93b09bcf0e04a4d4ddd8b7651b26dec5c726cd36ee2e595089b730d54a8b4db78ea6534a6d7c5b528490fae1f083eb0a91256e4ad896489cb1a9c35684e51bb9368e1a8942a9b3f03849954d738e522ee21dbc05122a10eb61d683b70ef9356ea2990b49a7b0a7410a4d218b7a100c9ae4d1f8e521f0471888cb0dfe27ba68ed1e123b5346ea228e30918b241c4624d15a742458243dc7a510f5341e3a0891e9a030d14842941a99ff119c40b4cf58d6638c247fc2c311fe545a676d40f068d338608887fe99b715541894cd98e1a0b9a119c233069933562dc81612925334e2e0930499a318dca504ca5a5ca00948e74c6589c2473a627c7611c41312634a842298731cac31b86b1220227ba616c04f1fa1300e0ae954888c31ccc2304ae38f5a173c9514adfa7524a72101c3550f5e080a0f8c05503e1093e2118429009e43da124c249049e40e2100c07d00b60354787412b81aa00dc03987cd0fde21cc03e805b0316133c4a09175002204ac100843c953b0b4c08393128c07086488c46018c02034430195f28c03180436d8ffe95331cac3968c6494eb1ad4b244a738a8e20ea538c62d236529b60298e3c906320c466d8e9094d74cbc4ab4a63acb24bfa0ecc23d03b128962638f969443151c08b4a1d8a8a045a50cc30d061e0a741ef49f583320e6a4bac16106b624a49a295d092df18dc91c487b90f61e624aec37305a64dd24acc37910f64ffa4a9c767059a23a24a2c5fd128714a49b5492d898613da490ca732c0a29c248ec6350dfe3eec3544911820a1c84ae0414580ba016c0a2490ba3b623ec483c8672a1923fe0f5920503dd23b686386ac91bf16f49f046eb8dd61df246ec5230902585c2a440ad8c760414aa889d7009a098c05648b3aada22c436848898cf256f236fc6df0f2921ee3d283cd079655bc3cb4877a2b2244c42888a9297a0cb242bc16b02e2066c2d3483f9cbe123472e482392fa3eb2410c82110462bb241dc053201a10a2418c08d19b63e1c1258f94905f023412289d2904b2e242018b8a90472b7c41083fd15c520864a28ade903f2eb40888a5c9013038405048078f62286a402c6c71971200e94a879890030d6c1b38c388feb135424347eb89964f523eac5670986517a3e8c0b5017e06da3e5c7c10e0a19423e4c353046e0b6c85447bf923e1f24a5047b586aa58023d9d38f24e11e360258e0a8e8f03ec0c7816c8e230384025809c8d871eb43be46c18d8e1abe3a594b08d0f1a2c35c82688d0b16cc2ec940b0b2119f6356827509c2439a24cc5bd09e21264a7a467b806208fc14d861c8c5f120496e45e78c9204122b2ce41211e115484545638ac61594709821b1ff5159610f82191c1d158e7f58e0d043a3f9a0f6c02d003607b22b0c7671c61138e0d0884c89b708dc1a9827488ef57fc94044758ba23e02232c7ad21bd11863d6939c88872ed45598b13196a2eda21dc13505a63f0a21cc6c52b1510de36592c28863107421844338e0a438a1fbc77309790c465d982e186220b848e743ef8e021bf42e1936087bb1d740a187fd11f10b8617083118e6e2eea170c6cd05c10bee37e8ed885c31ce465287390e76300c2f98a0318924b94158c35914750a8e01783f6852b04445d3428788ce19fc216422d8116137c9f442299f463d440a08e50841f0d441e6420b833605ca102d4f70d51080e16183ca83e71cbc3a387ab25e20c341e5831129e107869b795df0d4d073e35a895c83831ad404785c5107506e611b86ac829b00cc091c649047a041624086ac815b026c07291308157170c2df8c9e80df1c8c38d830a80d713140c688c2804b0a849f6400f827e045ca27400b81f605b2004ca6314d60d841b38a6c800f013ca8f4005894a0282001c47b26450006739800100d6039c8028e7a800301ac00080031d0639cc9ec84c525e5000e03584c307b9000600480011cee000c1f7806b1b7645bc73a821f2bd9000e0008e770012000c09f8e7d1ce60bcc94640039ce6000c0dc87d5108a1f3443980071cde060c7388009000239dc0828e7b004a001417e8305052a3a0c0058e75015a01ac069925a801701ac9ec80bb016e02d40128cd3038e0534740820b04510016035800303721f3441780071cde060c7388009000239dc0828e7b01a602ec6dd802500de4fcc73c920903820ac2001c009000239dc00280071cde01ac0698dbb00b645d4001803b233e39d416f81ce800b0094040807f03e500060048e7d0d0a36ec03780011cea06fc03580d30176002400780050f9a465410182df001620bc0828e7b056239e410280071cde02ac9d6945d030639c2005c0011cea06fc00780050f9a46541018e7d001201ac0698dbb00b6048c73988c30766002a002c0011cea06fc6dd803b001e00240038e6f00d6034c05e8e7d1ce64f6407381e10ace39ec7408e83052a4bbc3319427241e46ba000c00f00d602dc6dd80251ce64f6410787cd03c23a04000882722fa21f40028081010639e4b128e84800b36ec03580071cde39cc9ec80d31faa3a242a88e8308a64aa42b34001801e01ac6dd80011ce64f6410787cd03c23a0402a8005001239f41d9813f252500166dd81e11d0201ac05b80b5004a06f400280330ace0f84741420f801236ec0038e6f0002) (q (ReplayFast.packedGroup 6 0xe542ee8b6106ba0a7c144857d12162d7a144cb55022e0a24525429f96aa15d42bb8117063e0a7c52545dd88fa0d541a980c704e20d6c7af847d06aa0d4c0638271072a17745d88bcf0afa15d408b9301036a27622eec47d06aa0d4c0638271059a1deca2585d526a2057488b953888fb0d541a980c704e20e545c38b4f16f60d9c23e8b850afa15d408b8a4f051306d4144447d86aa2d3c5c38353018e09c439f83670ef6243c3ab85d511e24d4442885dc853f04447a4427196c60e541388b7516d22d341b08f5f16e615f408b81b5149a0a260888f0884e315d45a68b75203a2dca07fc5d52215031e2b782711e061dec1a9856d0a521de43ba829f018e17f4adc8f4f263a3bf49bf40c786aa0a7c1a9860d018e1de43bd827108fa0a243a985292ac603fc3d984311d6200cca6a8c15061e042c106901a8f671dec1a982710a5212043d949218d120c3a07fc56d01fe1a72306c57106aa0c9214fc355063a0d4c1aa87750c1a09c43bd84810a52585c2d693150ae24c740da944f053d18362fe95b90c071d2c3cc819910050a7e1ca8009201d0a263a9852905aa4594758830e850b57342a442718eea1dec1a9835504ce15b47a88eb10ade14a43bc8ba316f21d7414288f10ea6214413885511c7a4d444f8890902ba190433b82cb0d52089c1988b6684e31dd43bd835506a6099c07f856d1ea215ac2b78ba30eba23e44608b79050a15c40da8eb10a52558c9bf85fb0bfe0a7c2a482a328e2180c9d4804b0512490c13842898bfe17ec2ea82670eda1dec118825d2cca03b427582888c0714a43bd95630ef254c4320869c853f1dec1a980ff0ada14a414f95cd10ad0a7e3ba877b06aa0d4c13385471d6215b47a8856b0ade2e8c5bc82850a524dfc2ea8571036a162c2d1829f0c050a263068b9c850b2e945a98b6706ba3d7a07fc57101fd0826144828520b503fe1aa826701fe106c3ba877b06a615bc2b68f510826108429495630ef208242ea863b174a2e8c4878b7906ba0d844f38bd28c0729e454689211f0e2a2a14fc325289d08263bd83531d6215b479a877b26a238f41a98eb101fe104c210856d0a521de410485690e4e041c74b42098ef60d542b581b501fe151c1a98eb10eea15b420d8f510ade099c3a9831f289e29e45348a8d203a2a2a0dfd0071ef6403c7fe8fed1d6a09f40df8603041103fe294877b0a9215c414f871b0aa603fa14fc77b0ada0d4c2b785290a9215ac2b88eb10f66558c3bc893b0e4618e448489f10bf617fc14f493b8ef23d5ca71429f86aa1de4391863f0c72197414f832514310a7e1a9893b06aa0c7c0da94710426490c7f694492022401c7bd8fbd202638547fe83d708a2036c03f80f32619099e3ba877b06a62f64133856f0ada3d44294956306aa1de414f856b0a9255042b88eb10842196c0da8f972a620c940634f97872a125e18f900f289e002214fc7750ef60d4c5ec82670ade15b47a885292ac61de43d9856b0ae2151ca3882a3053e18ec7ab9530853f0d5418f8353036a1a34216829f072a3854809900f20222f6c2288c7c853f0d540868c0f0eae23c4406829e81ff3d5c07f8112853f06d43b69011092e05fa10bd0cf042e0a7cac8426797b21a541334f9585da0e52133cbd90eda0d4c1aa8267170a2aec34b87750ef21dec31d8f4f179e2dcc1ae8b950d1a2f2c39e8f950baa17ac5e084f12af53e565e58b7306ba14a49a885a702ba4c74216937f16be5744a1694d884cf1dd43bc877b06a62f6431d8f4f06aa1a5c1338b7b17623e264858b689f0f0d744874f7788ce15a27a7c5290bfa25c43a58799205e28160cc8c2484cf2f641a983550ef61dd4133875d11e223bc47c885121ae23045024ebb9d6227c2502c68d1e1e3aec9a88a0502ba15dc7a78c1d16da2f0c4718b589e9f2d945cb88e316a13aee3b685d50bd6183c4edcb6d16fe46245e14267822e0d4c2448bd90c760d543bd87750eba23c444e8ebb04ce1984894842513b61624aa4931d02d64c4c065868d0de60c94108944f289228f24edc589092755242f593130c65099e4cd8bd90c7614a43bd956306a60d543bc87750cbe4ac413381e713b6098419284852b2254c44448f4f0926125c3728ee69e9f3b84841908b1c96419c088922a9d771db429e877b0ef21dd41fa84970cc24ac40004bd98d621db43ba8ebb17b215cc2ba857714522eac7a78bc717220ff439b8f7697b30d4c1aa87751f0e1ac45b78f0f17b13e1e3588ebb06aa15f42bc8761036a12242118bab17220ff48084eb18aaa4c749a84bd9978e3ac45e44a7b94f62f627b8c74f0e8a1a7275dc35306aa1dd475d4f6982ba4dc275dc6b11d763d3a7a8c5fd2c9656e43a5931d0daa27c27a7cbc91e1f1b1cb254ebb8ade1ac45e38b6f1d63242c5c04e978e46019ca8f81d5102e1aa2748c60527b5215e42b85ac9d1b041c0b84e8b86ce1e22669c6b119a53a262da952e84130a2410445bb8b764ca2743c73320f511f623e96569d0b0d4cafc4e83832a4ba2740c4c7296939fe2df817a9cfb13248d14e7b891656da3dac7af0f6939e6261968285c3182c1704e778f424cfa30cc6192cd11f9e0c887e69ceb1744a5f46458b8e594211cc645047139ce06a95d49ce30b0c93e4e6f806e57d272cc0652b31393e18a95a69c7b17249a94e198e96588a709c07d22ed) (ReplayFast.packedGroup 6 0xfbc24b8b73018e2daa24bd14312162ee21f7cf89175d09c607f856b0ae615d4055835306aa1dec3ba827117622ebc3a585f305621e62138c5c304e225ac3499301022250e43a585f30f2a1e6452b8a4d14a20a841ac8161092e0fbc1c88a4b2ba244f486944978a3614dc45188f922ba1b5440f43ef87ea0ff452984fd0c66497425e427184e22dd45268b6b0e9617cc3cc8e8906b23db2138c60b05121d2c2f9879906b209c45dc914314bd0a265dd914314c109c61388311269509c63fd81611136228c42788f926aa0cb207fc56b0aea02ac1aa80ff0eea15ac2ba8b7d170e2dec5c28a4f0e9617cc3ca8e89114623e48ae86d5170503fe1aa8b7d16f62e1452780c78222475a055c35306aa031c07f80ab04e215ac1448b8707de170c5bd43efa92e2e12138c0ab0aee0d4c2b58289018e09c41f788c50222125c5d843ef84e202ac07f83530ad63d4c14480c707dd2316530928f14a90fbe2b5849716ea2ec43b383ef2b75125e3b1890b0e6e56ec5b4427181fe1dec1a980ab0ad615dc2b99549263a17ac1aa82890a522f3c138875326fe27c419284968d27297c0888bae892f045c98e8497153a513c52f4271822e0e5418f8bdb14be3d2498e8f9b02823922055c35506a603fc06380ab0ea609c446289090d2624241aa8353018e03fc055875304e223143a78bbf16da2d64b068ab492130d4c1448bc306aa0d4c1448b8706aa0d4c06380ff051202ac3a98271118a2424490d53316e924263948395170e3abc37c8d8a918b0a245e78bc117b61d8c1448395118a3abc5c248c59b0e1be62b8831e84e302ac3a9874f01fe0d541a980c704e21be245ccb6311c62d3a138c28904e21d8c7a988b91d5e1a4c5ed48b98d262e1237cc35506a6031c07f828901561d3c3a982710ec63d4c5bf8ba917ae170c917427197862f3caa185bf0eb102ae138877b0a5202ac2d480ff06a6031c37c82890e5217545e18b750b7e1d9c4a747038ece0d6c91746f985122f3a138c0ab01fe0d541388b850ef614a42d485d501fe0d4c0638b7306ba1be438180ff27891be637c91491a2a2f02381c763129e2f02138c77b0a5202ac2d485d506aa0d4c14488b90ef614a405585a90baa031c39487632b6902ae06380ab0baa09c438194970b7e0d541a9828911733d544ed470386a60a2438185bf17851c0e1a9828916ea031c138872906a60a243b388d5117a02ac2ea9161178509c61a980ff05122f3c1a980ab0baa03fc1aa82708c07213c381953884e32dcc5c28bc1118a4582133c35d2a7a54e2055c35301fe0d5406380ab0ada15ec1338289179e1d8c5b98603175d099e1a9931d015615ec2b68355036a03fc14480c704ce0c9413842878e7222e2138c117001e2a447834267a92e308c4858266815709c4294877b0b4e0d4c98e856907d213740ae83550512031c3bc90dd050e0b2c055875d11e22144394890917862dd42df8fdc92131a4c5b6953916fd02ae1aa83530ef214a486e82891f2a2a7407f80c701562e145e78b7306ba1d8c69a922e815703fc1aa947b0155125e3bc8920850f0fa426e931d050e4374502830884e314a43bd8353263a15a407f835505121de4138818f02ca125c4f8864114ee0b74a06953e892f0e542b6857b022e125a42fc35b2ba11a4e2df9496853f16fc76c42718a521dec2d38353263a15a43bc829e81ff0d4c2ba828906a609c42b780c706aa03fc6118b6716ea2da45b6876312121a6c5b240ff8ef615bc9d787670d261a6c07f8fc110c254345d28b9712122f0a34cc57d14b103fe3b38bb106ba5434917886110be1be437d885121ae452407f95388d272de45bf8b7b0e5a2054466890916ee1a643498b8112de2e0a484cfc1117a53d2301c72d1f82218445e85c30ede204c3018bc32a1a2dfa301c60314c2543452746038b861dec088916101fe05e2138c69b04e111f63918a1884e315d42b787450a521decab183530ef24dacae084810baa17fc612816b126e1c9c00d863b257e275c1328097086e1aaa133c5c31889031e063869b08fa17541a9828904ce0d5413886028d1311ac8984271818e11f42ff835304e21d4c29483550ef25704484931d184a337450c460da5fe4372063c6890c1a11f42ff835304e21de4063857d12121a72063c77b06a61a2423e8eb10bfe17ac1388753018e14a42c483530ef21d843478a19184a5702484c5290c8257046128a0e8d131a2423e877b06a63ac42ff85fb0bd609c4144875304ce14a45d1868f06aa0d4c3bd87790eea1d842ea893714321c8c16a89092cca53e4aa549098176541462846898d1218343d9c7550d391a2623e877b06a61754138828904ce14a41aa87790c8232bc42b848116f22d9c7c38ba48c1b11f43bd835304e20a2413383550ef21a543068529090218ec65788568c1b1754301cb7916ce2e947c38ba288fb180c138852906a61dec9a8931d0b4e4dfc23e82870611180e23e827106a61dec9a8931d0ea6180c2bc868f13e1180e1aa8cdd0a521dec2d3848106a64d4498e937f0ea60d543ba89f10d8a54fc2ee825d184a1bdc1928577293d17763bc8689062511f6138852906a61dec9a8931d26fe169c3bc8199053f30942338908851314a43bd87790eea17f4b258f4f0d3e169a138c35306aa1dec3ba82710bfa180c4b8427188fa0d541a980c704e2))) (q (q (ReplayFast.packedGroup 6 0x28aa746c77b07a20f4c0d480249d131ccc9674e7f885a1aaa73ed4971781362e55e8d8783be2c7269ac71b0d51347e3b18c389a3b42040004d15a9aa557a66ec40d1b753146040827b2371311673e92492b2d307e11b9590822b12e408a84b49693307c64786b51691307e35986b11679272e3739590914b18dc4f7461189024c8a1d2c73d0bb24522196c7650ece2daa144c16110bd031e1ad914d2b0d02ae196856f06aa0d4c0558289052a031c1d28b6d16d62da434d8b650a361a545b785bb114a227443388bd07464e441ac86c116e90e96196856f01560a240b08ba70afa02ac196828902c2031c52b8355036a14cc088811721710a565be816116c50a261968c1f018e02ac1a98355074a15f42ea856f0c220a545268a5714aa17644e58288852b1d1434d85d5021218440da856f022e3bec14a85d9036a045c77d81111762272e36390c88c232db45d9857d14b215bc8a18ba88a77217ca169586874b0d541a980ab018e307c196869b0e8a0e940848fc70afa06d2084c17102de3fa4084802f019a112c2b443a5865a15bc1aa80ab018e0e942be85550ec206d408b944f14ae17cc52a448f8afa29421d2c69b27de2ecc5c78695177a15bc5d4851b08021644455889f0a7615f44e5432d818e02ac9f78c1f091e0d4c1aa8775170a2ee45b98161065a2ee45e08c4511b6218445e8913074a184415284eb0dee1ae4363878b179d31161ac835d0d822f3a196c355018e17543ba848f01562ee45e085d9179e1d2c3cc8359170a4fbc9e1835316e6058442888a9065a0cbc38782270b2a11bc96e4c1f891e031c055868f17822ee460f85d50bb237bc5e74c1f891e1a3c1a98b7301562ee40b08355170a031c5e08c1f2786236e42888a9065a1c3c46d4c27833605ba60fcb73170a0d641ae884d179d2f6e28d876726c12f6623795f694f309941368661272a1ab2534c74b07c23a4422547c3808246ac3e1497597a2307a494c799118223162ea9160891f0d5406380ab06a61dd42478b6d16c62dac4628863117e0e8c8b0939106b217549a48b74918b0d4c247835516c623cc8698a78891f031c05593ef06aa123c3ba88c516fe2ecc4ba816112522d6440588110ea644fc4278865074654341ac8bc30f3217542c885930e1e11bc198822725b9231606380ab27de0d542478a6916fa242c4628bba953b1ce45db4a6992523f8c40749978daa4c8a2f9d4551f1a45822eec35d0be5123e2ee80c70eaa29a4247858892433a340b7819926e9123e06385dd12421d4c05593ef153a0d545ed848f17522dec5ec899697b74fbc5be8bb312162f645dd448f8a36031c534892101564fbc54e87670ef61de40b08bdb171e3b643ae88f1113a22a43c893370b220fd4247840108de17545ce8bbd096a12ec13686610e421c8c31e84ff21ba4e025edca9d02c2031c05593ef0ece1dec5ed8ed90eba23c4406889d11521e4499b8daf07ea123c2378ba51cfe023425d4bdb94d224843a98a9d0eea1d74478885111524cdca2a846f0baa1e643ca8359065e089c36d86ad0e423bf49c04a698bba02ac2bd8bdb14d209c25edc0c70bba15ec4e589210ea602ac9f78a9d06aa2dec4858bd9176129a606385dd0af6272c490875301564fbc54e83550222293c5ed8bd90511272e5d4811114b1265e5d38b7b17b62ec2490c9210bba2d540558b5706aa031c5a78b59153a058428d868516c21d2c9f78bd88bbb031c05593ef153a24841aa85dd16b22d5c5a78bdb16c223163a58bd88bbb1dec1aa83530156031c0868a9d0ada14842a48a69081e23143a98e8d02de3fa4066819b29ca06642ee844a918b1dec2b6899b0a4210c42a4840f132e535461188c51421265e044808b135a4b744da899717b6272a611d4d5006619245084a698ef60d541a980ab018e1d540868921153a308c2b881b50a4215242b68a69084e006c02781710eaa0d5419295f094d30d5454e8767018e1d5405593ef0ef604342b683531242308c5348b7716f231145c04a69821a1dec290854907c60f9c356826506a602ac017817107c21de43a9921b06aa031c54e8571036a29a46134c458d62347a613c753021a57c417682f11d6e15a41ae85d51bf22f0a534c3e714d1308e2b6899b0a421524aa089470842309c7518c22984f15c40da856d16b22d445ab8b53063e13c40b08fbd202e527c0b74c238a42535450891fb26ae23140b780cd0336112ca724c159de616ea5edc5d91f0d2f663ae88f911821dd451d94790c1d03fe06c80fe97a70d643604a9d92420d4c1aa8b6314f30d4c05580c7184e2db45a68b6b0ea60d4c53c8b711bf217542ec8def16e929e61a987750e7240c451d85d50bb20d643cc8b7492430d541a98a7916c60b7c063877516da434c7af901d11f20d6449088c12c1e1d2c8b085d510052a4620b955094f302ac1aa902116fa058453c4a8d8bb217ca53cc73b0eae23c442895d111c60d643608b8694d31b1c82490eb0d4d2816270848693cf11bc35549db8d2a2ed2481c4c1120527661cc8293210d25c60b08bb892d734741d1493ba6022ec249bc56b022d242611886aa918b1c8c7ce489b844e54fa40fc20d29dd17ce0b085b910ed031e2bb80c6892f44a450543ef81aa50ca138c29514ad03fe24684c11039031e13880ff0aea15ac0558353018e29344858a5e818f) (ReplayFast.packedGroup 6 0x54a6a5115802a5302885c0152835441e00a942a93c700544f15105802a491a87cc01527d5439e00a93c893fb00544fe4e69802a39a2871c0152485436600a9330a1a7005492950c7802a43e2854c0152269034600a80d0806700540194527802a149a5f5cb95002a123c3a5957f1c3242043d08a9921522e442e18beb0d661b1c4f98e77071a034485cc50d0dee0b1458650a9891e2a64a218b9117d61ac45c450858d8e08dc8424c7386b21aba5f5c1210f82235447988bd21a6457485485d522c22faca658c72a1531e846f790d917d9421641f87949f2f04445284ef18c8e5262638c5fd18e13aee36384810c5e38ec0eb871b1a430a6473b4cd58d665982638cdef18db1d2c75d448f9352123a634c6c70bde11dc4c7926f0e3a1d34ac793ad2b7d280e98785aa8be717f450140698b82100c69086ff0e0228dc034448f971617cc5b28b8d2286123a462c01505d20b0c363908f1236444c28684ff094655b47cb86a68be72e2c5b290811de2325c54c81210be631ac6378b3318d21accb2488f118da253a2f9ca9918e21e8446286b30be62cd2462cb950a3604843e088f322ba434c66a812111ce230436388c50f4237bc3ca874d17d933560908c7328d63352638c7a118e217ce0b085f30baa1d2c36387949de33bc400a87a10d8e27cc8479091210a1bdc28684a325ba1a9cb3f82310e36306c0d08e76a12302ac3be508f802a27cc36387a10e261c540928e770f2a563cad586f703420a649104c6d8baa45746f78c6ca10f57dc34e5085802a0b1434e8def109a57dca9f84df2c65420e3209566a1031b1c8e7507b88de4be283cc2270d51254e4a9864d0f213bc67788b88a00300543d0957126724002826c29903ae3844aee4ef1971640fc5c885c10d8e3fcc5b28ef1209a2e32778c4030d623bc45c9504d8a3643242ea88c7227e55d241fd2dd107e563a81fc69d1fe700546f7884d03421b343a487a10c8257dca9f960b21da384424393c91fe6559cb0a801f058a13b43bc921f0ded3f9e32095f72c1643b4243803126b53e5e38d8e769dd3334c7624e118e3a54542d092e09be30d541e949a38c761cc471d8df10e3a1b8c4d14df1802a120431d86ad047a57045f48c67067a107c2089652829b319c207841d029931de39182d31c221aa2633c0152b82059c9b584810b964be4898850d1f2e10dc11d86aa97d30054ae0816926d612041a188ed0d5643e428680951ded2b8611b93dd037127ee2108dff0a9126f6051895f009a5542090c76302422e5a4d8c24f2261268e00a8ea30c760f144d180ac824304844d4c7a11e1d268e082841f047a0ce474c499b98ce531c63b498f8b8e17bc390871b0b4e1a7c23b492f8b8e17bc363926d2b1e11dc19a87132501053600a84272b8205a40a648bf8e4e1f1600a90c68ed704440bc47098daa562a23bc5ef27710f162e5877c82431d943d086c70f8a31a43b5812110c622fc49782a50dee13ac23b8359078a49ba23bc12110c61d9423b83a3186504863b286c702421c2437e88f310961d5c6378ded0d1e0d641c48ae118da451c5f4492f8eca11dc6198bd307411f163a587a3024253143e285f725c11f1600a87650f8a31bc3d18477186627ec09087090dfa1b1c73b868f15c20d641c4838d18da2fa406881fd1bf60b9c152914c8f8b00543d1876508ee30cc4fd81210dfa1b1c73b8359071a03443e28dfa907f191cad644778e9604841bc8e76880f4ffc38983511be205a40b3847683ff17f479e41218ece2d92062d1530c2902de1a1816e814b0ed47744067802a3a5c11b81b90d561c8c53280a4802f20fc6e54015802e0054a2d406588a241e2031c3d7080d00861eb89bc802f266c2bd892f002e15cc090813f064215b40108063131e268c8a189a880c715cc4d88066804307fc032806305a60dcc18940178ae6031405b8021002e3f9c09f856d28d1270610c8cbc936317544d88df913813cae19083c880cf019c031912c9bb33cac6ec821b1e353fae228902a83ff07fc7f591dea077171c36150398b924e2281bc7730ded40a62c58486a04317ac4f8501b8e6218c2806c7652aed029e0538074a00b0d649374d218d6234827fdc6b10c6e48a20ffc1ff125e3fae2bd899a9fcf15ec49741ff827e266c010801703fe04642b994729f8f3f1c8234fe386c24e927ecd04720663f1e333904c9f8716e47ee4fbd9c761c849b54fb5847a0d327d6c727068a579a4acc35106f250a44ac4ac78e721cec5634fa38d4e1ab414d95e69f3b1b1434e4f99859a2d627cbc4ff0a1a59927cac76120793e3631e9167082619827c4c391116122ce459956d0d5d247e1ad891f227245727c3c48d11c93afe75f81751e213d360438f4c9d871dc43bc83d28487090c7614f15815609da006d66b001a3c52754c07d01063aa22d0c5a109be5452760d029092a3b027c2c72b0e5a32827b6c4c1091a13d48f380909ea30f5c7a84f55a92a54027a8c06109a246da74cc72712fb14c42978032904725f44118e99092a3ed27a7c11f1f0a062c7e344fb898e13ea79ac95714161982784c4b326553bf60dc84e126853bee02681ee9bf7145437b4c2f8ec61d9c617428382ae28820e1c1c3050608aa6f4cde91bf53bce32482350d513a5e1a9823704e5377e0448dde9d2301fc90a434183320d046124a2b88a6)) (q (ReplayFast.packedGroup 6 0x5560aa8a1c8cfb19f435441f3862e07ca3dfc72b0f951d063a087be9a0316fc891433b867634020e7c5c5039d28961408a24a2a302148a851438f5e450a3eac4530fa910ce3b48432905f0a9441748dd8b9623726f0c28b1bc13a7ea1495a09c273a7c7095139a85244e2930c7ad269d49762dc8b9a8217057408549fd871a0e2c4fe525b8eea09ba92bc27d28ad4956303928a98171cec39c8c0aa4a7059c8ef85ab0e4a54ea8efc1670b593ee61aa91df1ce13c0628981a9058e03b26e2cf011b8a3ee28d2c5c3234922c61c688b091731cec96a4295852a22e2575c5c50b7e2baa908c1a72421236e1a888da97e7170c2e28bf2a42b170c90a524b81c209ca924c161066131d6090964918e944f689e95faa48f0394139524581ca458a921c571064148ee29085c90b4e16b48c185ff1849346e68d92398e0e14da91acabf0f0d48b61ce83cea4570d4c914d1df04dd489eac892bb0db6121a909d40f2425488604b84b8a43f0aec0d78355079d48662e185bf175127c62fe85c913e10e3e1c786d3295948562e28ae6a4270844148826e95e31c8c9ba4aa595e22a92908c5f10c65483e398863b195d48260d08608987730ec35a8b2aa40f03b421b51f996da0d745bf4205a81e08128f9c6c92161479e10894f713a904d618a837d026a0c228f0c6b51619477e8b18272a39f10848e4d1171421471685483cea383143427f80d0a36f02f406681b68bf31d341c885f90f3146be3598560938f1ac44e34ced85a633b28d5c5c70ef933b66769450a34f503ca03826ea34b171464050d3a1a6530a8d1c1d70d55466e81c95d31279466639085a6a32714a42ff94e4a32302e405e860891ff0d5447f518d87220e3c8c051838e66148c39351818a02144c068517f870a0e1c068517b8e4a0c042b451458b963bdc2d3809512f93bee1378efb04e5436e28180d0a09b04948c546838e421a0c2b4503f8e6e16cc2ec945895bf148c56f4ef98ece4e12107c373041d2b7e3998ade9cff1d8c86d4d3586fa0342635c3532b05318e5c685d9171d306e8019399299124962958924951b170c2e28c5291b73ebc89c483786ce55a42ec816111b6244a0e1cb95024f1ca4090903f16a2318409381c316ca2e4441b87b518362a348b78900951b1acc5864837971a0d9c3d7872902422a3460986b10d66315c59a85e586aa3a220e1c56b024f31845a8873b23b623c44778851108e2d941b382cd1df22384a0e82e70baa238cafd811f02be179441b81270b8616fc6314127831604849c281c310661fcc093813f0b1120de42895fb044e238c35c8c6b0a5254fc69a8e7f0ad117968ed88f110a257ec471816102ba0b3447788470e760d9c1738ef911c2134ca0e818b0baa182c5c885e50b8e4d422f2c12117a24e140e185e5116e20da4a9c51b12a540fe1bf880118c225ac5bb4c6186fe2e5a60dc36721ae213c3c485d52ba2057449e4c1382c216e45f845058f6214125f8c901109e238a5eecfdd11e12f462e185b918c125d636b86d901a120064ba8bdd12ea2004609497592ea0d6c5e88bf0875b39dc1c083830d8e1e8439985d117da0eb460d448f8f421b1c8268e7686ff123c2b7837e98e32f9c62d81fd15b920fe14c883e86ff0dfc5ca4bed858e45121bfc48f22ee31c41bc87331cc616c41a8837f109a45ec0908e9d0e52048496f8bec98e345dc3d0848f172231c435986b1207e45fc66a8ebb166545fe3da83551d12315281fcb9118e21acc586858b22ee123c3d083551d1240fa638d17f091e2e342e48c70a2ff45dc8bf837f86fe3c3a8bfcb6517221ca409081610b722d44480884f2ba20d644269257172545f6a16832aa2f71e842478e892c0245ec8428cd4a2f71e8424796011d12316435a8b37210b1d2c8424c6b82c231aa842c7a1210945de5ca8b7705621b02453c8a70b294136826883ea2eb16e42e28c54a2df16fc5c7516d821610c401951658b8a16fc62b4c6d8bfa31b2877c0bb21dd1e763a486d50f3942b605e80cd0361181630280d09dcb42b4509ca13091a122c7704a13a15612547724017802e284c24584951b9942b677390bb092242b2060c37f018244da36fc74b0c0a1b7a866c19d0ad142e69738b929e1f213434e450b858e1e942854ddf858e22ce70c88b28a1742a4368850a880f17bc203448f891e2e2a5f5c0e301412a66468882d2199123e6ef8beb0f423c3c70c848f0e862a645c891650d6655fc3d086c713e639dc1c690b901a145962e181210f82227c5c687fb0afa3e5a6efd08117d6123c3a1872f0f421b1c7878e771bbe432419a883e9bbf1e8478785d30ef9005600a8dde9e9b00547a64e99802a3a624bec01512f9256600a89589eab00547aa4e8d802a3a32611c01518450ede00a83b69b4700546d14d15802a3452272c01509c9329600a8ca48c030054300487b802a21ea680c0151a0123b600a88ec845b00541164643802a190a492c015124910de00a843691670054459515b802a469a003c015000d454e00a95a2804b00540124c1b802a306a8a8c0152ca92f9600a8be4a29b00549ab5147802a59927d0c0151f41450e00a9602a2730054a1d42bb802a0aea89bc0152ad944d600a934ca25b00548d246d1802a1b42890c0152add446e00a951ea2330054a984faf802a3eba705c0151c1513f600a84fca22f) (ReplayFast.packedGroup 6 0x47bc5a153358c761cc421292cf1396283ca8e533389421b949b74c8da6de305c37b95272161305e37290eb26dd05be0b8816f005a032c11f8faa97bf1ec48d54ad18f222f7c1b383610a6e305c28c937a959f2b3c3c88ad08fb71ac43598a9e83ef0d9c8ed88ef108e23c442888e1121e134c39b960d059a57ec173822703ee54fc3ed86b519192a965658aa51d392bb62e385a8939754ac4e54aa195421ad45765331aaae41124adc18b12b54ca6ac8936f047e033c8585327846a19f2991cdfb01a14c76871931ca5e3028c050801b25e14a160a8856895df10b494286aa95472bbc0478aa2a63b1b1c3d086f723021a7298cc47b01a14c3e12994b928794c36532816ca61723544249586907f1b1c3d0874b0d824b5441f8794a60b1b1c48d46e18f4a0e0437042bd81760af414c922904e612c437b4e438e921b547218996990b17142dc8c849c87390c889530183be426a7fdc4031ff50e0e36086c707020e0c97fd1811e8d2bce2dc85c315e5074e10995cb03a6563a802d1610baa40141d14d218d8e4b74353871b1a41391e3d086c70c7656449b78e47090602ecaa586970a2d391e9f1951b047d390e2cc8ffe9bcf0e0c0b54c9f9bce4f8a645cc9f0806322a6f1ce471bc6390a27ec4fd21ed4bf6294902ea5f7107c3304d219a424b524cdcbff13353eae7d592cea5f303340b752518e56494296ac7a10d8e4b5473b43f387e600ca36ec6ad0d4e1b749f152f3a44e0f8c95d42858a4215b41424f0b8aaa200a75cceb91e1505cea90817303361e6a978c0b902d54ba635486ab0c8e121a96fd64f0096136a96ad2d10f29159e01d85669e33347478c52bf890e579495f52cb8c6a4d625a5c4370d510fce4be83f2967f2cfc5a5526d8066121447646698f4256b4243926d019a19a294cc635259d19b631b866ca06b40d496752958b864a52247c7a10d8e1d2c4d4848e97c31e84363848f891e1e525ebc6b10edd0d6e1ad8bd717c12d2e64886b5169532b63b1876519592d063e08d1b168140de39596289fd740dc25a4e0d986e31f47068bee9ba337447b2cf6508aa3faa878c5d50d723ef285bc7211c75208e1a38c430735005e40c80170282208a621c34703320d325fccbf91885370621692990d4d20c641881411b8140d6016885699ab142487896710229328621692d5191f00c46474c9baa4a155449e4c4d9c2a4b7c8084c2b81da0342604c0cf206914d640a90b72596233429a467b8c8e19ec955435b985631341ad8c08991f191c9674c839ab6200262cc763291d2d063b1876519352cee5a086b10d662cea59bccd518b21ad459b43f3890a0fca640d64d04dd2ffe6418c8f19412d065a086b519012f7e2e18bd597fe2f7c1ae836117a9323e1fe8401191d320e1ff840119052a263598a888a4f1c849268526a5c318dc84d52df88a2404a84dc72b21354b562259285085a033c8d1507da0fa3852967d4fb0d4d078688d94fb03c14b1e01785c9090a215a961c6790d514afe36d879aa573129c3be52b18e961b6ca57494b8b86252a955c47f0d594aa626f86aaa547120c98f4c9d8bb23152644cc9d07fa322263fc3ff080231fa57acaf50bb22bca950c65f0d39424e0d0839ca0a702e41ce4a8188a2414a53fca7f150e17645404f9f8aa61c9a756cead28ed19ce3398a769ec719044924f0d92a251dc2288eb91e1924967cf892500653d76216928526dd3d6ea338f5d08a23d8a732c4cf098a39926f1c45508a6424a440d4631bc5206640c88811eb53c3678584511e19375e3208e868433375410c8dd6a53f00bc21448f5a93e23d291bc6c5210546b631f86609d5b3ab410d8dc49f6317149c24fabab52121a6fad5cb11125642541ca831c6525867d58fb112c237d2846ce2d0791399e2e68a0c9cc3587c90e80d51dcd2a16a9f95910d392a0e834845320d903d673080f51ccd29be0d786d094cf18c491b4a3f947e2a0c5428a6f14ce58345434e3984fa38e2845c4a32ab1411e8238453209541f694f9016a0ef11547734e418cbe356a71cc0db043a01ce15b91ad00e538de846908b08a23902717c0651c6d38b605d80cb03652be6a4b8af89c5738b4717844f1c5538de71b8e3897b71cb45ed4e379c6a113c71b406580ca1154229907680cb019483e524f9da211547654e45807200dc0004e439c86113c7224fb188aa11447d84d5b9ab64a849278e50a54351842278e4aa353033c8d4529f88aa404294ed511061d4a6e3968815119a1004328870b259545368a691c88b6f294c2db8a56a52b16e464d525d8b8a4972949c5b917754a462e185b9174d2f962e18bb08c874edc3218be4a51f3dbc60e528d8eae1efe47888f311921efa4a9c89d12a54a2e3b38e9ca50702ac94182758112021413a528381561d2c70c88b12afe438cb1880d0a4fb486474e4f69a2c23da49fe52678d2e296a6ddc4111b75495e54795bd0ded31ce15286e718e60e82908c1fd170547e610e9256a2f72aac0ef8b0aa28747e45e151238f424d3a302c6070c093e1618a91429d53171c90846838e361a0a4c7c71f22f5049e3aa812681830de4060492f931e24ba6fdc7ad1bf513ee06f84fa923f1ce448f44338dfa10ca340c2c30d0102de0cc80b69d0714248784ae186a62b8273ac0e91d0517e63d185f8943b01fc75447cb8e523e12292c5251ce9)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d7447888f3159e23e446088f710fe4ebc2b084f111be175446a8ac3158e355a567d3af173a3f748068b6d17662b2e2e48e62958f55446fa8ac307ea116c10d9062891f1d7447c88c10ac215ac007848f161a2c5460e8b0e891f554439886b516a6123c2a18e62891f1a345d0873116ce58342478ba48ac3003c2b5868d158e1582561d49f0f5e1cc431d95512b56305c2a186e50a2e24f450d9591017605ac016823e8ac32bac57394970ac22af45548a6f86f21b0251fca75155d20fe0d38a6e8e6b06bc21b46698f6218ecad58ea30d8e4c146fd8c17226e17bc9374417a4ba38c21f7d4971db20d6e3b38ad485cb3c4c718412b8e9617f497e93ff05b9042e0b0832e801f042c007812b0156554420b841b0e623adc1e2412b8eaa042c007831d025655440558df50c763d6420d83f51d461cc410b867d264e0e54113835b1ec60b2c3ae88f105ca214444e933106562b3a1adcdf50eaa0c74aa8841708361cc46078eb70eae1df42538a3f26dd04aeaa880ab082218ec7ac8ea30e6204ac3a582170cfa08c496a42e58c765544085821711de435c478889d001e106c1fa8bd50f2230145688b56842f0d4c11b867c8257120471d8105046a00cc4be932d26d6041c1724023ac8a0fba007c6692aa2042c55283950c761cc43aa883f001e14a40558023084a44a416e87270e6a1d3c6e08217063a1d5c75b903b11f21df44608a3f26de4e542cc82770b120a9409f94ff1ece2de41ad90652662392484f8edf214a04ac7cd435b900230741ad4a3f91de435c35c86e7289248d45654023821602ac00787550cd2554455283952c0215c418f875d1bea11840da86f128922b2c55f900e801f1d54085883f0cd25544552863b0e6202ac993802322520b743468c171d6e37043be85d3063a0e54a7f86270aee003c0048a3f213e428c2298e4880475544085863b01561cc47ab841300461b8c378936f04ee121c05e809c8cd355440858aa5107e19a2552d64f009e136a41fc46b2aa119a6334933f2aa218ec398842522520b7497e4669821655449798237107d05be363816f07c64dba171c12122ca3b620ecc19b01a105be363866926dd042e346863b1d461cc40b7810b1c76172c36386e30efa268c1ab410b8eaa042caa8816f03b2106c64b831d07ea533c47888ef11f6227486b884710ce2a945618ad71bea2bccaa8841b083e104431d8ea30e6251248c595270dce54b4304839b26622f545fc910b29fe40643c185d91f4e41c41718bfa95e743bc89d944895af14dc3c8870f176e2d5c8958b7c95872d0c3c88bba954b2bf45528ad715862bd470b4aa58f222aca0ecc63b0e62563c363936f094e07e41ab83350d81042e398816f08ca0d5c31d9551083e1044751910b03b24ccc3d6954b1bea1d5418e810b289244ec5528ae2821755441fa816f083642043aa8c0f0eae23c444e8afd11e61ca45798b41101a107c2088ea30e6211941ab863b2216076401993330f5a552c18e810b26de564437b84a9067a44ec57c4aa58aa63e82085d5512666106c31d8ea30e621ae413485d515c6069408b8c2d21ee1a8c0d28aa50a5a53fc08541a5834a06ac21b4af995e657c429e8ab095d30d1460647598c764b3c99486a31f5506fe36387a1191905be3aa955107ea05bc0df8c0f0eae23c447d889d10ce1d645748af9185245e468d9497168530a618e8731207630a41ab4af9a42a346c57c4ae98eaa554418e8697037e303c3ab88fb10ce23bc86b8df515d22b9ca2486f10de6321c67186b5162a4a3c5864ce396f2306c5a94c87aa0e2c72573cae7155d30a6398903b1bea51243738c2895d355440b78759037e303c3ab88f1101a15dc5744c29ab220cf4aa44ae98e6240ec1ab8755063a55240ae833d154b1db40bc817b0492249a3acc7552aa20c740b781bf181e1d5c478889d12be37d41fa8ae922f21d645529449168b1bc43738c8c95d355443aa831d02de06fc4af8df50f5a32343738ae9289248543ac4ae982de55443d68c8d0dce1d5418e81bf181e1d5c478889d1bea0fd4a248aa5954a2b9e35a8a9a954b2b9c3c88ae8837f1b1c3d0964b191905be3aa87311d465544209842102de15ac291895f063a06fc38f910b06ae58042a386e32b22579c06590ef184a30320dfcea30c7655442098421267e05bc2b585c9230606fc0ec80330aa643920dfd55112be37d43aa831d0c761cc41ab83952c0253fc2b886f1036a51240df416f8eaa4cfcaa884210826257c18e863b1d461cc42b58aa502de4fdc3acc759292e1d946718c87011e2d12552c7250e3e442c7d18487019e02f406695e7169505be99f856b2aa21084209863b02de07642b89551182e257c6fa8755063a06d455284871812549c36486f728921dd474f81be954b06d43b687692aa2257c6fa8755063a4dbc35c86e728922a944708fed202e401c75a901504fe37da0b7c76d0ed21d5499f856b2aa2104c4af8df5063a18ec3988357072a05bc2a385430efa1bc42b881b5289230a4552533faaa2104c36387a12b5e4dba99cc6fd267548e691c88d4893b171424e4c4b8baa16646254eb78dc61bc49b7939504ed312e13486b926dd311e9ca936e98532afc75b4acb91f6219c478885115962b548a08ada980b23ec43388f110a230146149141189507666fa81d883c310940f04b43988e) (q (ReplayFast.packedGroup 6 0x23c439486b10ac23d14201812700b2143c3488b5d1e8e2dc435c839683ef263457581f695fb0d545684aeb801e2bac57a8bbd0f6a2ed457cc5d91bf12bd63998e6695d7003c5cf8bab0b822adc8ed88f1101a36e40468ad7062a28a40bf4ad79b7239c416187af04063884a2480e113c6503c33a95aa958f1ae438594a0954304440bf41f7801e2e7c4c6800f156e2d6c797800f03ee0b0c19b8b6e931b003c5638aa1157a361c2198ba5163a2cfc39485c522024e8c4c692f517992a865638aa115d615ac56b4aa1961e1ac45504ad795ae2b1a579cba108062eb2563c00f1792003c58b87370ec62b1c9d58e3095d7476c4788763275e4e12573cbb1174a01a45e14adb8806196256bca892416525a568c7af0ef92b1e35a8b9e9543525c2e28b0e95131acc3588b0e86eb0d641bb837511c24604a374a4798fe32223edc7db15412916043808b0b55263e5238a8914892626a4b8bc892bf1ac435a8b168eb304dc9bf8577232119f633f898e801f1a340074669827228621c2c0d91ed90bae35c8988826b3a8caa8920f1249003e007863b026a3a8c175955083c318ec35691f32b2106fe39481bf11e21d5c37e9444837f227491c416f8ea6171c7588668826b0e140df80ab037e04d439887552aa218ec552869703c20fd475b86c3207616c460b867d2a96089c0b7875d11e2214444e853d16f62ec45d38b6902c24e1a29ec53d0f2209c21c2c00f2aa206fc31d8ea301561a5c75b951b040a3704a2085770ba626a42949193270217ec625965d21c61ab413b823121b2158c55e41bf8eaa0e140df81e18d2e16220dfc3852aa204d400781e10eb20e2472381be8eb31a5c0f083852aa20fd431d8135001e37041ac863b1d461cc43a981370eb21c94169937f2bba541486395908eb31d4c50787270a3245e4394875d11e223cc44e8b410a6e28ec61d41e183c2003c1f7c74d1ced0786aa8863b0d2e546c6e0820512be554431d86972252078400f84972a3626f400794ef0eb2464c0b581591d5a0fba4afc63b2a36081400782d328a10e1634b838492bb1c9c212ce110d4d0e1609a895d12be15dc0078385070e0e241ac9551084a18ec75181350eaa0c9410287ad158e56aca2480d11bf61ae44708a3b15b5257eaa8842512bd2b1e39886e7168a564419a903a92bb04d4007875512ba5544212863b064a0814682895e92bb5544212813512ba257e1ab863b0e62272c3d692cf207654724aec63b001e0b4caa88425040a514223ec72108f924962108413229922de18a895c8ff3152c31947bd924a00cc39284470ad1157e2af96208cd3171c810451f862a141209ac00f1d46554431d813505d7104c8e742e38e62283a09ac697001e0bac3469551092e0b8c28f84250c763a8c00787310eaa08143d786691cc6272c96795ab2a3a162409a851d1d62056a28ec7af236606a428e4669aaa21094171863b001e174c33486e713961a9c2cf91ea8cd31d54007863b2aa210946e0851f05c60f441b992cf2cba1674a75451f801e0c543aa82e30b11147621b86f685c75544171800f0c761084751841323910b8e00782e305d718ecaa887311b72367c0278e212986463c17682f724350b8eaa8863b001e1a34402951b040a0bac1718351139651241f742eb8d1a18eca8d8205001e1ec4aa882e30ef60d441dd82ea87df485457383ee85d75544a8d863b259e547434b868d266a1c7c178902085c71cc43d8863b17be0b8c4e5951d259d0b8e16981dd86e647ac7f49168838b0b34198403597522e745c783fd2a99003e171803516aa1a34171803517fa1d5c478888b2a36084c00795510c761a5c1fa8ac712be37045588bad24162e645c58b1103fa1ad4047849f1d9a114c6e140358d1a00d45ae873916a60b8c5f9951b001e554434b83f5158e2d4458386b50eae525c4788b61111619a424f84f116b100d6171800f0eaa1cec568875711e223dc47788f9113a234c4608ad7108e482c346951b0426554431d869707ea44a4563853d0a6e1e445738ad515d61c2c387851d0a3e07f4a5082eb0d721a9cac8911b044e00d40e2813f02820c8471941c5908e0b9cad887f9116e24145798b0f133e1ef40ee81c495e71ad446f8b1495af1cec568875711e22274171920b001e55441fa8ac70a7a044456b4aeb96321ad45d04ad795ae1ad42bb8a5295af15dc4934ad5a3c22e22568c2e324161cec3ab88f1113a55441fa8d1a959f525c5cb4ac78f5e0d541618aa51b7239c4118932b1c1e367c05c9305245924be2bb83208cd318ec3d786c7091e19a435382c32a560fc44978379257d2b0e1ac94c28ac33f745b442e38d2e158400782e30eaa39c416195cb248651222b0c56b05c6003c55a8aad155e13c43d782c30f6a2acc81f8acf1579123e363959085c72b0c2b5800f275e0b8c5868b15161e13c42478ad685c72b0c2b5800f0e522b443ae88f105c62d4c5a886b509e22b54b2442e38ad62b0c568875d11e24ebc007856105c62b1c2788ad79db22b5639895510de6150c1e18d928ac32b0c2b0800f0e621ad4346863b2aa237d46e08b8917421bcc0fe8a830a860f0a568d3af001e26d45ce86b5292e377c5e14acfaaa21b1c9b789a92a392b0e247856b05c615ac247800f0eba23c45618ac7a75e1ca47ee949716ce29bc5d24ac38e521cc4007856b091e) (ReplayFast.packedGroup 6 0x2a6cb068b089343173c7318bfb124e0c8408b8cf686eb192c1ba4735834e1cd24c6c2e91e8e080c71086c9035e009241fc2371a010dd64c689cf131a20fc9d78b530e7604340ed84330eae23c44289385161e0dd43d7953f2bee1b141618439044e43d47a38b670d220b348d98ac306550dd64c6883f275e04340ed843316a61cec3ab88f1270a2c3c1aa88c911de435c47b88d310a226845d086370caa0b0c1ba8ba5260a491474b827316ce089c11882cd06560d64869926e86eb2b9c1618ba113422d4c5578cd12c1a1ae45b3837518d52b9e16187af173a2e242008aeb17321ed45cd483f962e2dc44c6810d107e23c43488ae71712482c4ef8b98962f2dc458b483f8eaa476c5d2883f03d52dc64c68b530e7604340ed875515122dc45d0953f087220fc1138b67174a44f43ab4b71a2ba18dc5448af5173223c447b88c911a619542008b890a1e2abc7a386b919a12c5e08681db25ce370ca094ae795ea07aa4c6c5c50d6204340ed94128dfb22e4a538f12821b1bf4007810d173d26263d09414884b1c84212495f88de089c35646fd931a1bf44af810d001e4ef44c4498d8ad6003c08686fd234a257c4c4cae713122f4c1d1495f801e043437e8b1712be28ec3ae835911f61b044338bc9131a2cfea868b6e931b0b4c4c64b178dfa043400786b5162e2ef45ad875d203a23e447d8bc91182219c8024b17821a003c5ad8b170e7602ac3ab88f111f62144433914116de2bce19b8af3024a40ea579cb712c9e1c8c00f8b5c8dfb07dc007810d1701160e05583568563047c7bb410d8dfa0ac40868af30b064ebca4b856117492b9e394886110c64ce446a46fd95ce0ac45ea8a8885631bf40fb810d0b062de41588ba495e715ac573caf3167e04342c181f716f22b9c158c74d056239da579cb3f22f22bca59fd20b021a160c0078af3167e0b4c5b88bdd155d2dc626d964f26e64d0419b8c4b003606640b695ff1dfa17b42419198967f2cfc3948ba517be23c48ae94a717412cfe59f89a116e22e9259fd081167d2dc63a685f90f462dc2579c10d0b0607dca4b91db0d6623ec43386fd05a62de4587898da682455c19b46fd83ee04345bc811d92162d9a086c11d0b0604342b0c38907dd04362e2800f131a1ac4a4b86ff07ea0ffc6308ed90eca1bf45dd87570b92148c81c88f111f215fc086880d11823da45e1411d8b06003c6b08561023a482a2b0cd610d6207dc3aa86ff07ea100c1ff91770ac22ff476c86fd1ccd158637f87290ac223c48ae869115e535863588d611b0d04769d7925d0bf217bc2bf811c9ccf1d5c19688f111f217242919039101a23042bf810d1ed22db24c6c6b12416525c4c686fe9b0f3cbc5ba4d618b8a2ff63b38ed896e31b1c1c790010f29160e2c18b7097bb2c3c5448bfc96e307dc4e74b558cc61a722c1c5c50d62160c37f83ff0806504c0ef949703ee003c3aa831d18c22d5474e8bdd0ece1a440e98d6103fa2bcc5b88b1897bb1ac45ee8d8717aa2ec25aac00f2bde2d545ea8b4d0ece38c434888b89c8f089ca744583955e07dc00785c50d621bfc20183ff292e1d545538c6115623a742c1857f1c8d1e762ea83590f39391e0da831f1a65273e5bc8b531ebe0d641b086c117491bfe394928d0dfe1bf44e74b7197aa2dc25eec72916ea3c4c5ee87569c2f525c6c5941299db0dcc6764e118ece426a565c7330eca1d9c5dd8acb16e937de65a8a429b8717145d0479b8f621e6c1e486231235268e75189a29b7f1e8cab94a2b843a28aa6c9c7b11d512fb63d78bec9aaf191c9554c138ece304a68dc52522d934163628fe699c702d490f4c8d817248aa644c0b52289229e2dc88a6990f1dcc74644938b8e124a53cc63b14f131fe1618fb893e31d2c4f843ad93e60eb263bc33f18ed28ae2618a2a8677021c19d4c4b81c6454261dc1a90791047649e811d233530a649386b3145130163d292b097bf3f745b347db846e3a146df41f783ee1b1c0fb87db1b720ba47a380e5116520fe1748bdf0d9a20fc7108c0386422fee2c2869c97bf0ba41618f471bf6140c28791371e1d1f6e0fb88050fb525664d48ff28fb707dc0078bdf11624ebc4ac87db15524a2c553495997be07dc9d7895911622a245fd8bfd83be504a5fdcb070e762fea5eec5c517b92fee71894130ece077c5844bf9a82638c40ef8765162525660fb880517be07dc458800f277a2c5c5cf8b5b16de1ad494548b18eaa0de471283510f4a1d2c70c88b3116225648548bf3864206a41e74bdf83ee529c00787550ae61a724f3c22713cd2f5611b964f154a4b7c00d801f20722d74391930d26e52d760dc8efd090d2d167108203221e03844f14b43862a0dcc1014b41ab4a23824c6c403176107de0fb800f17922e9435887290b8a1d744788fdd131a2dd214fc767053d083e18a820e931b26341618336954302ec82983ce83ef263455081f695d74c8491f903e95af55a499083590d7231aa550caa115d64ebc3da90c3173a2be45cd4aa196822bac9d791db11e220348618aaf173236e40468ad7062a2a845294b4195d64ebc8ed88f110a20b0c7388337044e430c5a04aeb95ea36e404682c306aa2bac28f920b23b623c4406873721862e6452981110eb605f46018b9a95d7482c73882270586476c4788851001e0cdc5758b4196a657ec5b34aeba3b6))) (q (ReplayFast.packedGroup 6 0x66c28584b9012e451c21b89088a171ba448491c0865b0b941ba81490b9649a4055850085f702ac74442e586ea05241328573053d0a5614a8b8684cb14243d686c52a7e1bdc092825d08c9059611b8822829b280428487ad0b9e120428091310972013c04b826b04ca1bdc48888ed02ca10da0a4c375024e1d5432581490f420534744835720ea093e3d08a17109a31dc6eb414d8eba23ec433812706ea05244a286c7029a1a4412787a10a0e1bdc6398b0a849f22e4127414d85ca0dd40a489450c960dfc0a6875d11e2227458894a31625053664b86b305f60532172d0810291093e3598757252223c49c28bf90eca2aca0a6c6b30eae4a4447893850dfe1d942008ba682930dd4789824f02920b9458e85d10eae23c4464864b0d66142c19692690a4615b40a642e586ea05240938f13049e1d5c47d886711e20b943228b0685cb1d8c2e888c90d664e149f792690a460cb463395c1158610740b487c482933c4c1ba82e50a0e0524343913107ea2c743598bb10b861bfa0a4c2e5024e3c4c127875711f6219c47c88c106ea192c0a4852f0c9a19164bf8b0a8a5f141c2e584812bee12e408a80bb01c61d5418e81eb042a512454d42e59e26093c3ab88f105ca2c7439586b3176231d42e189de85cb049c789824f0eae23ec43388f9118223c444e81490c8a525c172864d0a5e25fc595452f961a14bc1b08b2c8a5f25ac59642e586ea192c2e5848105ca44c425c804f0852191c2978ac285cb049c17283748dfb17547de46458eda2682172c4810dde1b945738e3b0d560d5c390833d2b8105263b186b30291093e127857f05ca093a285c75711e24a4c32242e58c960dd409387ad1d120d5c3d68e890f6654fc19c8dd6849f0dd43aa864b049e0b942858687a52a1d5c4788b1d0c8b4e142fbc7651775142e8ed88f1024e1d8c325875506ea0b949489385292e0c740f5858508d6045c4938f4b0c9e3c72172c69116a5093e1ba85090f5a173c093824f053e1b14320953f0dee552c71d95cb22760b9431985d50aa2154c343424f86ea14243d681270c9604843ab88f111de23ec86b8867049e2f449c28b1f1672306c594424f890244c412786470a5e2b0c63042e5a52a1d5c4788b1d0d66277c5d84149a4320b92093c1270e6605241ba85d115f914062e58481078a1c5c38a85a7265a38ec0cd86cb086e4704910412782920d541ba81270f5e0ba416188c517ca3c4c5b08bb10eae23c444e850b16ea08dc4718e971aae4ed45dd809929461e4446d8b9707ea1b2423d85011fd5142e428872b1fba0b344a98bbb078a1c5c38a95c1020a0574113833088f3231417483550b9e14243618f470e321c5439a86cb0d16530c8498ae2875b4fbc570432d8ba2148c24088dd10ae0fd401692990ca10a7e3aa864b0d3905261ba829f02920cb43a583ac865b049c5e18f13163a2b2c2df8cf482930dd49f38149024e1bf42858b1d0d662b2c9f38e31252611e446e86c507ea4fe45e6429f824e0a7c196921914de1d744788e17163a1da49c2432d853e0dd450081270dfa142c58e86b3065a2eec5d88be50eae23c444e89df0ff62e5c2c2893a865b0d442328717140214243d784791b2619145f4873523890a7e093832d02920dd490c829f0e7617dc590c6c717da22ca2fbcb75235e2c7214fcb07169a2d64359829e865b15dc1ba93770659142e28485f7260a069c1da850a865b4a4437e832d1c621acc5218b110eb62c4a2fbcae30a12173c36393051b7e17dc5f682bf01a12b86395832d11a9273e8e08b409343476c47887630e56486446a44798a12364c50085cf17da246c08a84792151163e99082eb0b1d238e24081b915c21c845f4468b846e4d0477e93b51f5d193659193911641049e3d789a106ea193432086c52a7e57dc5f686911c76572c4718355058610e47a38e8909d6422c95987130d1610bc325812723b623bc86b88f710fe2dc44e7845708022da2471c64d0c820dd43628e3b0d2226848ed88f1113a1d8c9f79385161a2c1c58994a3139e2c449f38b088c9b1ebc4d0837523b623c43b1872b11c60d547448ae70c9a325c46a464d91c626841ba87af06aa2b9c74482c323b623bc86b88f711a62dc45ea8aeb1752476c478889d29460b0c3d788ef21ae23dc4698aeb0f222e3c5df8ab50c9a141cad294a097ab192c5db8ab30c6e5834a508b6b0d7208dc5e9cef31df52dc65ac8aeb16ad2b9e1e287170e2a2b0a471c9a123b623c43b183750e56238c46a91db11e223249f792190a462b0c9f392cb11b9238e35987af1342476c47c88c111ee234c1ba8b07162a2c6454d863729421ae447193911625238e85b85cb23b623c442895c11586057438a88e314362c224d0c37513422b9c28486c51e8d2b9e1ba89a10c961d542848c03131926861ba87b10b9e476c47887630e56192c4d088d50a122dc434886410d8a54fcafb8ae72a962fb430e8e3b123611ec11f9105003a00b40d3809b02e212f466a8a6d0e660f0c6064b7186ea1d8c8ed88f10e56268446a88c90eaa192c2dc844316a71424898846b0d392c5e2918ac295cf1ec42e78351100e3a2438b9291158738ec9b586b91955273e8ed88f110a20e5cafd86b920f126861ba8a010a12268436295f7123611ec85481a70bea2b8a4d0c3750c961acc3aa8b07139e4f9c4d049cf9632) (q (ReplayFast.packedGroup 6 0xa9448d90f50f5a3b8a4a8c95115ba2f9c62d8f4318bd254635a8ace90db192c190831d027e246ca018f0d1d7237145fe895128ee03741eb8eed10da199c76048018d2a200418e8c79160520061208a410cbe1b0434b868d085a080c63e91631d6e3ab46688801157e356c49a8e37043a13545388e149d5b1b9c12d959098fb080c1208a410cbe1b0400586970d1a10b41628c7d19a202ec05c80bd090e00bc6418de186a608dc8594c7d8e621b94922851501d2564413092b30ba615146064ae59482197c360868d0d2e10b434a8ae5017a121c1f88241058a31e41018c7d0dca31ac6088cd1a13a419484f8e49211200f413e8451043a515a63ec6950d2e30da63cc321063a06a4a614ae59482197432f800b0d2a1a5c346842d0116458c57291670fea121c06780cd09c22d2c9008051186e0c7448d940319a22e5261bcd5b17292b9652086970cbe1b04346842d0d2a2c0c18e8de11ab62fbc63e8ae5186e3f8c63c4de18d2e1b0434a91630de61b9426a85171d2e56444ea91251822406c8074b038d2e1ebc63f82c306aa530c35190f51236406c8d94a418d821a5434b868d085a003caa890b121d602f4270932b14822a946dc831d18222c0c8539065213e392476f933101b2114c6f04a41aaa21a5434b90b1017a4cac0f080cf21d6003c005868d085a1cc45208bd1003a00b4a8d85710642044c55185431d592a8e1908ae5154632aa756d44905920f1c7564a41aaa21a5434b90b1017a4cac27080cd21d60f8caf2800b0d1a10b4520801b00a610846d183490e4a1c7c7d48eb121ea246c3d6831d1dc746dc6064eb18de251042bb85d29b4702f4067877506a2465a520c0bd019e441c6d1930280171a5434b87311fd23afc007863b2aa242c41f181e1019e03347589009001605b419e912908c215c42a1910f06421df4a2786f12892290275fc65d1d523ac4017816d02e202e48b18eb786a6307c11b86e704e53ac62438b5d25f13aa68b3932f2736121a74fd55b16ed3a760f381e5006533e63b1893b19f13a3672280749d0b446409e4e6ba2160d3a343c5c70b461a1c7be4e678e4e43fc0839152960b2b64569835d16092c0e8258e5120da42d485f821b1605391ea61835517f1389e34686970859385e0308083099246e26ead17b170132463a1879f0aaa324479e4c998dc61df2321ce270c852cb65968aac810b021404584b897a32f449944a9399321dac5494dc38aba4372532d3730e4606e248ec70d1c8e24720b2c3530e62238c31d8c1f046e3d646ab913922160a849b98a6502ca43549644dbf817602e41c94c91833a3c2a61ec8f111de22a486b858e81af035c628492d889e24b25facc9117ea0d8461e4daf89461df2560c193032a3cf255fcabf1581364e155930e9b0f006c94f4d619f96121a68ec0bb25ad33d669e95bd1bd933567888e1f02823e0a668d47717fa114c4a84cab9dc637242298ee69947016c0308e4c98ef447c63ac773282d31ce83484cf20dd312e9af91f504e5306e1ac8202981314aca6d856909be1822601ceb912a2113c5fecebf1f892d06a0782112b8a02ec9144347a81e54441a340f581ea39aa1e6cb4107992fee1aa83b517f119a63a991170cd200ca07ac0f508a61154860463f8c7e07943304bf9a49648a25f4c5cb1ee92f969c8914b0ff52b9e3a98ae697bf076caa84bdda65e47925eac5cb0902215a5e9d3e316952f4635086a329cd2dc631d8a0e96d318ec71d4205838e08125a9c6411bd64b0a5a6c411083e445a396c72d1755271e39589c6968349041e54b2d83be2c32595c6d521052c8e55981df16250d6e3b1835a8a6b1cac2008534963f000468e824b1e712c1e1be813b06112bf6a528a4294573c6c6ea8f231e4a28ac78b4ae785ae5582440cf5b110107ce169837306a207ca570c2a30a4928de2008b988e0f1cac2e08ffa8a1702ac28585008ca30b4c9a045bb8b76194232bc04d234114d629a87050e0e28dc32b45bb8e0e16ec4674ad7992a100c6514acba09e41442298e2a940347040688f790229277e1698389268126c65a5843704764c6435349a18b8629524bfc0eb21b525d623d91a28c870b4c321495392ea1aa2484c6f50971236eb1780628b77228c2dd48c587224702411ca3912ad1f6e21b92fe88ff587435686d72a2900ae00c802b08525592207c5d11aae103c23f826309751bfe3d086c7282a39dc3ca81a123811a1e0738f4c8c9b25d40014647890226c2322c47f006510fe23f840d0c8e10fa297ce190181136e0188f7e86eb07ac0fb434b8d664c0219dc1611b5d0cde3d783550a010cb647090f1121d0b960b08e5a851311ec355414986a608dc19b84db1aae021404c910b22723024625412786ea1d543258149051227cc3d0812706a608dc3ed843925ba0e341c5847b2639049e1ba81270512052484782958f421b1c05586c124aa07e415e83928513052409383750c960b941968f130eae23bc47d90d710ce0a241a982371326355c14a8bc3170e34041d4910b054a026474b4295846e355c1a98867052a14bc4b58d0106b20ea41a582a5067514be5be8ad7169d0a562978b7e85133c4c3ab88fb10ce23c442882950c8a2eec5ba828916c11916a86955512d514be5ac900329921ae41528bd2865b0b941ba8149065a142e24085cb24d214a4781927126d6) (ReplayFast.packedGroup 6 0x38cc073905d060e277c83684c512a2034c00984f5112646ec47282451481004e073905d1c6601f403089df20da13144a880d3017a02e405a8d5f09121254351869f20ce416c1f190b104f6004c41991b1106a470c8ff8fd51ce6159c0c38f91027e01547e981011d09004e122827b00c208ac9d981bd002640cc8a980c901ae061c0c58fd302023e42183d071060e2f9a475c58b21610c1e03e806113be41b4262895101a602f405c8d5f054a0a0427d8895112622448e191bb118601ac7488567031641947e98e3306863e4401b8e7320d604044ff813f0912125409e9067060e582487f91528acf38cca2485672065220e8378abf110641ac5f3828104f62904838488393be41b42628b031126220c5f389df20da09fc140827b20ca41c482d8acf11d6162c2c680b71fa52c0e4a889df20da034c27a848d1d92038c747905c957f2d044ef906d20de13144a880d300fa15647c8805d03162afa567c0b120cd0d0e719803700b6417403e89df20da13144a880d3017612341c284f51e0a090412288912892416c748806b27c63f4c1a19064957f230c05988910b1613d4244848d21da41aa4a8cabf13be02f4567867712a12b3e55f80bd159e2c0c83392ef0cc615647c88b1f17cf41740738ffc963f2c7c5a0cec9164703847fe4b1f93be41b4838828120de131c069807d1a1a3f52581c9df20da2b9622a8e32959f154455fc9df15052a4e058906894831a8c82d4a338dca41c24ffc091048a4fcc82d49df81d23ff24d8c5551f212546719906d150611549779066922b1e7c3a190c925a21e5a482cdbf21cd22d61c780d090db00bcae69039090d21767cb8b8a90b711ec935936e90630574a0f47598e461b0419f958e8e5b470470d86bf845e09ca352c16924d91a0631d85cb090214a44d1903485d717647d282eb18b1166e34a837e8a7f197c21144a39f662e5a1b9c5a32b590d1e395872c85c714fc214423b90622c7c78c420f81024b620f9c1a91e9907768f5815d146608ec11e82d31f6e58d41b98351073e1ebc40281bb03d6077423786a305c6128c1b782c721523d340b3820f03e607dc7448ae3192e0d1cb1c878923b623c4479880d26da2c8c5494347822e07ac7fb83471e3e24ec614949683e71ebc1718a33047647ac1a8837303ba1a8c1b782c71e9a083c169880509461a94b1a81bb03d608f40f9839f2c76166c1a38a11022e1a4c794459ba08a0f047f7436f8f5e246c89683ce868f0c9c16f836f068d128e7db83512a761994854932286df0a342698ff90f0654621a3c28d064e0b7c6ac877d0b3e3fa47c7818906de216c42e834709a2131c82a9057094643b21a3c28d05a61afc331834722d10b8e0ee91eb019a137426f848310d907761a88a33047a0b4cafb83472c6a06ec0f587af23d60dcc0f9832705be077438a871b0d4201bc3be8313062a3fa42c59601078a166c08b81f72c761a4c78f8f291e4e3fe445a890483bb0d4451982d32c6a06ec0f587af04763edc8f5837303e61a9c36481dd02ce580485480d1079e1d6407490d9022e3bdc0fb963b0d2633cc50741dd86a228cc11e82d32bee0d1c0ee41bb8f5e0b4c8f5837306a21cc431d81bb0d4e1b9c1e7818f05c632bc0b641bb94661a8cb1a83f10f5e0d44a2091eb0b3e1a0411e82d31f6e0dcc48a819b03751a0605e8bed090d06ee3d78351288247ac2cf963507e228cc351823d05a63edc1b98915019a121c34b84a709461a34aa88f5d0dee47ac2cf8fe906e61a040dd94e4922b18ec16990d5136247ec1a3823e8f13362c5e447598352083a27ecef709fa464210bc63b046e554410b810515491a2e39f82e7122a1e22310cc79040517761b38d0682cb277c0b2451d86b219420e6c351046e0b0c7388e971df628e426d804d039a0b6489388ed1dfa1a2ca1842a38d2a1a5c151800f17290a8e36086950d2e1a34045865f05462e545cb87370a3a079c0f2835316824d048858485006914765c485c502422b54718430983461472151c6c10d2a1a5c3988b95172e2e242e2949715aa3ab415187af06aa530c5688a4121ea18a2151c6970d822e5c34a8b9516ca242c5bb4035897e08fc36086950d2e3afca0f81e70cbe1a34216808b0e62445c4a880350dca4914ac88261256618a4a61862b0c521c9428b8309054617746318b9686131c945ca82a39e1a1d64151419f8c42554a01ac23f12a23ab404584bf03ce445c16b86c10d2a1a5c75f865f0d1a10b43988a4113fe175455f959113aa1bdc90187730f5a4644304822d033e0c249069541006a300c5ca40358eba23c447c889d1182458401a4abf8d4602ac9148c990c2e4642520ce470d463d1a4ffd41f0e4a09042169381064a356c6688e9f172d17765c68b9716ee17745b24951811612fc11f81e7222e1a5434b8ebf0d1a10b405e84df160602f48b1872527020a8c19290ad1819200638f87251ab60bc42b4423f897e022c1f884870c76033c05e80cd169608fc754880127c508fe25f83f12b5a121c06686970d1a10b411f880110db3fa486a937e847f0fc424380bd097e18ec04580cd1696033c11f82d51422546a400cda313fd12fe36086950d2e1a34216808b001629040ed865f0cba2b944009167247a1fd424380cf017a033425f84e116964804028886d12a2356c586495189c210b46ad917512a2)))) (q (q (ReplayFast.packedGroup 6 0x4fc006862d036649e40c0819320ca0104226846308d241a4639906707ae10d48da91b9051a09fc83886ed20b901067198ffd001a04fc01b906d0c5a06cc0c88f9102823cb40c981b51c5a014c7648d5f293e12241018155078e398c82e806d11ca0104122903327c6416a036cffd001a04fc01b906d0c5a06cc0c990651abe06d471981911f2205047968155078e417413f927920de06040298ec901aa016c03e87d91186134c5194053806e41b47fe813f001a1ee4719805b006e41b470790671ffa04fc0c0818f032a064c0c88fd320de41947c8807f02823cb493f871120ba122425280db04fe41ac1ec84cb0fca1faa01bce33006e3ff409f800d00a6189c0d94053806e014c7fe813f032606440368f91036a05041e893091e5900de09f800d1ffa03e40368037036101b67fe81911f2204fc7198141126e3cb201bc0f90c16035c83484c300a613ac7fe8e331506037403688091fa2122402784f520ce00dc44a406d9abe003409f8ffd01f2069c03640f99ffa003409f81b303223e440c981b500a638cc0a08f2d0406473206bc05309d63ff409f8d5f1c66035c07c8f2d0096119c07d842d0e9e1904a7140fb80961c4493a84b481f303e471940d781ae3cb407cc141019315647c8405380a63e4406490671c66050479680d78a8e04ba029cec91ffa064409f805325123cb4a92801280a73b240298f2d15ce3ff40c8813f001a06c4a2693130025014e064906700a644747fe40c995ca3b2424a83f509d63ff409f80d7019202fc05280f9260d03267fe80c9092a036407d82412cf64c4207dc13f1ffa029483280c91c66016c24a80d9259a13dc448889901f6069c1df80c901b201f46af90a9020e41c414688c300d606240c2906f1f223f4c2f68fe8820f189c37540fb9ffa04fc96683bf1abe02948328e3300b601f4920961b03023f4c3f68175051a3cb483881550dd503e683280870112022c7128fd320b612dc19489ea81af38cc82e8ec901ae12543ee8885112a2394740824520e2416c35195b720d5035e82e8e33092a01f409f91b5238639bca2480d71e5a01440898f2d00b600bc07c80fb1f223f4c0c18a2520e233fc73c906881af05047c88e790ab241a2064c4c7098a41c4890906e806f46d4962400d9ffa02f405c80bb21b2039c764905d01ae3cb400681bd002705d47e9400d801a1f7405c80bb017a43647648e33006e041c4ef906d01a64c447c3809120ce41ac24490b0801b035c79680b9017602f486c8ec91c6600348378951236a470c73981411f22156483480132b2e032206bc0b9017602f486c8ec91c6600dc083800d20de035c38f872512a2277c83680b51abe03f43a38fd3030e046c10481cb076e0f540f781e90c96197c1209067092a4c443f08408841302e405d80bd21b23b2403e8e33006e039c82e89df20da003483784c512a251248198e6f1cc2092c3e7828104f646ec838905b1f0e1a8c835411b81ce417405c80bb017a43647648e3312a2277c836805100a6512481990671cde092c8fb9310820f003406b872513be41b40838fd30b521dec2e58b231d9205d47fe8f2d01ce417408d805100a65124819827720ce092c24a8a9e8237035c0838fd316463b240ba8f2d01fa003449e811a820f2d045f380d7020e02e40b5834520b602041a0906504120034837818d054a091471989df20da003483784c501ae1c8c38f872512a2034c6af805b006e587c07f881d289241ac24a8e6720cd0326064906a837b035c391871f0e4a02ec6af8241048a06f2006c00d20ce277c836855120d202f405c80bb1ffa43647648495068500364ef906d001a131c2618a9320e106f67d6905a801b035c4ef906d001a15442aa90691f220a9c7198eef221206f2153c13f01ae38cc0a08f2d01fa45aa0ded28706823f4a006d065016a02f405d8ffd21f2417413f8b231d9238cc01b805b00fa035c4a880d30aa215548348f91031200343f6921d028221f4a248f2d2b2e072c07e915320d5035e5918ec913be41b40de906901ae254405e80b9017602d46af8ffd0c3e43e415383070686419c23582e30cbe41ac1bf86090b1631121a1c9df20da034c4968895236a39e2183d05d2066159c8fb804085c70f8c235861f00aa197c98b8a6d06fe0b8c21386650aaa540c68d42a7816a02f406b80bb037a41a45918ffd21f23b244ef906d0912123424a906b20ce0f8c15391c31dea159a153c48901ae2c8c76489df20da1234835849520ce0f8c1b98fd30b4202d405e80bb037a41a47fe90f920ba130c0308d5f0aa615543938f910d3e060c75e90708457197ca2441bd8aa2035e05e8d5f01ae004c834810188ce155c2a6860c802702e405d80bd13be41b48378ffd21b23b24719803701ce41744a8810120d606f424484950026419c83883e3050208aca2b8ef5289108ae836849520ce4174120824b048a40cc82d8055127d06f6080906b017202ec05e89df20da3ff486c8ec900fa38cc02d80e720ba13144a881bd048a416c35190710502289448685df254e225a0dec0b9017602f44ef906d1ffa43647648e33098a2544069967b11c904064ef906d1ffa02e405d80bd21b23b2426283db13be41b4246895101a60ef206bc9df20da41bc2628951110641a45918ec91ffa039c719905d006e0324835848d06860e141538f048193) (q (ReplayFast.packedGroup 6 0x8f418f8032845f172c1a9822f2882264c471422f8b960d4c24092530ee21e843d6926905c602641198169045e3c0c871826f060e3a749598dba860f172c1a987ad0f4208bc3b8848124d20b8c92983071e06438c13780992a0607ba18fccdd0d390c1618283de845f12042e587a10f5a49a43b882e306a6494c04b822f263e0342119c353265a1c94119897c860f172c52288e285c7172c1a992531dee242435f91c0854f190483c425f9522003a122c731141908ae31d81b903ca079c16d84850065083e28d8c3c841328ec3ae8359125223e20e5c04b204d063e2df8a590ad6268203ac931031e01d43a6838f0dfd06f61c78f89238106c61c787a10dee231482c4075831e06c452f812714b61a3403a8a5d149628f419081fd0022085469e95bd0176032c1e4879b036501d60d88a5f024e296c3468a5d14960c7c34b86c70c3a3d746fa8a3d03fa01d20d8ca4b12621a3c52e818f147a33d40fe801106361b1c48d8ded17da13fc89b418f8dce063c52581b10d1e37b452e8a3d19ea07f400883b1063506c60c78a4b14be049c52d868d147a2a3c1908a5d032f07f4008418f8dce0a943d0818f1972416452f8a4f06b20e9a0c7c18f14b20a9449886e70d2a32e46f685bf14b6293c1ac8389072229341d0876710c24e1452181919c32438a0c7c38f0e9a24c42e785090bf255c406880e72af1061e2b78a54830b1784962412f86b20d841ae8a4b0ca2293208dccb51479035e34a8a5a8193173c3d440afab123952053c35d11c102962e7810c808317bc23b82a112d100de6fe8fc9043a3f32009cf1d1e82087c6ed4011801a11347198075002241ac01b846308be41b483380dd2c4e1f5c44c8206801b38cc03a801120d6020c0208f2d006e0034833801320de132c052845520da15647c880f1031602bc379918701b64172052c01320de003483380411e5a38cc03a803701ae44243e99627159a41b406d86f320b9004e2a88074801b01047968e3300b601d47fe801120d6020c01b800d016241c4266801320da03742a8855920de3e4406b80f103161fc43f993cb2446083c8dd82790502419482d905d076a0b24120825f1f0e3b22009c0750192003403a962b1d92135c008906b016241c42668e331ffa004c8378623025d004e71980d500823cb40c3801280eb41a4008906b00823cb401b80a520da38cc541803901ba01d2052cffd0c5a3ff40528191001a053c0d940a59f2241a4008906b00823cb401b8e33007202940539596814b046c0208f2d1c6602947c880f1002241ac83483db09923ff401b844d150618b4097906f128224e43f8412f80823cb40788ffd002241ac0418037001a357c0ba84af095a02bc76480d5230e24ac0c48fd320ca0ee4799411b80823cb47198f91002241ac83484c9006e046c83340a580823cb47c8801120d641a42648037014a419c719811b926a011c96280a790f221f488487d7014e2592052cf91023641b42449069014a3b240978e3282eb188ca7c412f81aa010479680f1002241ac2648ffd010600dc00684690c5a53e4837818b015e461a052c0a502371224008906b1ffa12342458ec91b3e419a083d4b308e102be37986e5020d0296707906c80233ff40528ec900221354252846d14e10046836801120ce00dc05787cd2c4e38ca057c01120ce21cc3f78e79023641a2052c08d00fa01047968037001a38cc06a81751fa6029426e83e90aa215647a6906f1f2209e4078818b230e134c67f9070814b38cc008906700823cb401b9069126a3a343e688730fde4b140578c7312ca26c2008c0a500223b2203ad22500e9046e2a8906f01af010479680370ab204ba052c00d2c79004623580411e5a00dc00880d70aa215648378f910316259488487d31ce638ca008c01120da13542508a711ff9004671980411e5a3ff400983e320d2046c06c803700823cb401f80750fae226426187cd10e610d400881851f22065c2aa906f0a9e018403e808b001a053ca9280a509c20344012827900d64192052d069098600dc0208f2d007e036403a87cd00c201f483880a520ca0a3403540a5806e0104796803f01b201d43eb88992386357c05292bd20ba196c27d8ebd06fe177c5434185806e3bbc88484c3250e25047e9906f24620dca08dc4eb1505035e2a8906f030a113426e842d001a046c876858b01ae41b428b868d0ad6108a06bc0411e5a00dc00684c50ab23e444ad84f3030e035a08dc4dd094212a48368ec901b213140c3811b1f21061e03e80411e5a00dc00680f10316461c13c8f4d1ff906162a8844d00823cb47e98185095205d47644185885a43b449e868d084504beacd8f90808301042bb8936823715645414107a0e20a0482e406d89ce0342020c06d0af6010408b406d80da01047f0406d808201b207dc127172903e634e86f30455035e9958ec880db43cc7fe40639cf2010c24a88da808315b4020906d0ae2151c83380371c6611545284041806e0034020854700c615b495a851729f241bc71e89350ae2386453f40638082003426a856d0a2d014e1258022808312242998037001a357c2a38e3320ce00f42b88ffd008241a449a806310e21f5c73980751d92036c93f905c8083150423184d7036638b40da819327ce080c570910d25ee579ca9f403780a63b2471980d500b601f401b906d1ffa) (ReplayFast.packedGroup 6 0x294c2db85c114aa2b7c0fb422d93422c5c11641ab873e297c8ed88fb10ce293c0d5950d149906ae8ed88f10ec6290c9c281ab14a60224116c5b914ad06ae7d88a42834b077409341698d1e2972091c56b14b1030606092e481c705646ad4013a5ee11741f6866080171eb4005850902461bdc2e781690e621df407181ab185a12e435184810cbe18ec34b868d1b82104420f841b1d461cd40d286952a9656aca0a822d01a6160c8858325022e53fc009869310ba24ec4938cab047609244a5949680273cec0098f41237e3c72116cea3004a3d3473585828357038c398800b0b9e1eb43be863b0cc2499474141698f5a002c39885cf2121048e0d580e30016173c39883c70c761eb4284954b2275038e091863b0f5a002c39885cf0efa05a4135918501c6198420f809a82d3002c57185090f5a18ecaa585cf1d46216c0b485f501a106ae398800b0b9e1eb43be863b04ba0fe20b4c00b02d23a0a0b7c4d10cce25520b4c123058e0b140058411083e18ec39885cf0f5a1df42848ea3045e442c1ab412380162b8c28487ad0c76552c75195ab024617d4615412380161cc42e787ad0efa18ec09193790d2e29e4284866109522b8caa586ad0f5a08bc3fc85530672579a091c00b0f5a2b8c39885cf0efa197c741826d009a597a080c5c50d6a1f02005c1232a5218ec091952d02023a8c00585c72a92059c951897f0d0d002e0918169020218ec3d6816f0a063bf43469257137a08fca93856b00160ed41d881e11e6a30320b7c63b090e42c41f88ead0cc1048e080863b0f5a56ac091816f0356121c00f83f1013a3ada0d5c63b1d461cc481d954902ce0cf45a5416f82de1eb434681230c7656ac0b486952102145492b81ab097e121ca6883f1125e26320d5c5c70bd618ca0b7c7ad0d1a1a5c091842d0c7656acb04816902021a54840816f0a2a06bc07081ab24ae534418e8e9706823904151416f8f5a1a3434b842d0c7656ac751816f0c5a1bda0b7c6cb0d4600947a6822d24be521c1a74123a6de1b949b78ea302de10dc2fa87ad0ad6040431d81b9137a1a340b486ad219e56ac34b8695210215dc1908117068a3df41228c75219e2ba40914345864226f431d86ad219e069c1a0865f22ce3b942258c371ab6303c5bb8b3115ba0d0e1558f6682df1cc4080863b037226f43d6868d02d21ab4867936f262a56ac34b869521023a8c28a816f0ef60d4419c831d045e06941a0865f22ce15ac772844b1ab630dc6298a7d18aa303c3ad4341937a18ec122c00f0cc23704a248aa2845f1eb47be87f91f3d078600d802f265e463a0b7c7310c76040428a86c30c4e06e44de80ec82d31cc408086950c763a8c3d681dd05a61d4c3939495141e2d7434689bd02a65824356936f281e1b943739535066a45fc361862701d9054ea9395aa820318ec39887ad0d1a1a5c0a98661040a04043a9816f02d256449b793e5085a56ac6fd96091b6e1c9c873803482d31a5c34a868d020205bc907817102a615ac31d8f350cc23a8c39886e50dce05a47ae8ca121da525405586ad0d86480c0f095470c4e30320f0c7ad0e6a0f3c176898c82d318ec0a986e70d961b2434b90810f5a1a34080816f241e1d4c33082051d461cc40b496090d46121c6db872707e2034401a80ab2a0a2fec17683d282d318ec3308ea32a16536c74e41018c76054c330868d040a420434a86970e6205a42c1831d072a40ec25f86ad26de542c9f286e504820784364868d0e623d74b2c810083c30e546418cd082d318ec0a986610d1a081439881690dca56449b781e1097e289c31541e18e62171c81d9549048a44949978f3e82d318ec0a986610f5a05a42e38493048a4cba0b4c63b0f5a552c0a986610d2a05a406681a70aee0c84710950b22ce121a0b4c63b02a619843d6868d040a4204751839d097e4dbca8586c919c610da0a9c56b0cbe05a40f087312a362f4405586c30c2e05a40f0865f2a362f44055863b0d2e420434a84970d1a305c0078dc1045e1b9c0a982c326de42c40668c4b054615dc3498325291908be398816903c2197ca8d8bd101561b0c31d869721021a5424b87ad182e552c007868d1b8209dc784804f231e15dc1f28693045e52549bf82f1291a2e52117c0b9073a18841908c111e9105a632f86950d2e1a34398816f0ad640ecaa4951b2252160c055931302d6272c2bb81991e55048e32f86970e621eb4312857702021bdc8f186a31ab600347728c70822b106c20a869c812b1d4ca9a4089812a02243d685cb0f4249a42948c66812b02243d386e3012a107c20c86110d39025604a80890dde08bc3d685cb0f4249a43ba848124a6045405e927302d20d040918032868302243d087ad0b961dd411787710902494c3778115017a49cc0b4852901761b8c3d380311b760f8420683e70d3a3dc4321935a812b172c04487ad0f4249a43ba8481012a3ef4929823d0dd2322421b43298e6241fa044c089063f25144d1408981120252183d5ef154d0b8e57e8a5a812b172c24094231222179c31786ad0d561a940b387210d9610dc8e085a7012a13f2119c7790e320d32044c4810b9602243be833d24e102262e5871723be169c04482331ded022638b85cb0b4e477c04482338a0e13fc2868e59002a1c54397869d0aa23fd2044c717265a05a411785cb0e5e022408a80952bee))) (q (ReplayFast.packedGroup 6 0x1a545de8249177e2c5455a8cb511a220f435981eb2c722dfc1558253044e0a8c35541ab80b22f0434a8bbd04922efc58a8ab5196a234441681eb2c721a6c5c7842d05a22dfc16781ab05561a7c5ac8221044a3f1c038831914b10b46124805917821a6c34a8ab5171e2ef45df8b15067a0b44414433d863e0a94124805917821a540f58ab5177e0c5e0fa81fd16b20c5ca24431f80b22f0434a8bbd04922efc58a8ab5196a234441696390d362e3c11282d180e21a62167c05917821a545de8249177e2c5455a8cb511a220f435981eb2c722dfc1558253044e1aa4151c6e71f2909ae3468bbc84930164122c68f178106ae58a8ab50556192c58a8ab52c722a6465a4059835609145de81270e9a2c543598249177e1ce44da87a10d8e15841c794ad23461e545b6839109be1d9c718805901a24ebc9f783f5034d09160d589b5048a123c5378b21193e003a122c1ab04921d541228bbf091e1584867825d96b22ad418e8196848b06ac1248bbf0e722c545b683570ece073c5ce93af0d6a38c20e7c7310f421b1c247927b26de36bc253898927ca55420d5cbc30ec609245df8739162a06ac5de86b300b238c41fa9219275e4fbc04488dc8357092458a81ab16fe2efc39c8343156906ae0e7873117861d8c1248bbf0e721ca458a89b50c76554455a932f22ce09145b6950b2c1a11bc5ac875711e223cc45481ab02021db45ce80ad176605842ca93370a322ea43a983b7128d09160e7863b0d2e0924aa891671eba081455a8b8f03b61ebc3988bc3177e1ce458a83510376398c5ac82450b6207f418f8e890eae525c4158bb3175223c447b824d0a3622748ee8537044601942288e3e84931a345de81270d1a2ef458a8ab52c7209243599611109a2dfc1ac889b1b2509263469639156a2c545de86b30eaa2f0c8ed88f1107254fc0d7822729562dfa0e7c3f5162a2f0c3b187290c76073c5ce800f03b607020e7c3f517861cdc20d868126ca55320e0c1c112be073a122cb9d162a2f0c39b87630e524cec080423b8daa18720d5c7291e5e3f0c7ee8b9d17662c5c90c4185900a1d545df81ab0c6e072c5b687670e721ca44da89af13662f0c80588f111ee2274469823b0d662c543d78355066e3a245d98ba90a36528c1fd840511d22e3c16782d10a0e1edc7a388750d7209a40c2866a84771d540d583f503962db43948fc31fba2ecc46e921883972e743588bc1100a3cbc5e141af978258445e191db11e22ef40d281af2bee072c0f581f709020eb20e5cbc1034a2db44da81cb17660cdc3da8b9d19a62ea20e5c7291f8506be4da86b30d622c545ce87af100a1a441aa833717862e3c7448bb323b62ea43e394a283572f044da873903561acc3588757162a2e7447887af06aa0cdc44e8e892a9906ae02c8bc0834f44c407289d6818f031c5b640bd8c76542c1f88487019e02f40668bd2831f18ec00f84211eae489caa893e30dba033c24341878e961ccc60c8169acb23bc2097c22b042d0306192929c808f00fc0238dca808331a44f2812f008206bc65240418bde1e8c50b85c7080e0104ab5851118d901060978041018104be06685ef080e171c6328a02808317bc20387a30b8e04bc0b485a70906171c2f787a3080e04bc0b485a713ca0d543be87130f32010423b8601226a1a8c16092472ad505a638e85311bce1e62097c7a30b8e56fc38b911082474de4007407581ae01d408dca530246296c06b811b14be1a3c34d8a5d04762942091ca530016296434a8a5f0d2e4a3c52840d794c2048c52a812f02d2296c0058a59048a294406b8a5f0e6e1d5c31d820f14ae061c5b440d781ae05a60b4811b0aea297a097c12314c2294c0c78695034e04bc52e418f824629545298a5f0236296c0058a59048a2944278875d11f22304a9b4123831e294c1228122831f29842b7818f14bd048e0918a6114a212240d58a5b03961a5452f41cb94a21cdc9b48c1c831f046c52d800b14b21cdc20d8757039623e452b88c12721061e35c8a5f0236296c0058a590a521b1452e915d04d223e42ea88c126d6307452941698236297c0b48a59048a29443b181870b62172c2e88a5714aa1764200853d270628f4a4888a102ba058423788cd149a29946fb41878236297c3d3872f0efa02ac52186b3031e4a6c0c342458d36297c08d92668357294c2de864b0ec606ac0d3ca5b02361a3c52f412f94b6046c52f869b14a229542e08d1e82371d54097811b14c2069c117c805024d069e3aa812f0236298452186b30c9601d411782e3282504be0d3812f135229820d3ca570eca04bc530807514a616dc84286b11fe6591c718412f834e293c097896a834f049c4028a61034e092452b41a7824e06944028a61149a1d9c12281270c96201453091db11f22304478889d12623d1c0d3835906fa0dec48791810bb2294452c94a315ea29520d3cf4709d63bcc16183551262530c0748e231df6296411881a721b509261aa87af12621ed42808a5514a617048614245a3b623bc86b88f112621ae4470835929861cd452c89c72642294c19b8a568397275c29190390396570211dc6b1114a232c395900d1352295a117ca530b7a16dc6348a58845b173c9a741ab9872297208dca5f0356293c8ed88f11192290c116811b14b908b6521864b024e476c47881dd149a3be43208751045a) (q (ReplayFast.packedGroup 6 0x73e4028583039d08261048b82869718dc1a540b5817202ec05a82c7230226221f2c29b0ded0f7e1718a29124e077c19e43d999ee1df2036c19500d90f4e2178456877f10a402782768773017caeb43b7858607aa1d6ca3927a50e9e3978a0d0c4e38821c2c6d101a21e5c14986f68433376410c821f043a3c5a029c21f00a50dde6f28e5086e71b9c6f6829312290d3e3b09448868b38647c488b486871a6c70c87430f3e1b1c360879524aa438c37b86192bfa3a5c14c92d4868316cc2ec948a867b0444558433787fe28da097cea3025d018e2278062863f27cc590431982222f92061c0c30c990c5e174833683f71c6c0fd4309a49a2d2a0e5c5c503950bee35a849c85cf148c96342bd81123aea023c039008d0016072800482eb03a40ba40fd81fa255a001c6d700050abe3a787bc85534a142c4426b8e563fea122c2a1057904266138108844b16d45ed41fb8e2a11f20e5c6b5093d06fe1ae891c83630b4c11587c8835f0b6477d4185947205b20aad4d7180d043e32f8f091b71042e02c8045018e2f04087813f156a04ac5ac812706422ef43468bbf03fa042a095c0c7178201140958155177a07740c241558d2e031c5e0812b177e1ce40878ab5008a01645c780710eae23dc8ee887f02aa1ae47a384eb08b611641fa866717be088a0aac059008a0d54087813f018e2f0439887af02aa3d1c65c8bc30b1223847448359293e299ca61415580b20114063810f027e2f043d7835502aa003c744858882ab031c087813f156a2f040958b8f00e21b945df87390eae23dc8ee81db0cba089411181fb0b12031c5e08059008a0b0c3d7839f048226bc4d987b51766201436596352b562f0c5b688e104d20dac0b083590bc24674a6180d31e9a3822095c68d018e06bc022410f94b2031c5e0810f0256049c135412b818e2f0402c8045058626d47c28e4f062a2f0c3488203037e0d641bd89ce821f29640638bc100b20114087869703622ef2087ca59021e2ad45df81bf008a01645ac81fd021609741ac8045018e2f040df8127177a07dc32e865f00b207943988bbf156a2d640fe8155171e0b0c3d78355039609cc9228f471c5e510435c8cff11c215c40178bc30256174a0e5c35916b20164113823716da3e648be8d06837f031c5e08059008a0b0c3d789b503960c540fb8bbd1c421974ad58308821f016402287af06aa296474481bf177a51042e58731018e2ea490c8bc1177e1ce455a89b5021e2d640fe8757021623dc47788d3108e091412ec159298509160fe82c306aa0d641738d070e1a2db4a5083770e5a5692087cbb30a3601640638bc10e72296402282c3136a26cc16f8f851686393c18a8921026e1d5c5e18b6d040623c447791d702c20d641bd88a921ae043c43b8f731fb6165c47091c10bc6382435e919e837f031c5e08059008a06c61aa812719da0612063c0c70d31055651690cf1ce1042e1018d3d0021031e02280590d2a2ef462787610d362e3c55a80710e5e1ebc1aa877d02aa376c0638b9d07fe1fdc72540c7808a01641aa847502222ea2059d17f0ca101160068bbf00b226d402280b3018e1b14a9f82311bde06c41628604818f00345df80450d1e2f0432086c51c762ecca9f822700b210e45b68bc32286476c478816110a20cba059c00d177e1a345de8127048901160068bbf04d601640068bbf01662f0c5ce843916da1d9ca9f82270e561ac40228b59018e57ea022cb9d0d6201640068bbf01662f0c02293f70d1e39f2022c00d177e1d445ce86b10e56016402280b3178610e45b687672a7e089c3208b7f23060b2ca7480c790aa4ebc3b740b38d8a10e43d0964b1fe501165ce800d177e48645d4868d177a1ac4201868f037e2f02006c66316fe01145e1800d1782402c47788fb21ae219c0638b5920061ae40598059183e049c5de40c7801a01145e08bc30e7a2dfc063934a816754345b6400d8d2a2ef40068ab50d362e3c0228b7f018e02cc90c8ba9080215f403a807119c1031e02c83590ca2450a059c0590746218446488a5173a02ac23a400d8ade2ea45bf804517862d641b0869b00b21cf43b18663135e26cc34a8bbd156a18dc0fe8707173a00345b680c71f3214ec3a082a9055e1a2c8a781610d7602ca006c149145a1d840064045808a042c02c80ab136a1d0c7c081659c3202ac3d086c71cee495415e90e30dfd042e02287430f4201645ce86c71cee1a6c34a8359171e2ef431b89ef118e213c958964b17664ba4842822702162db2022cbc10e7201145d4875711e223244288165173a25bc5de825d0e9a1cc43d0863b0d8e123c2b08e7726de1e541138b6d06b2168419582d185961c9a12ec66303a60972129c7310f4218ec363895c82cb2dfc5e0873900b226d43ab88fb10ce094c5de863b02ca1b1c2478945039e4124353826121d65542129c1270e9a0e3c151404597821ce45bf89b504a62ef431b812722ba1d341c788fb10ce0a8c02242cf8722438a151ce7722ae1bfa022cb9d021a076c022425380b22f043d0915d11e22144129800f0c761b1c2479343044e09845b686c12c020d640858bb284a701643d082fa84931b9425e40c7818e2dfa0d5d0471c51016602c8bc10d2a2ef41248bbf162a2ad465a88d1105a07acb1c869b171e06ac18f857d054a01d40388317044506ae0d580591782) (ReplayFast.packedGroup 6 0x405ca4f8d1d0736403c5fa8127174500be003856b0ae206d419180fb00ba404c75a856d0a6603ac067802f2b9a1fd48088063202d033e003856d005215ac0758571036a0c8c07d805d20263ad429980cf2022018c80b949f1a3a378462681c2819f42c487580cf019a37847b581c281d711bc2b58571064606d42e48c9b20720a141fa92ad22a60434a278b95152e2a5454586b1093101762b58571036a00a42b680070a42090439985590aae154402e84dd21da10b44368dd70c8240e449e92ad1cce2a9416e405d9ef640640c58f0701e23ad403e90150996017495a80d301d65344803900f289e09fc8c3405da02a3dec80c818b1e0e03c402e8eb5007e303480b80d901fe123413c80910fba1fcc096816d13ea403a0b6c36d06be31020b4c16d181903ee2b6800702d21c443c681870a8e41f407d4187800e1be20b4c0070df215ac2b680070ae206d40b4818701f703ec5c84187a0fa313407292b482d306d4ae6932b017204f41fc40298e66001c15a829500331ccc00382b502d215bc2b680ab0f4a30147449601090e265c00c818f0d3900663998007056a05a460280ab0f4a5804744848725ba00a4055801911661e9474496010086301415a8007090e00cc4cb82b90ad6148439989f92832040c0c342b985824dbc0f7827701ca2622014c0ab003222cc3d28c050ade1d2c003960f05762fcc43d4019803200a215ac0ab0e660ad42e881f8856b1c242b68007210a15c464d89f0855f0b0c5fc8e20833f25c45b9419583b649420b8d20504ed010e0188170805300a4751804282e3192411a805682270b0c7234109959638ac22a8a808153388417694c280db41f46268d1d11e9010e0f78274802f15c40da40078ae20fec16b8007002e044a01ac08b0c89005e0038051009602ac13b87330de215143be400787f60b5c16a82d30e461d4c0558017006a48ec81c96012752001c8304035806a0fec3918521002e10c487686a7003e33fa01ac3fb002e1c8c7ab85210862007c2b7804300ae00d412d80550a9215b43b990872b56121a01ac3fb0e46005c00f85210862010c02b82310ade00642b5810d006a024c027856d172a027435394fd0ea6356c178856900da374204ed5ad0fea200202bc6a9140a1ab201ac017006a150c02b40358ae215ac055873315a206d400b85210a9210c41fd810d0ade010c2b68b950e46007c05580352b5a1fd4a4482f11ed5010e1fd82d3002e006416b82d50e461d4c05585c92476464c81c92a32752001c8718276806b010c353401787f60b5416b8017006a446c2b681350ade421a021c7330a86326201ac3fb05aa0b5c055801704ea00cc2b68525026a15ac39185210e6640e42a485710ee615bc0868b95006a010c04e82af0d39027609d82ff05e20f32021c1b5064a1a742238c4c806b0b4c0868b950156320416b817105aa09d401987230aa21554a6d86a30ea600d43cb96150d3900d6a6d84df1812067c8c88195013a300a00bc3fb0e4649342b683fb0e460b5416b856b05a61d4c019840f002e0b9c02185710aa21554a6d84df015205bc6049209032a0fe4177803481530b540f7404387f60b5416b8042802f0fec16a82d7002e010e49281ee802f0fec00b830105fe0b5416b8033081e02a449e87230ab2536c01a81ee802f0e44054893d0ae20fec16a82d70066103c2b587230ea602ac29082410a6615a42b783e107d20fac22284e50d4e1ab406986b904b6098c36382b50dca1ae406983d524c603b408481b509b60e7c3258043002e01d2021c043057237cc72b8e351cbe39744818e028573391415c809100023b6c74a924f028238e215cc7d90fbe21a442284070572425484b84c108e50ae610e82b8880f417c93b90728087010c205840910de115420387dd01223b42021c043008e0002204c40b10d621bc43487dd0122373c73d8dcc880f00f422a840b10de21c43ee87d70122000474d8edd028246f215ac2d304820bf4176935f00220e7c88a862902123b947df8565008e09f415a88412376024477090771b910e46054893d0ae20fec16a82d70066103c2b582d30e460b2c29080b9027653948b1856f07c20fa41f58773080e0e44b0744078d5a089c35386b9293e04242038075002e2e8a203c75d11e2042c204840704d110264288b7524922eea203c75d11f223042ec8c1d1735042603a8b95002e101c62f8c9d18ad02a61fd82d705aa0b4c39187530a421ccc04380330152066c09d94e5055e15b41f09039021102a61fd82d70151101e1348b9687f715bc2b68dd7142218ec34e43298d263c1a060c13905ae00b43a980c12ced009e0138a208507006c0169216804f0a0c16b802d004e00bc296801b0af629b439883290cd1073e0e783fb02dd086610c8aba87f738644d490b12b0905be0e78ea302de55444d483fa880b0c9460643fb8c761584ac7898904b602f21a2c5710ba505be34b8ea3039e0fec0b7848e84a7056c1fc416f868a03a407580d30d1a1e843a68731281e1b0431d8561241e26a412986c7084a548417692bd002205bc6268aac82df401c651821d04fa38046f48e4d1caa01fc0b743fb8d1a386434b844b1c4e18f41fd86e50d4d0fee3d08ea30d1a1a5c70c844b0062007c534863d0cc207a47c490e313110fe6a278074839f15840e743ed8a9640ba1f3d0e31e29))))) (q (q (q (ReplayFast.packedGroup 6 0x1d9c5cd86b1020e0b8420b410797361ac49fb8e310d222a7207fc0eb01fe0dfc4d68b7d16d61a440838bb70e9a0e3c8ae88fb10ce0a8a083c12718021a44654891f15f503ae07580ff8d2e2e32075c37f0eaa1a442b081d3024e0c7407540fb83d60432075cc011952065c57d40cf8d4612da045c9d3105e091c81e40838ab240aa040d36f0b321df203fc2c7187501f626c81d880f70c9408b81b50651015e5d1808f163501062df85df0c1d00fe39b85df028d00160028ec50082203401f839f0ad64cf402240418082015c454899f011601ec4718851007e01fc0408991270e217c19789c913160d641f7405780ae020c4bc81db107200fc03e808104a20aac4a64057819e015a041c9a50106001400788a9057a022a041c9c900fe214401f8081270e020c03f88a9266e0014007880d00162644044933d143d015e4548851007e01fc0418081142a282499b8a23057a022451a938713d901064458839000a1ca4041807d0102122402089a50b8203ac02b800f13061ad412a849b11aa0a942758763131228d202bc83903b6015c4bc40eb891203ac086800481d7122407588a910a200fc03d8081136e262c04590d104562642075c4891152214401f807b00fe02044db808b0e6218ec0f381e5036225f44c8938713920cc43a682d080af01f404096628083222c07589a4807f015c00280fb007e265400291db139258440204057807e015c00240fb824e00fc4ee873b0eae001202bc68d008345744df403f932a23c402b8041007e1ed44db80cf907201f404089790d66340c12b403f936e033c01f89a481d7020c03e86b1271500fe002812710a2203403f8081132200fc2e18ef9065e0c5460d8978819f0694002404191e2033c07d8805136e010423080ea81f7001409389b6819f22a40454041800a0d544bc86b313920104a4b4057819e23c40dd805701f6022409740fb91e222a439887af143616c4005810b00fe020c4d585930bb21754a3a89c880af1ebc1a888a900ae0224744808a80af18ec39887af143601fc03e8081137a03fc1f880fb00ae167c75040fb81fe26f407d87310f5e286c35195cb0d1a389c08391d30b3e08fa083c07f00fa3a9c7098eaa81ff00143aa89bd0c7603ec35392bb143a1b2c36491d30f5e0d4437383cb12da07cc19040fb91620012067c8f1019e002c075c8f10256203499e408b80fe020c04540cf90a201fc040898b038a2642045c9a5266e26aa002c0cf000a25e44e18695129a01f407589bf04b226da002c9c30ade001403f808300fa26ac4d2851b114d01062dc89aa800b022c4e489c3000a01044ca80c7267a2044432934703fd022e067808b01561d8c4e1807f010216fc99e880b1026435c427938701f603fc0968169020e27b20b4c695138504b63958bd6820f1d8c39787a7269e10e4b0089bf0e7a041c39182d326860d1c35c876f20061ac44ee4107846e041a07fc72f13d208dc3d3934f087226fc39e80ff0e46041e9b993410b3e0d647dd86aa81ff4d0c0dc86b90b3a400c9cf89d081f702ac4e185cb1f01022e002808b008903de005810a81d71a3c4e140cf800a2652050c1d52a55026e2529396812306848a34005800a022e2ba89c2807f170c03f807d011605f2002c005138615f44d5803f1c0e022e0888074800b022c4e1800500df15f403a4005800a01fc03e803f0a66486494b85cb0af204440bb880f113e56cc4ce83fd133d00fe2b789a4800b1a6c04886950f561cbc3b0868f0ebe26fc6508005090219ec01f806f0dca44c4027965a80df2fb471d809b0e42006c5ea403f810601f40408ed51dee37ac3728eeb1d9d001603f807d000a00fc03780a11d4a14c439091d30b4a4c4c35386e707910286af382bf1a3a0f92037c07d01023b4a01fc80917d600fc050400580fe01f404080051da64bc47eb40059bd60014065837d29da579a002cdeb00fe01f406794df00de53b40b58fa32bce3a94002954a819f01fc03e95dd226614c400e816b01463a92048c69506aa2fa43b08e2104060abc0c980911b7215f45a2409180fe01f451c826302d63a92045c08b138616fc03f807d010205ec405884f0122264419882cd0be6262a048c37903fd022e0638a2e80db1e843638e1913521b0492a92e9210a2412033c64b03d5018e359806303be076c02e810d1db21d943b38ab301122aa2031c6b3282601762df810a80870dec846403fa2e20f22019c7330b11005e1bd8d34801300242b580168013001c18e8008805f010c0f74009801203ec014856d000e34bc01f856b00662e448b2802f024e1ac470640338ada4f442b5808b015601b4626817104ee0fa42168051050600ca01fc0fb1d6a00242b680070482405401f9017091a00bc02e901301ee40442b88a7280bb41f41f093cc807f002405587330a8a4aca017cb91024e3172004c0fb005215b40038521048215ac2b881b506463c1c75a803f00ba404c017901509920f6c06780090b1650d42e4885700c6019c80b406381b212340838090801302ac003856d005215ac2b88323036a3c1c07d8eb500ba404c0179015019e0f6c264803f04821ccc29980632022150c004901701b2123404887d910d211ca004c323036a527c68e86f5027a0e6ca278273201e08dc00440639d6a018c80b949f02d1033e19181b50a665734808849100c6) (q (ReplayFast.packedGroup 6 0x44da0b7c5fd0e961b1c7ff4111823604445cc416780f60952097d49d23e2457207bc167069103160c581c480f7092403d810f018a04bc60f8eb705b64214365916301723782062c24900f6197c34b810f0016031424786c104b608c44c4949f02de0e4a062c24900161a540f293c1021e03dc34b8b95170a2e8c5b98bcf09e20d7406241e5821e1a5407b868d00f607948f382490cbe19740f38697201623e447d88c110ce09b414f831d00220a6412b42b5983a2e9214fd00b11f6219c47c88c111ee21fc751873105322de45bb8b8709e240fc5be8007195e2dec1f983fd07a50a6614c950d172d0a6660e950d174909b65b3928f16c90926136835304921b2c4ea426d80f6197c398826d04b6098c067936f04ea1bbc1fb42759b5e1bda067c6e5019d09b603d865d0e621aa495d86e7193212ac139424980f6197c32e877b224a09b412486a884af095c55540f9858a58c203dc0f900f61cc40558f152aa21b9c37892b926dd03e603d86970e6218ecaa89379096612a453c8c9926dd02063d09059059e1bda03dc0ab0d1a03e4003951b24261a5c00581cf021e003c34a807b026e09d414c87310c765544552877d1b820a542e99489232617ec2cc808121c60f9c95d86e51b3e4d7c14f856316090a7e2b18aff203d0a6607c86970eea1b8c3788277000e311caa84295800e283c2e940f98d2a043c18e800b0d1a1a5c07c940f11120854547925b2a4503e634b800b001e1a5434682950022055455d8011179607f407c8bef17ee13c41bb42958d1a18fc1098695021e0c74007801117960a1655d81fd16bd043e14a810f050a0d54005873115a2001c2e9429585860a6448d8295276a025c3518db90cbe12da14ac7af021e0ba434b85e5053e002c00b8294853f0b0c14c86c912350a6616187af0dca0a7c14c90f526dd0a6634b800b23660a64710429f8dca1ebc1aa87311b5e4dba14cc6e50d2e043c142800b0e6246cca6182f705da35849b7410f8d2a043c12ec25d04050a3e0ac8320821f1ebc39883550efa043c7a382990d2e0a3c005823726de45c4845417d8ae20c8463b410f86aa1cc4568817d0cbe36e41478695021e12cc3108aa522e105f634b8695056a0c8414f82990d1a1a8c372940f00160a14398817d102e08dc2ab8a6282fb0b0c1cf82411c5e378c071805f02a2581c13e94c312c202dc4fc8f4f01ea43140be42b5851e0a64351829b050a080c71080b7032629941ce429f8d720a64346940f0d2a1a5c1478aad16a20a7c101801106b207f45e588e118f50a7e34a86b904ba0d6434b828f0d2a2e544708b9684bb0974190429980160a143d783550e621a5414c82af0efa0d14190429986aa0b0c13987af0e621df425592ba852b080c87e94c2850b1a5c3d7873106aa1df414a8245078a0a3c17482851ce20abc63f81e703ca197405c897d025e4aec1ce84851a290a1614282990f5e1cc41aa877d0f6a1a5416182e900161b24643858885331cc414a829905da2dc214cc2850a520a3c14a91d30f5e1cc41aa877d048a0f1414c86a30b5d0a660d0812f07390a163d7873106aa002c1e28f47293e0a647108f470f5e1cc41aa877d052a09141e2828f05d218ec097909926de0e74142859d03ce345214cc7af06aa1cc40058f470efa03a4845936e852b002c3da820329861a5c87e428f93520ba4459802900161cc488985d30d8e2fb2142cdb91c1e5542141c76525b5063e06f84c5031d096630390cd2c1d095e9088b4e84ab56141f886c7091e18ec3d087310e961b040e795af0f2a0a6418f92d5067e0fb2128c3810da628c2123d2fb001d08fe04480fa845f1d74478872911aa525c2fb422b86e221640c74005800a0ee20ffc0051ea107ce002828e80d7001403541d9800a28920eac0052439027e002809e83a70014a4241c9800a3aca0e2c005230d070e00287e28363001492c4197800a230a0c8c0052371063e00291d8830f00143dd417d800a4672098c1310c961d545568b2d03be05f45c58ee9171205ee132869c8263061c098864b06fe04845cb91db11e205f49c2817b2bee043424085b91719061e09f864b06fe2e5c5c58ee91712142442e91d7171a05342408089191e191a0bec007161905ee35990b882630a7c3d6813f0c9654fcafb86c50392136c0f581ef04c20994118825b00a2118437b8dfb0fea456c81d85f10e2e2bb442e819906de04c20bbcb2916725434593416d80161a720b5c76317e1009671082c3004a278c7a3850717f105a619b8824813b138c6f7400d8afa1dfc2ba80eb0d1e0034325856f174e4864200853d11422334221400d8e8627cc00686c71cee0684864400d801a386404e41078ec2356a04ec74321c61bfc871879f0e861cbc05d86d3070a37b414c80ab1c3609ca006c09d0ec2003204ec09d01cb1d841d3409d805202ac2e98f80801b1dfc075844d0e86192c397868f020e1bcc37290c90aa2186c26c85170ade02ac2aa854b01ca108c006827703f6286426d809d0d4d041e3bf81071f1215bc2ba800c820f27cc0c88988801b2e9c006868f176d00360759219177626b4006810725361acc58980ab06863e02083c4010e0a1da42dd40ff93e602d445940eb977603ac07f837f0d362ee207fc6970b3631ba075cb8d01d61a5c1178bb481d703ac07f8b8d020e1a5c5da410796d6) (ReplayFast.packedGroup 6 0x4c60928119010a19e465c81db058604c20b6c12502da04dc03a416d8e32046409281ad02da01d418a815b23d2352a0b6c719023204940b681ad87820ed49be416d824a04643988d31062a0b0c171412582321cc43978125058e07ac4fb88b30dce05b41e083210aee349cb1d81f7024e1e24398872f2c76476c47c821111821cc4b1c93910359084638a8e3a835b1cc45da416d810a1a4406486f30dce04644fb8d971b2205b46c78453198105b608c8731024a07ac6a582c711661e242a88d950f0636241da8d30825f30440938a7a82330464092904d0e5e0c74398873303d6352cb1d8dd5060e0824a66878906c2362208cc7130e321cbc08c8293052254d208cc12522761cc40f582a50e5e1ccc693963b1baa08248fe878881cf039c0db408582da02143978125064a04640738d3082331c54a9682c8810b1c541638085249a22ca042c72f0e6204940f582bf010a58ec08c4085824a1cc40f582bf010a04666a594031a4d0216092811902da06b4398878904220b7c08c87130e3204bc145830b00222c1c1da80848517049416f82bf02321c4c38c940307620c4c09d8d29010b049439883750436021413485d515c6018c54d4085843600ec1458f61104e465443e87cd0eee1cc439786f30d3a021422690a91cda3a4c2208daa825f049415f812e8423049415f812f024a0afc08c821128060af410d8d28857b1cc455b42118e621c4c38c830b061e00441ac8559043623846c78667160106b6397873103d60c846608d4b002258ec10d8127156d05de0bb80c882f736440bbc4531b1d05b6398872f024315ec34e4119824a2bdc1488733042a084400e802d01ca15ec08c8121025f3304a018cb6824315cc2bd81250e66048410486e70262119c09741318e620be418185551a96365c6c48d950f061e22097c3ab0baa1ccc90c816f0215048609287310e5e58ec03a8d6f1a9633cc0a083c105f23422072c7310e5e1a72064c0c902622e4a064c17702da04bc0908695172218dc06481db213604bc0bd869517221ac40728b8d025e06b45f48b8881cb04bc0d6817b01ca0af4063812e857b04bc34a8b910d6205ec0d682e91eea07345c48b650ba22e2c0b0851b0d0905ee06482c116ed032655680c9035a198c5bb812f058639c4a07834e819304bc34a8b91035a032408582bd17121ac41cf872b035a05ec0b6812104d63abc5c5800709450af6055812f0f4e1cbc1e2856f171a0af45c540c9825e06b434a8b9102da048405580c908c22e241358b8a85830b0405581ac858304bc34a8b910c6e05b409786951722076c090909b0d622e2409787a70e5e032474483c5171a2e2c1cf8045057b04bc15cc31900dd06b6097869502da04845c88aad06962c320bdc59b025d05de097859b172d05b609785c30ade2e2a098c68f025f04bc5c88b95024e04bc5ca82b9035a0af4394875d11e6048409887c102ee2e443588b890a122c345ca87ad02da0994362953f2a9e04320bbcb910d622e5439b875d11f6219c47c88c111de435c1bf817b13022cd45948177166e0e8c7b3808906ca2ccc99081d91c4505ee0858b950eba23ec433817b16ee54345b2417b972a1d7447790d711f60b4c21c82370ca234041ac8c31186a0e941968c32826345bc5ca8b91026201d4586817b0b022a3215ec12f18c10aee13f80df038506b65ca812f05722e443d781ad05760b0415e8c60858316c490c873322210af65ca812f17220ae40d6810b025e2e445ca87290eba23cc09087c10d620aec1618b95025e1ebc3ae88ef21ae2bac34e86c50c822e2471d8b8c85772e5409782b9161906b60988075062a06b47108b0c85731d744788b9100c61acc098807502423f042c08b8a825f2e5409782b90016059c120875d11de435c47888a9113a18ec3948121172e042c8b78a7517120af415d955102460fd45c585370f2214649bd8b8c857b2e24005810b02ce2e5c4cc875d11f6219c47c88c111de435c0dd808916ee2e34990896b0752388c1b281d88577002c0858167172e542c5b2846f09020b945c642b9972a04bc3ae88fb10ce059c5868b97021e2ddca86896b0a3a2d92097c12f00f62c32097cb9502ce04bc5a8873b001618ec090868d155a1d5c93e86b502162e2c5cb8b891726083cb068b8d01122d92097c24102ce2d4431d812f00161a345568b77172e45bc5c994972c1a2b549f38b64825f048c0ed8b510d1a2ab40978b92853f00a4104426da6ee142a104c0ff0eaa059c13690810e96042c3d086c71cee27cc3ca83590d3a175410487390eae23ec433829f024e46344c482a50742051c5bd429f8216051c5d5429986b20252136c1670d220dfc136829f0eba23ec43388f91182420407f874b02560a643ae88fb10ce23c442888c90daa3bfc07f8401182a1c2c38796190caa0e3c73b8561044e076c1ac810d06560a8c5b1429f84da1d7447d886711f2230484080ff025640145c04299a00a2dea136c0ff024e42040858b5b17562e0439d8f5f0f3a051a12bc2d91f69092636d897484871c6c38f93410f1e4d0a045c9d30116090c76b40ff8492043c07f424984aa03fa0f3d12f0eb905be7b7860e81ff03fc0b741e5a62e0efa0b7c7b303ca079c6f786e10e9205bc68241e783ca1ecc426837912461b343a487a50dbe07120f2d6110f6507163d2879717da))) (q (ReplayFast.packedGroup 6 0x342c6a6818918a2070c8da8489085639e46a7403d8e621cbc399963b041200f2029c79305420242027c31d1b1100f613487888067008c2268085006635ec8fc8d6480670214b208023089a03bc8fc8d69040e35aa011c0231982008c0158cc7019200cc662844f0162332a019c0e50e621ccc2118023007a00cc95b8085000a175439887790ee21cbc3998cbb04ee06b4b1d82090cf21e248ea8737243240c4b1c403d8cc61cc43998423010a32fc0028771095e013c4b186f7199610a466484e70d9e19e40e384c109b632f465d809f0302436465b40338e661cc4211848900464adc6588085197e32ec3e182810d8a333a015c5510009008e0028551019200142ea87310e5e1ccc011802b08aa11445ff8dab0c3648640f38a46805703243988733084600140ff81751a71008e0648033004611542288dab1b1e046469d402381921ccc398877700560014042872f03fe35ec6d0861b0a1a036c37285891b52155409f828109a2344c4958d2300fa008c10f821d1a9e359414b8130804702146bd86e51b520a0409f800500460124039839f1c0a34e2011cd13010a35ec3728da9050204fc06d850d000a1364399802319ca0134975824105663cdc4218cfd238613ba011c0851af636a414084890eee1cc438c87790ee202340118201097609040c486650b4607b46cc89fd02e500ce2448005010a1cc43978733006635f401e861b095e1624673813f00a6008c120824b03e23542029c0851afa087c0928d50807b00f43998dab02ee43f469d403d800a187c69d40338192001422980330a12187c69f40338e661cc4064845309120014042872f0b12155409f803d1b0234640198db107c6258c98b8ceb00a63552019c0c908a602146c087710dee04fc39887331b0e11bc26480e50cf200cc6b5818103a500ce00284e70eee1c5c36680330c1100f628680050e5e1ccc398877700561c5438986e5007a1abc302829d025100f600284d90e321de401e80892a76182201ec6e5095e0354250800509b21cbc3998589027e155406484530e62361c2ea806b0c12482410580cb0302037401e87332432021439887790e5e049413b81d70fd258ecb1c93930f1100f61ed84c90e621cbc01e8e1681bb02146bf8db31a2e349414084d1125501ae25087330e62361c3bb871710ad00ce0448856800b0374399873100d600cc38b87130e5e0014211850905521284afb845c80d7001401980dd023201ac099811f0a1203240428d2d08a234ec398872f0e661a74410867f11ad047e06e806b000a00cc08f81190e261cbc3998717055216242ac813f02ae016c0428d2d1a1233bc06d86e5031625946a187f30502134c0c84133823234e208fc0dd0066001408c8d4081bb11b400240339a62001406e87e7010a3b0c019814f0a1e021476180e90ef21dc41e5819d036500ce0428ec30e5e047c3168032823f02140a78ec280e7036c03940dd800a0eac231806b1b2a021439787331a2235dc0c586e51b2e0a0426980dd027e59cc69840dd80b602146bb80db032e1f340d891090eee1de43b893c712ca074c6a583d901ba0042035c06b000a0eac66084630163046465b406b800a1cbc39981e300d611b42c4406b8c5a32da01ed1b516aa10f2002c03d198200f408f8cb30ab2331c0308ccb199a13140e3872f02a200146628e79236a0c8417a82f90392330a002c03d023e32cc0a88ccb199a13140e387770e621dc4397873308d616242118d870c1618cc24491c709f223646618891197a0634002403d823e02143b886f70e621cbc399805b2c8208440b68133007a113422984550436108c6c380b1091205ec6d68d7d0b12471c262860b1b3601ac27c403d8192119c064808508d607546c78d8d1aee0f5c01e87d5043e08746a5926300210756042872f06420bd417c81d51b4235ec6d38d991aca130c13f818d043a07ca0eac085007a0a446d68d7d1b36359c262818d04fe08740ea4291807a016c04284c31cf20f5c8da87d5051a07246c1821d1ad90a360428d63043a35e20e4c085031a07240c8827f1ab904ce04296410e5e36d46c885591b56133c09980c908d60c846d282f505f24b146ce8d6b236a0722099cdb5099e36440428d812c821ddc39887710e5e1ccc22684510b1236943198d8711b2471c6b58d9d043a09f40c68b55026505b604287710dee047c108857b0ab205440b6428b8af6032210dc55903fd084638987171a323ddc1d580c901621154689406b912209fc03541ff9b4236942298cc481df02146c08cbf01de35fa08fc11f010a1dc437b87310e261cbc38b8f77075619dc34e41c7810a590406f8cbe835b06b40e38cbb043a35120e3c21f138106b60428cbf1a92086c6ae4131810a1cc43bc81c7026105b60bd80c882331cbc399862d21f500866c280851af635f46a480211ab9035604280db01aa337a024c119198a012465d41319df607aa092c055010a1cc43bc873303d6136c992842b095e05c208cc03d0076353a06ec05109d90216042871501ba04642ac86e71fe9046606e8125023202143898719061e0ec4b1040dd824a046404286630e3219e433f816d027e04c40d68d31076232dc69d8d431a1234dc0a0828d031233bc108844d08d611b469c8d3f01ba07fa108c7310e66032441d86f31ec904c609281190e620be409883b71a95) (q (ReplayFast.packedGroup 6 0x2adc8ed810b11f223041ba802316de014e04493910019008eb0680231789013e3ae88f91182042c01ad391179100c600281cd1cc5008e8ed88f110a20e5c01895fa801b003401a80230b0e2ee201fc535019100e620080c88047003401f80392522008c5be8209177600343ae822f11f61acc358886716262e6c3d680492a1a2daa01ac03500e900fe0058bb4806b00d401cc56b001900d601c813f001a182c011827116fa2ee4948831104121d5c5dd88f111f2242c80e880d0ffa05e40a1818301e64a940b1400d801a008c5be810b177200fc5b5804f006a2d5c0b3901d1775013e3ae856111f62eec433896b07520d643288b1305562aca01fcbb90eba23e447d890b1182219c8028bba806b008c01081271801008e01f8035004600e45dc875d11e2232407f8bbb0ec623cc6b9810b162604045cd804f000a1ec4005850908861d4432086c52c3a48dcaa5854d2bcd013e0ee802280930014116403f800a00fc3d88355021e2ed486f8039177203fc92e8b9b0d6208ba01fc035021500ee751804e806b001401181dd0c1600e45dc875d11e2227407f8bbb0ec64fbc5b587af00762ed44e3806317362c4c1aa800722220b0c5d38035003a02646dc827300a2089c01f870f0596305429c80c904e21a4418a9512807f00e45dc802301fe2eec5d3803f0586182c9f7875d11f223043fe88f110a20b7c198832b02be0d641b483d1062a01d413895370c1e050c0248000806b008c01c8bb9135a014c16a82d7222e00d421f908680a700145da806316260b0c3d7911106aa26b43a9875d11ee234c07f8bbb0e6e014c32087c5176e04e447f800505861ebc8888097096612ac2588feb0d721b24336801703ea0c4a029c005195e3d5411a8171095623b201dc00500722ee430593ef135a008c0ee87530eba23bc86b88f1113a03fc5dd876311e635cc907810f0d1a2c4c0808b9b0d2e19ec0278ba700a6445c45f85190a7214dc13883f5062a00ecae2915e80a70774346810f01921d7447980ff177635cc3b18b1302022e6c55989ad11f21ff447790d7003a272c01d807504e24fd2027d20f0c7614842e889fb1845012626280d9030d00ee31d800b0f5e56ac01d8359002e1e2c35c8bec8077393c31d87af2b560c541e4807f061237ac70540318d720a9a011c00500722ee40938bb5021e2c4c5ab803b174e002c08580ff17761d8c39d80490d2e4abc31d875711ee234c8ee88f1113a03249f787af15661a345db8df52c1a07f45b583511436008c027955103b607a44158223009a09340188eca809f0fd42538537158e1a9a024c00b27de043c58980ff00922eea01dc00b27de043c58980ff177600ec024cb9b007b1ad4a4b403b81fe2eec9f3868d16d62edcb068ab2807315d4006c57d0ade486434d80c9001a2e9c1388695176a100401c87fe801b00343bf80d6801b2eec00689da807301c455940338d663aba018d1db11de211c47b88d30e6e115422894590ce219bc3c18cd880570e1c0c240298ac20824010812717c600a40869283164a2b14155824f18163d9a014c209005207aa011c649005a08f416c8257020a4282010c2df024e2e0439d80210412008c2e8875711f6219c002874b13e607e436082a30716160a011c021041200a407d4021a03a0b7c0938bc8802b100c9284005804615cc01180850ee201ac00280210342005401880850eee1c6427380530f260a8493986a30466206ca8282df073e00ac6608d770022221c6b8402b873e0b7c0108085076632dc69680311a52221c6954021804200c438c872f00560254027402b810a00846bc80311ac609f466180db051a008c22687310e660e7c15b88432386472c86580790072353409f83ad19f5008601586af0dca0082015c7130062001438c8cdb0e3200543bc8349010a1dc4397805b079e0a3c1e54021810a262200ac021000a00542d18087004600ac289850f0a0e01f43fa8665071e094400f806d013500ae00a8005004602142b989890cc9008600280150b46137c01180850eee1cc43bc802104ee05c426d8a39090e454ca5d4021800a0054011872f0e6615cc332820916361ccc01185732432005423780050baa05742d1844d0cca1dfc07585931156232c39782090d222f2c39892e3178d005600280310056008c22685d5010a1dc40488073002a06b402480210dee590435c80770fae22640198241011a00ec2f4803d1aa102360488021004602340398031002a06b4024844d010a590403b87d7113200cc002819b0ee21bdc14d84e70d72436412080050baa00f46934021804601cc00a8049006206b40488005010e00ac22680850a26141c03e86e504f2027c503824128ae008204fc031035a00ac011844d010a035401d85e91afa354404f8ce6802b008c0468005033611b43988a3903d6480c00280850eee1c543b887170dee0054076861f131206e442b9190807700c40d68023089a02146bf8d691aa633a413e803b013f092ca2b4091800a066c043802b0046113438a8cc7199213241ed86a7086e034c2898ccb077a122c2358cc4811b1c54356407388d6008a035c46d0ded016e398872f025d00c6011846d0056008c22680050baa021439887790ee21ccc37b869124c61ae4a7b9257281e09bc00e8031007a32ec6aa8d491aa2410c6a38d4b00b6130c13d82f905e6) (ReplayFast.packedGroup 6 0x1a6033860b00c600a458480670c16018c1048b1d00ce182c031875d11f6219ca868b0a80cf042c033802906ae03ca033c75d11e2232408681db0866017435886590806047c905938516210176093810d03b610cc3ae88f11192192c54493a3161e2e849c2875124ba2b7c90540298262017432580670262049c031818b028a00a400686b1011204340348b990ea62b7a014c75d11f6219c47c88c10ffa0b7c193802927222cbc06f8a48828b04c402c40df8c2a28ec1d4939101be09fc0b78145031a175c115418b82621d74478806300ce1ca43df88d528260fd40ed8765001a06d408689d7034e45cc81c892719e104c62b58131001a16e43b2875d11e2019c9c2875d11e2249c588817b913a1fea098c12705a6019c06a95490c6a05742b580890eba23c440688c90c9604340ed86530eda2cec3b5898e823f0ffc2bf80c881df4a4411740678aee15c41048067021a049c3ae88f9118204ac044800d035a066a048d20b11a901a6093875d11f22304299820900c604ac0348b0f22c206b40bd408b8d622b6a035c823021900d61049363045d00160d88571031601ac3a98159000a0b4c45b843b023e4dd48db87d1036e39a4074857b019206e405581e50262356a002c159036201ac0e1800506f6207a002c57b0386068c0d48159036215c490c818b00d604dc0e380050baa0642002c1c9023e4b4c34180ef032e035400683af076a0324045803503ca356c04884ff000900d63ae88f91182042c0d6803481170ebc1da801721b239644298967011606b44c241c9876a0bf4a448449002e43644f18853011651244a441c7836215c4035948329de065c2ea867c838705642b8818b00d604dc3a990ef29ba0c34a77955d05aa07449c085d5032d06e6169875d11de435c47888a90ea608fc006864100fa065c28c81ad03672f242c7812a83631d5409041ad80c604ac2ec8b1c833748643074197a43206460b7812a831715c4104406b8af601aa0c4c69100d5061e37e800c83070ff406441818e9626a418f8a6f027105ee044800c82f31d8c4a7409b8b9e026a0bbc0ab010905ce85790ab0b1a3f7a0b8c33d14790016002829482db001413a4163800a298a0afc0050609056e0028dc282a30014568414f800a390a0a1c005207504fe00281f8827300145f04133800a46aa098c0050ce504be00294fe825300145334125800a448a08fc005296d04660029260820b00148894101800a3a6207bc0051a2903d60028a1881e7001423240f1800a201a077c00514ed03ae002928081cb0014b0a40e3800a577206ec0052bcd036e00295c881b30014acf40d7800a525206ac005141d034e0029118818b001473140b1800a4d3a056c0050c55027e00283c2813700145064099800a286a04ac005078d024600292b2811b001487f4087800a18c2042c0050ef901f6002872680f345fc89940779b8e194411b80b3218e4aa2039cea310a501962e5800c808f01ac03d807700d61a3403e955122ce3d740398209008e02b400681db0192002c45c875711ee47744798df50e5201641418079157a2f3458e8b6103fa088c110806508a2093432b8ecc80f301ac023807d015a003434688b90eae18ec107806b0d1a01f40398047015a003400588b90eae23e4460808480ef01ac346807d2aa2459c7ae875500e6011c056800d0192002c45c875711f2230447790d711e222a444e921900ee1e4435c8ba9175a4dbcae1846f00f204fc043903f1cb6176435e84eb09e624ac07a855512c1021e1048bb080fb01ac039868d041222e43ab88f1113a0fd403e800d0f222ec4035807300161a3445c875711f223041fa807d11e222740068791010b4e445d4407fa7222ec203ec06b008e01cc104868080ef0034104879117524c845d8404780d601cc007853f000a01ac0078ea30eaa01cc00580c90d1a01ec8b38f5d008e174c05e807f1cc601f2023c00500d61a34007863b00e601ec8b38f5d0eaa48f40f0800b019214a4023858921fe1c9c16e80770ad20aa40a78c4c80ef001475180c90bfe01dc542936f0672166456892b300fb0c746ad40778dca1b9c0719206808f01ac346800f00e601ec8b38f5d0eaa48f45358df50192002c2c4855b0aa601dc37286e7008d01de3aa806b00e60324005800f00f6156c2c4868d22ce3d74535936f090601dc6ad91b302b501de035936f0906002c3aa8073001e01ec03b871f0d1a18ec8b38f5d063a43f43d7807d2a961bdc9f182c7220a0ec41dd80f680fb0014035800f00e601ec064800b247a29ac68e93e31cc6167c786407780d601cc00587550b1201acac886e70dca1a34007807300f6459c7ae8755247a29ac6fa80c90ab6154c023c13f01c6356c7178de31102258407a831d1c3a09f402380f1018a0e7c71c8e6480e701ac3aa80c900e61a3431d812322ce4cbc7ae807d00ee37fc81640778cbe459c81c807700ff1b943fa936e80fb01ac039863b0246197c3aa800b0ae201e65ee861280ef490c6ad407380f601ae093802280b71b1c4f04023804600845ad4023819200140938b5b00b603fc5e48ab700d60dd42e78e6300462dba035c0ff024e2f248ed88f1113a00141aa87af23560034093847915ea2e7ca328baa80b700143d780ff1792476c47790d70216016c1aa82c315d600343be85cb251e2e7a02dc0ff1792)))) (q (q (ReplayFast.packedGroup 6 0x340458b7502c200ec99b8bb08117542c240800d000618ec3aa9321207e1ae4275959124064f8c95083f72a950206015916700061a5c7ae80c902ce1d54005900b11f2230402c863b247a0ad403f8a6b2582020400680d5232614a41698c2529d63c340ba90fd1ab5020647c88c1041e176446f8b9880ff00ac31d8ea300fe4f5c05e407f8056459c31d8ea32752034a03cc681001901de57c800c80a7173c078400380061a340c440038d1a014c07d805300061a34a9f86c52bee1eb403c809080a7000c02982d505a60994a9f86c50f5a54ac8ea400380ee000c320924d0d8a01fc04581bd0101022e346875d00a60b4c03b86c50c22003403f810b11de435c002808b05862f245c08b6f0bb24622045c07700a657dc03f86c505a61d7447d88670d1a022c055816c81171ebc045407f80ee1b14308800d00a654fc16987250ea21a3407194ad000a013a03bc68d01f6014c169953f00ee01fc104813f0b923fca048c10d09b6096c3fa86f680ff014c03f82d30eba23ec433868d011700145e48b3f170101feafb86c50f5e0b0c3488f4721ea46cc0544079828601de130810c80a701fc03b826500ee190474380d50ea201f428c808b025602440018641249a1d4403e80bb019608e4106805312a601e42af40918b9e1b143d6850923aa1fe404a913a8117190400682090eba1a340028c3d179101de03b807f8c8203540068e8704121d4403e85190eba23bc86b88f111521a3400281b280ef190406a80d70ea201f403b8b5d08fe04349f295f70f5a43d4a8a40778c8203543a8807d0d1a19041ba95f70f5a054ca8a40538c821b641068ff4808b15b4023403d8ad6042a01ac045007a18ec03b803504124f5c0234035957a011403d8763006a1ca4029875d11e228fc54d40778d2e0112029d1db11f2230401a8053007b011401e8167157900f63ae88fb10ce2aa4a868aab00ee00f42b68047008a043c33d803a807b00d42df8045155e01fc55e807b007a2a6a03fc167008901de5548005156e082455e80350c164864104835b15623b648ed88f111f622a4433833b2a1a0034555810f15361ad43408aae80c3250c0064045800a2ada01ac10b000a002c55b402b8d2e011a014c5d3010900160938077024e001401a81db008a2e64219875d11e2011439486b1012100163ae88f1119200d40ed8209008a022c5d2875d11e2001401a81db119201fc04580a50f5a23bc86b8851008a00a45b381bf00c219542878168805300a4325835305a619449b98143005502960228b7880ff1d7447888c9006a076c002804500fe022c5bc8045006a076c3ae88f1119201fc0458209174a011401a81db0eba23c4464807f011600a447d811d05a620fc095407f8eba23c401a81db014900d6022810c800b01140fb87af00520d54022800500fe1ac405381330069029e3ae88f103b60014052c07f0866271c5d4407f808a2e62002c1db00520b0c1aa864b00fe0c5428280051c4101fe01480450eba23c403f80c9014a100c1aa81510b621a441048c93113a046c088875b0a72003428c85c70ea604ac6fc83dd0baa0ac2052c8c90caa196431b86b10d222e8203fc02906aa1d74478889d119201140fb81db02a216c419b8655271a232432c86b1173101de003802880c7371c21c8237016601dc6ab8aef08f61b2427f84e880c31d7447d886723da4e64053405f8b9649a41364045814a049c0148063008a2514136404581be0294093875d00520034003807f0d22049c3ae80a501be0034014800700fe1134104804511f6219c47c88c10912017c0308b87179a2ec41d187392a6e051c1d484c50bb60aea030c75d11f6219c47790d709121cdc01b93210bb20d6432880ef00c240fa077c36506d62d8a030c1d9028e0ea45bd405f80be018414389ba80ff082402288f9118223c444e80c9294601fa06fc0a50052173c07981190b0502960938029013604ac1aa875d11de435c16187af062e3a240068aeb01fe1d74478889d1762528c3fd80c90af624ea034c4370511018e014864b1b8e160c4c940378eba23bc86b88e122b23e4c35c8186805300a407f864b006e1acc03183750ad64ddc0774037805201a43258375034a00dc58880a5001a1d7447c88c10ad64e4408540a58eaa120446e95f7022900de01481a50c96049c1ba8037161201a43b1875d11e222747e080a50c9e0324a51800d2b660cb429482e306b22b0c18a8af0814b192c01483750a0e01a43ae88f111520294344800c814b1cdc19d875b02161614171403780520694325837500d21d7447888a911921d5458480370c6a190432986550eda0fd483a8b11080203242839131001a146c0b0833b0b2a41ec0854037805206945848a9b0c960dd40f580690eaa037c2b685d1162e029400691d102c23f3c04f869d16a600da06fc0290c960dd4034875d11e2232458880df07ea100406485070d2244c458c800d2746083c0858585185205ea06fc75d11e2227446486590caa1db49c640a5805206944bd867b024e0ab420e91c880d300a407f8b1d00c600a43ae88f10d6620e446480ff0c9607ac3c48375014a4e8c32c8509179a0fd425e943f2a7d019e2d3800c80bb24f400640298eba23ec43380670c16018c478802906ae01a406f8767138e01742e8813f1616543458e40df80ce182c03180291611) (q (ReplayFast.packedGroup 6 0x264c11b802f002e021c39182d301fa1d643548efd29a20a84976831d04a5021e1a986970112310c0c2834c80ab0154031c07b000101560648089001a08dc00b953f01de18dc02a804700c6076c32a88cf1146528a031c35301f24a0c0318148809b01345d4408581de01f60868010809b3abc5bd4031846e00c402683530232002c137807d147236f203ec353035d013601887ad009208dc646403186a6050c00684610f5a0124005802f002e00c40668387033a06640d0831d009a01f40b989871416094a03ec573015101361a981430f5a0124005848709b62bca018c03106a61eb408c8245002e01f2018c00b06a60e34043899321c500be00b8193005e013401894cd024a189c04240878e9655c2018c04d06a6005c1ac83890062002c3d680490286118400080bd014e1f2c03586b1245e0162042c01701cd01f61a981430f5a01240058de114722bca026c02f0326005c8fa93cf0e9a00c4ab8807921c500c600b819301ce00be01780170326013401890ef073100c6018898880ef0e541c987a10da61bda026c02f0326005c0db80e11d2d00c60178193002e4552017c02f0156021a017c017032600bc3d689d90c4e02ac075402f8f5a189c058401785861ebc01786f7021e005c7ce402f86aa02b400b810f05861ebc03b804d002e3474a4f80190f5e0d5408780850ba600bc17482c300621a740a795f721ea456c3148df1062a2a82026c04d0032005c1aa82c3021e1ebc0f2801f11fe383c03bcf9d0ded013600c80170192043c000804d00ab1004023404d802e043c1aa87af010a01342559086809b1ebc1aa82c304e601f46dc810f11fe0144161835504e61ebc04285cb005e143427f804d0406278c710404d82b20f3c05b8eb8805f006400b85888033001c1aa8461002e0d54161810f0f5e006437b869d0cee02142b8802581920c842a18d5a80330b0c3d7801901d2490c6f840198586005c1aa87af04ba0064012817d018900968d491711d12145a00bc055005e013411880770d220d5416180172986068c8d3856d022e022c07f4017809a00bc1188077019a0ba41aa8025002e15ec190405580aa0ba41c1407785d21f6a02ac56d009a08dc04d87af0586098c03b80550126076c08780010d2203bc31b835502a216c403580d30d624942049c50700fb033c37b4077809a098c08788fe809b00bc1aa815105d20b0c087827304de48a402684ab147223b2017c0b500ee01f4161835504e6024c157811304de0544174810f039a3bec26d802f147245c432480f70b3a23b203ec0bb017202d411b807d073a188203ec10f05860d540a882e90f5e1a44a0785130dee1a8411a8077012e01f46dc8f0111fa043c161835502a20ba43d785130d2201dc11a86f70d42503c04b807d1b7223fc02a8f010d4603b43da808b103201aa076c56d0ba501f61aa80e1012637c41e782f705da01f408085270ba5025e16187af0dee0d540a882e90b9a147c39a808b022e03b413180fe80ef0b0c3d785130dee043c9da8097019e106447f4037808201dc41b8036800300045e3410d80020a1202bc00100ad03fe000821881f700040cf40f180020552077c0011795038e000963a81bf000457f40d780022b5a06ac0012789034e00096428197000464540bd80023212054c0011335029e0008cac814b00045ff409b800230ba048c0011691022e000869281030004653407f80024f0203cc001138901de0008bf680e7000459e406b80022e8a030c001187d01660008b8480a700045b9404f80022d7a023c001175d01160008b468083000464a40378002308201ac001179d00ae0008ad28043000458d400f80022aea002c00115b1000e5648001801e000c002875500421d7447888f9113a230401a802b006e043400380ab0ea601ac02085290286023408581ef009a04845d58b9f023628a419995b3092a0002020c00f004200d40158005006e001c5d58b9f00062f1439c875d11e22274006875b28ca0a2c08d4037800a2f244dc80ab04da03cc01b800c804717640304021800a008c0158b5b179203fc0104035853e003a011c023005701ec007402380460434039800f000600d40028bc516b60084b06803116dd008e0078003006a00140228209004600ac5e289b916b62f24471960d16dd008e007800d0046002c0858003001e00340118df5008a082401a875500ee2d845e681fd0022043c18e4023800a008c5ad856d0042082404d804e806f2be4085400f800600d4002800f03d62f140868037008e2d6c2b6802104122f24b068b6f00a6022403b8058806f003c00187550d3a001400781eb021a15b41048bc9006e003457c8573025500de2838688801f00dc00795510c76000c1fa812302ce402c478889d00822ec43c88078808300dc12f80471d46003caa884110c76091c88b800b0006059c805805902ce18ec3408753001a01f428c8c3c806f059c00187550016402c47c88c111de435c02c8ea322ce00ac34b80c91eba00dc58e897700822c2c0dd808b161e01fc05e88df0baa14a4a7540418e6e1d8c0a580410b7e001460e91610d6e4d2c7b3861506c6063a01bc00b00b200ac31d8003040a059c3aa900b11f6219c01a80810122077416980a5053200da052d1ef170d024634b802b22ce059c001800b201623bc86b88f111520164a85846f0902) (ReplayFast.packedGroup 6 0x1f622880c880ef1154064407180e20322006c5a9001901b62d5800c80d316b4006406389020032030c5fb0019017e2ff800c80b7172400640558a52003201dc03b1a7901362e8954480931eb48ea403d822e33e201dc29d02bd00a603d89ca8047000c00ac0230d7200a400a8c6a805300d403d9023002e0164029802902160d743b1802b1d5d00a600b8059006a014c1ae80230d7201ec811876300560014480913f109e02ac2b58143008e003407d851b065e279c2ca4023802e016403d9023006a008c014810b0076014c1ae8763005600144808e7f01f6180a01dc7ad00f6000401a876300560d4c21c80b10092118407785b115e6034c31b81948053008c00685b3002e016403d9023006a1d8c015834112020d641b0835d2952013c4188052804701ec8118035005600ec01e810b005201ac011800518b100f601d801700b201ec81180350056050c1a9800500a60d7473f40298b7a00ec00b805900f6408c00080350ec600ac4e38028807700d401580790e021cfc39e804f01de1a44afb80ab04da001c064846f028601ac0238ddd021500a60148e7e805f0ccc8a595b2805700bc00b80210d6a01ac00180350d660004005810b00461db43078003006a00bc00b80210d66000434680ef0e7a1ad4035800b0216008c45e88bb1152435c3c286b916d24dbc006802b08de4f9c7d28046805f000c01a8059005e008435986b5000201ac005810b004645844608865006747bc007402f805e01ac3588062805f000c01a802f0f5a0534024802a805f016400180350216008ca25804f005e0054328402f800600d402f802b801a014c07d802b002e008435986b5000201ac005867b021620dc027802f067600ec023402f915222f49c8402b80a601640158907115d00ae029805906ba160c01582272a7e03bc39e802f0d721e1c4838918805f1aac23793371cb600f4023402b80a60d743b68763065e215448c802f005645242ec810b001603cc000812d00d500ae3b687010f0200aa017c35d0eda3cc49f8870101de2f642ca402b8b2222bc4568855122e099a011c5d5004500a6489835906ba400c0298651009d0016002856b01a900162e18046800726a4014802b0d2a1b041ac800d0eca000c002802f21022f1439580c7163200cc5c140298d8e1e8401587430f2a175434a86c106b200140019081005258e46ea85bf07462194460860e80531e8401587430f2a154401580050d2a07ac017802919ea1d847ec402b8d8200bc00180291a7a00aa018c3ff0191000e0148a6f000500a600281cf071e1d3401786c713e61584402805b23460d5c09f85b12cba16640068139037a00a434d80c91942041a014c76501de0004071863721361acc01040058f4205dc01489f302ca00c484087a113520012018c02913e6000c0928a6f02ca01b2014c74d0486000a002c007015600a2001c00500061d0c01787a10d3638640308c9100ee01a42a5879510062b0402680c90d2a1d8437280311ab501360018743000a1e84030802f0d36386403b80690a961e5429580c900aa1a54055831b009a1b940f28d5a80ef058c225406980061d0c0028061192215a4034869b01921d8402689891cea3132034c0030d36015400287430d2a00bc3d0842314d2096473b8d21009a128403b40618afa000a02ac56f00050136002837300050016001856f000900c60f580c914e6513c17181aa800b386400187431246001436381c4800b00c40018695000a108c0178cf5135242042e9810503d61d84a2488210afa045c0b88f4a8063248c6ef40058d36000e01787a1000656f469e931a800700bc0778003002e0012001c74b13e61b1c12a8003005e016c73b81a10d3a141c4c48293279e09240e2400380d6059c001402b805e03bc002c31d00f9000e01780ef0002408c358803101c6005c0268003009e014c02c87672615000e00b802b00061c0c002403180021ac401780ef0c6e420408580530b7a3842017c02f030200bc3478016805f1a34017884d00621a3c00a8958809b420403f4031809a1a3c0f58031109a37bc3668749001e512433a867f0a960392026c68f064a05640f5868f01c60c943478691005e15c40648423014a3fc2018c6910d9a1e84b258e1913e61a343479023000200bc8408081109a00343b280c9054a0d6404e90e321520244071910307fe0152017c84d005e0a4c04e8031058a02ac346899301860342018c84d005e0a4c3a48def006254fc19a80dd0aba2caa018c84d0d9a00c45f6852e80631a44347813f109a00bc14980c90e9237bca9392330d1a07ac07195f72a7e08ecb2e81090aba056c19f80dc805f213404e86cd0f421bdc27f850d21ce54fa00ac015000e08dca9f80ef002e0c7469e807c802b005c0178015042e0004044806900c200c400b82372a7e03bc00a821706a609bc1528f53005e48641ac805500023d4c90c826b009900560178017002a02261c4806c810f13c40644015805e08dc018835900f60184000801500d31ac403540618ec600d200ad53f01de000431b81db2432005406b9250802b54fc07780010c6e076c7a99219002e01a4030801516f501a6a9f80ef0e7a18dc0ed921924a21dbc73f80cb0d724d0c3918d0080ab43a4030402f80aa08dc1a980170d2e264c01780f9250605241c38069016500be1a980550d2e))) (q (q (ReplayFast.packedGroup 6 0x1c08b82031c4208a40c98128801f1a6c000400d8ec20002005c5d90f1100266248001800e0002002c0650019000600e8017000a48640008f53000600ac0058013011600d418a8763009e011c7e08913001e002402940138016007400b800524323d4c001802b0012006c02980470216239c11288111182019402a93fd00464582007ce8b0baa0052005c01d002e001490c80011ea6000c01580090036002c0458035062a014c027800f1fba1dbc1b382cd1092215468380190655002e001801d002e006c00292191ea600ac473881100ae05fa002c5730016007400b800103d6038c05280050a12173c009809f00921a7433b86790cc628aa009c157022d0016005801d002e07ac07180a50152108c790961300ae3b1a000c005003a005c0048013004200940ed801f0d1a0002010c025002600840778003006a1d8c00981db00564b840004021808e007400b8021000600d47a9802b0016542c31d810b08de02046e98063111a01ac0c182fa804b007400b80130d2e07aa009c003004a486401a8763003a005c013800f004200041a580ef00261a4400f4027801e000c01a8763004a042c03c8047003a005c01092191ea600ac34680ef004e239c3e08053111e22b4425833b0bba013c02a86970ea6162409b81fb01ea19841fa8b4d00d6021c0e54013803a005c0718003006a1d8c012810b008e48647a9802b11ce22b4013805306761a5c00980e30042000c03580890d2e060a013c01d002e0022012c0030016024c0528f1d0aee045a011c5d50065007e023802b007d007602c8f530045006e004809a8033226c077401582d6304c0ae806c802718ec02a802c802338a47c581411e39002600180350ec6001c023802b1ea6001440a88cd00221a44346800101c60022008c0ef000600d43b18007008e00ac7a98015000201fc005863b0102042a004c0390cb1001e2b78007002e006a003c01103d615c4003801309d600242b780110ada1a7400b8d0f1bae1b14050891a80134f9c00440078ade001c191856b036a3fb42b780110006024a009c56f003e004c00c80110002001c2848571036a0c8c699802b0039007e009856b0ade004400280010006005c9f3802101364e1445e83330215004e00d80098ade0044004801f000215b401280050f5e000c00080130eca026c02d8098803715bc00880010e56006a00cc5710ade001c1908018803b001439588e71182185408540198ade007482580190ade0044071401d8ade001c2b5801c804b00c4035401f802215bc0048090802315c4003856f0ada007c2b589470d1a009432f80272a4a0c8432d84130842000c097855b0aaa040c06d805d027a004405f80cd293e03c488588eb013a021c01b40278642025c12985431c5a025410a9449001d0096346807b0ada15bc00f89470ad6001c29085710a920c843bd80270052010402280248083001c2b7856d003e15ac4a3807b0d1a15c42908549004e00a43bd8321000615442ab8e2701b200440788041008b04a4129404180b60c8403a8253126608a440485d914260102014c0cd293e00947c6844a804f007c29085490ae2251c2b5856d0ade001c2ac8027293e0092013c07b027a4cbcaa8401f8ae2007c028807b2bd5007e2b885470ade001c19091ad0d1a084c042401d864606d480b401b80460162009c0e32205001e0228695002601143a980070a4204d404681e8802701142109551008a001c00e80130f5e077400f8521274e016c2e8863b259e40a401490f480270114013856b0ae201d400d8051009606d402f801309d6013419280df00e23852009c1b508421a341929011202e3854009807d2025006e0228027084214842a4805b0ae215ac0da89470ada01d4003801b00c2019a00dc1b50036527c50395e10809019e8128e1f19aa01f40414027808a009c4a3856b0ae2017c0038005036a028c0018061004201ac08580350d6a01a4820406180d6021c0854027808a001c816802700c218e4997866080c340b42b880c080bf1a5c022c56f00c217440038091204600042b6800700b61d942e885cd0b62239c460805f008a01cc043833280bf016c2d885d10b9a01ac3b2808f0216017c4e6856d010d0186290856b0ade15b4000902300c21acc0028003021600d40bc876312e617542ec808700ce018c03540618ade001c010405f8ada00c200ac015001e0d2c010400d80aa003402f8061228d027604e90ba814b15dc2b585750115027685e858d1fc9002600c8008812f06d4191854704a5024e00a80e280d3015c66b402d80c60194967806900ce00b4ae7407f8d2a002c001807b0d2e01fc062805b00ca18ec7a980932aa2076c01a802100d6011c3b181830381024e7a983f500d60084044c0050d6a00d408580570ec6021c4e6407f8d2a01fa040c763120244fc1758fa50e7a11bcafb80ee80ff003c0018015004200d43b1802b00b20aac03f80010c761a3400280ef23de218443188d510961bec7a9912b009e148409a875327ae02342b88029064a35d203fc003002a008402c82ab006a1d8c015872b03be01fc65a80ef2a7e089c00290e080ff1cac01a876300562334002881480670574006402380fe008c01080050006002c01a80010ec64e14019407f80fe1d8c001803480db0194031806c80ff008c010810b00565924019c8610065) (ReplayFast.packedGroup 4 0x1a540018aaf17322e7c038803902221ffa001c0090016000c032815080070004001806f0aea001c90c857d0d3600440388013176224ec01c87fe802700043b2800509d615d4085800724321eac0099391117a22ec9c290d716220b0c7a387610d1e0f2c35c96371759004e00085750572042a008c001000615d4085806f000e2ac418c8abc801700040048695000600140378575000e48642be869b01560034347803d001601c403b8a9b15721acc81b400b83d6001c08b8ddb07be38a2004c0010afa001c08b869500de1a6c55b8a2900e200346ed40058002002c0008695000601bc34d8071000a15542ac854f0ec21a3c0088e511ca600243728bc9178a39543c180af00763922004c001000a04ec3b086950afa1a6c2ba80071ca21bcc0098e4b14e6002495b8ddb095a14342578db92872010c5004013800215f434d8575000e05a401c850d09fe269c02180d08023000434787610d2a01bc34d8071000a15642be8745000e036c72886f30dca512405792b7178a2eb401c8e4a8017001c5588575021601bc34d869500290016000806f0aea042c0098761000215f40038117289e00042be8007022e1a6c2ba8e2d221e08a407491b300061a5493c8f4d000a07ac499800b0021004e000857d00de00340094015956e00e4017401386aa)) (q (ReplayFast.packedGroup 1 0x1e00080070011002e00080748013045c00181711e0d00062be80008007000c0da40058aea0002001c0010aea042c34d8005010e01bc00392190afa) (ReplayFast.packedGroup 0 0x68005000e00040018e14800f003c00380710015)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43297 : (runProg 6 (evenMask 217) (s43297,get4 s43297 0) p43297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z865 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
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
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [57] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 27] [57] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h16 h26 h28 h30 h64 h68 h78 h84 h90 h107 h108 h116 h117 h120
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s43297 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3443,(R Z7416 u16 16),(R u1 Z4 1)⟩,⟨Z935,Z4516,Z935,Z935⟩,⟨Z1726,Z5482,Z1726,Z1726⟩,⟨Z2441,(R (R Z6769 u28 28) u68 68),Z2441,Z2441⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3661,(R Z7633 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1139 7),Z4842,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u117 Z1905 117),Z5711,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2651,Z6893,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z424 65),Z3873,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1381,(R Z5178 u84 84),Z1381,Z1381⟩,⟨(R u120 Z2062 120),Z6146,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2940 57),(R Z7069 u16 16),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z705,Z4205,Z705,Z705⟩,⟨Z1588,(R (R Z5346 u26 26) u90 90),Z1588,Z1588⟩,⟨(R u108 Z2281 108),Z6514,(R u108 Z2281 108),(R u108 Z2281 108)⟩,⟨Z3228,(R Z7195 u16 16),Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3501,(R Z7461 u16 16),(R u65 Z25 65)⟩,⟨(R (R Z992 u28 28) u52 52),Z4624,(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1758,Z5540,Z1758,Z1758⟩,⟨Z2488,(R (R Z6790 u16 16) u68 68),Z2488,Z2488⟩⟩,⟨⟨(R Z297 u78 78),Z3712,(R Z7735 u28 28),(R Z297 u78 78)⟩,⟨(R u71 Z1175 71),(R Z5067 u84 84),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1951,Z5777,Z1951,Z1951⟩,⟨(R u117 Z2758 117),Z6920,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨Z496,Z3915,Z496,Z496⟩,⟨(R (R Z1444 u84 84) u90 90),Z5214,(R (R Z1444 u84 84) u90 90),(R (R Z1444 u84 84) u90 90)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6254 u28 28),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u121 Z2961 121),Z7087,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z4272 u26 26) u90 90),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5368 u26 26) u90 90),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2332,Z6602,Z2332,Z2332⟩,⟨(R u126 (R u120 Z3292 120) 126),(R Z7251 u28 28),(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3546,Z7515,(R u1 Z41 1)⟩,⟨Z1076,(R Z4766 u84 84),Z1076,Z1076⟩,⟨(R u107 Z1796 107),Z5607,(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z6829 u28 28) u68 68),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u71 Z325 71),Z3762,Z7800,(R u71 Z325 71)⟩,⟨Z1222,(R Z5089 u84 84),Z1222,Z1222⟩,⟨(R u7 Z1981 7),(R (R Z5990 u28 28) u68 68),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z2849 u53 53) u56 56),(R Z6945 u16 16),(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨Z548,Z4026,Z548,Z548⟩,⟨Z1485,Z5271,Z1485,Z1485⟩,⟨(R u108 Z2166 108),(R Z6338 u16 16),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u57 Z3033 57),(R Z7118 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4306 u26 26) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1649,(R (R Z5401 u26 26) u90 90),Z1649,Z1649⟩,⟨(R u62 Z2365 62),(R Z6717 u68 68),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3327,(R Z7299 u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3615,Z7581,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1107,(R (R Z4798 u26 26) u90 90),Z1107,Z1107⟩,⟨(R u116 Z1847 116),Z5664,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R Z2611 u118 118),(R Z6860 u68 68),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R u71 Z362 71),Z3824,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1352,(R Z5130 u84 84),Z1352,Z1352⟩,⟨(R u71 Z2019 71),(R Z6062 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2869,(R Z6993 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u14 Z609 14),(R Z4150 u84 84),(R u14 Z609 14),(R u14 Z609 14)⟩,⟨Z1560,(R (R Z5326 u26 26) u90 90),Z1560,Z1560⟩,⟨(R u107 Z2232 107),(R Z6411 u28 28),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u116 (R u108 Z3117 108) 116),Z7152,(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z885 u26 26),Z4350,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1689 65),Z5436,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2415,(R Z6742 u68 68),Z2415,Z2415⟩,⟨Z3380,(R Z7355 u28 28),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3449,(R Z7436 u16 16),(R u1 Z12 1)⟩,⟨Z942,Z4531,Z942,Z942⟩,⟨Z1735,Z5493,Z1735,Z1735⟩,⟨Z2451,(R Z6774 u68 68),Z2451,Z2451⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3670,(R Z7688 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1146 7),Z4853,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1924,Z5732,Z1924,Z1924⟩,⟨Z2659,Z6898,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z431 65),Z3877,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1388,(R (R Z5194 u26 26) u90 90),Z1388,Z1388⟩,⟨(R u120 Z2070 120),(R Z6174 u16 16),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u57 Z2944 57),(R Z7073 u16 16),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z4254 u26 26) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1592,(R (R Z5352 u26 26) u90 90),Z1592,Z1592⟩,⟨(R u108 Z2294 108),(R Z6534 u28 28),(R u108 Z2294 108),(R u108 Z2294 108)⟩,⟨(R Z3234 u64 64),Z7204,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3509,(R Z7467 u16 16),(R u65 Z29 65)⟩,⟨Z1044,Z4652,Z1044,Z1044⟩,⟨Z1762,Z5565,Z1762,Z1762⟩,⟨Z2495,(R (R Z6796 u28 28) u68 68),Z2495,Z2495⟩⟩,⟨⟨(R u7 Z305 7),Z3735,(R Z7741 u28 28),(R u7 Z305 7)⟩,⟨Z1187,(R (R (R Z5074 u26 26) u84 84) u90 90),Z1187,Z1187⟩,⟨Z1957,Z5823,Z1957,Z1957⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6926,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z517 u43 43),Z3943,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1461,Z5235,Z1461,Z1461⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z6298 u16 16),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7094,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z801,(R (R Z4282 u26 26) u90 90),Z801,Z801⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R Z5375 u26 26) u90 90),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R Z2344 u125 125),Z6626,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R u126 Z3302 126),Z7258,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3574,(R Z7525 u28 28),(R u1 Z45 1)⟩,⟨Z1086,Z4783,Z1086,Z1086⟩,⟨(R u107 Z1808 107),Z5627,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z6839 u28 28) u68 68),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u71 Z329 71),Z3776,Z7824,(R u71 Z329 71)⟩,⟨(R Z1229 u84 84),(R Z5100 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u7 Z1990 7),(R Z6006 u68 68),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u120 (R u117 Z2854 117) 120),(R Z6961 u28 28),(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨Z573,(R Z4124 u84 84),Z573,Z573⟩,⟨(R Z1496 u125 125),Z5301,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2187,Z6358,Z2187,Z2187⟩,⟨(R u121 Z3055 121),(R Z7128 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4311 u26 26) u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1653,(R (R Z5407 u26 26) u90 90),Z1653,Z1653⟩,⟨(R u126 Z2380 126),(R (R Z6721 u28 28) u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3339,Z7307,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z156,Z3620,(R Z7590 u28 28),Z156⟩,⟨Z1114,Z4802,Z1114,Z1114⟩,⟨(R u108 Z1855 108),Z5680,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2633,(R Z6869 u68 68),Z2633,Z2633⟩⟩,⟨⟨(R u71 Z369 71),Z3835,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1364 u28 28),(R Z5140 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2024,Z6078,Z2024,Z2024⟩,⟨(R u120 Z2912 120),Z7001,(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z644,(R Z4162 u84 84),Z644,Z644⟩,⟨Z1568,(R (R Z5330 u26 26) u90 90),Z1568,Z1568⟩,⟨(R u107 Z2241 107),Z6426,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u62 Z3181 62),Z7158,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4379,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u65 Z1698 65),Z5446,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2427 u43 43),(R (R Z6749 u16 16) u68 68),(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3386,(R Z7399 u16 16),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3456,(R (R Z7445 u16 16) u28 28),(R u1 Z16 1)⟩,⟨(R Z966 u84 84),Z4564,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1744,Z5508,Z1744,Z1744⟩,⟨(R (R Z2478 u16 16) u64 64),(R (R Z6781 u16 16) u68 68),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩⟩,⟨⟨Z270,Z3689,Z7698,Z270⟩,⟨(R u71 Z1161 71),Z4867,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,Z5742,Z1931,Z1931⟩,⟨(R u120 (R u116 Z2698 116) 120),Z6905,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u14 Z453 14),Z3881,(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1392,(R (R Z5198 u26 26) u90 90),Z1392,Z1392⟩,⟨Z2074,(R Z6194 u28 28),Z2074,Z2074⟩,⟨(R u57 Z2948 57),(R Z7077 u16 16),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4259 u26 26) u90 90),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1598,(R (R Z5357 u26 26) u90 90),Z1598,Z1598⟩,⟨Z2318,(R Z6550 u28 28),Z2318,Z2318⟩,⟨Z3256,(R Z7217 u28 28),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3519,Z7489,(R u65 Z33 65)⟩,⟨(R u117 Z1053 117),Z4670,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1768,Z5587,Z1768,Z1768⟩,⟨Z2500,(R Z6806 u68 68),Z2500,Z2500⟩⟩,⟨⟨(R u7 Z316 7),Z3750,(R Z7747 u28 28),(R u7 Z316 7)⟩,⟨Z1203,(R (R (R Z5078 u26 26) u84 84) u90 90),Z1203,Z1203⟩,⟨Z1965,(R Z5954 u68 68),Z1965,Z1965⟩,⟨(R u62 Z2789 62),(R Z6934 u16 16),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z522,(R (R Z3988 u26 26) u90 90),Z522,Z522⟩,⟨(R Z1472 u30 30),Z5247,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u121 Z2128 121),(R (R Z6310 u16 16) u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7100,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z805 u78 78),(R (R Z4286 u26 26) u90 90),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1637,(R (R Z5381 u26 26) u90 90),Z1637,Z1637⟩,⟨Z2348,Z6654,Z2348,Z2348⟩,⟨(R u126 Z3306 126),Z7273,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z7541,(R u65 Z69 65)⟩,⟨(R Z1097 u30 30),(R (R Z4787 u26 26) u90 90),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1822,Z5652,Z1822,Z1822⟩,⟨(R Z2581 u52 52),(R (R Z6843 u28 28) u68 68),(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z333 71),Z3783,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u57 Z1254 57),(R Z5107 u84 84),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u7 Z1996 7),Z6029,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u120 Z2859 120),Z6966,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u108 Z582 108),(R Z4130 u84 84),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R u126 Z1530 126),(R (R Z5315 u26 26) u90 90),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u108 (R u107 Z2220 107) 108),Z6374,(R u108 (R u107 Z2220 107) 108),(R u108 (R u107 Z2220 107) 108)⟩,⟨(R u121 Z3059 121),(R Z7132 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4327,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1657,Z5419,Z1657,Z1657⟩,⟨(R u126 Z2391 126),(R Z6731 u68 68),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3353,Z7320,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,Z3641,(R Z7596 u28 28),Z161⟩,⟨(R Z1125 u118 118),Z4815,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1893,Z5687,Z1893,Z1893⟩,⟨(R Z2638 u52 52),Z6885,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u1 Z389 1),Z3859,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1370,(R Z5147 u84 84),Z1370,Z1370⟩,⟨Z2041,(R Z6111 u16 16),Z2041,Z2041⟩,⟨(R u120 (R u116 Z2922 116) 120),Z7040,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R Z650 u78 78),(R Z4182 u84 84),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1579,(R (R Z5335 u26 26) u90 90),Z1579,Z1579⟩,⟨(R u108 (R u107 Z2272 107) 108),(R Z6454 u28 28),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,⟨(R u126 Z3200 126),Z7176,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R Z915 u90 90),Z4404,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u65 Z1704 65),Z5453,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2431,(R (R Z6754 u28 28) u68 68),Z2431,Z2431⟩,⟨Z3424,(R Z7403 u16 16),Z3424,Z3424⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3489,(R (R Z7450 u16 16) u28 28),(R u65 Z20 65)⟩,⟨Z971,Z4570,Z971,Z971⟩,⟨Z1751,Z5514,Z1751,Z1751⟩,⟨Z2482,(R (R Z6785 u16 16) u68 68),Z2482,Z2482⟩⟩,⟨⟨Z292,Z3696,Z7713,Z292⟩,⟨(R u71 Z1169 71),Z4896,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1945,Z5762,Z1945,Z1945⟩,⟨(R u116 Z2706 116),Z6911,(R u116 Z2706 116),(R u116 Z2706 116)⟩⟩,⟨⟨(R Z490 u90 90),Z3886,(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1430,(R (R Z5203 u26 26) u90 90),Z1430,Z1430⟩,⟨Z2083,Z6214,Z2083,Z2083⟩,⟨(R u121 Z2953 121),Z7083,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4265 u26 26) u90 90),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1603,(R (R Z5363 u26 26) u90 90),Z1603,Z1603⟩,⟨Z2323,Z6570,Z2323,Z2323⟩,⟨(R Z3260 u125 125),Z7241,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3528,(R Z7502 u28 28),(R u1 Z37 1)⟩,⟨(R u117 Z1062 117),Z4702,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1789 u43 43),Z5597,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u121 Z2535 121),(R Z6813 u68 68),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3757,(R Z7753 u28 28),(R u71 Z320 71)⟩,⟨(R Z1208 u56 56),(R (R (R Z5083 u26 26) u84 84) u90 90),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z1974 u118 118),(R (R Z5971 u16 16) u68 68),(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2825,(R Z6938 u16 16),Z2825,Z2825⟩⟩,⟨⟨(R u107 Z535 107),Z4006,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1478,Z5257,Z1478,Z1478⟩,⟨(R Z2159 u44 44),(R Z6318 u16 16),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u57 Z3020 57),Z7107,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z809,(R (R Z4292 u26 26) u90 90),Z809,Z809⟩,⟨Z1642,(R (R Z5395 u26 26) u90 90),Z1642,Z1642⟩,⟨(R u62 (R u14 Z2358 14) 62),Z6706,(R u62 (R u14 Z2358 14) 62),(R u62 (R u14 Z2358 14) 62)⟩,⟨Z3321,(R Z7294 u16 16),Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z88,Z3611,Z7567,Z88⟩,⟨(R Z1102 u30 30),(R (R Z4792 u26 26) u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R (R Z1843 u44 44) u52 52),Z5657,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R Z2586 u52 52),(R Z6849 u68 68),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R u7 Z338 7),Z3816,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),(R Z5125 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u71 Z2012 71),(R Z6042 u16 16),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u117 Z2864 117),Z6983,(R u117 Z2864 117),(R u117 Z2864 117)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4136 u84 84),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1553,(R (R Z5320 u26 26) u90 90),Z1553,Z1553⟩,⟨(R u108 (R u107 Z2224 107) 108),Z6390,(R u108 (R u107 Z2224 107) 108),(R u108 (R u107 Z2224 107) 108)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7145,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z859,Z4342,Z859,Z859⟩,⟨(R u1 Z1666 1),Z5425,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2404,(R Z6737 u68 68),Z2404,Z2404⟩,⟨Z3372,Z7334,Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z166,Z3647,Z7607,Z166⟩,⟨Z1129,Z4827,Z1129,Z1129⟩,⟨Z1899,Z5700,Z1899,Z1899⟩,⟨(R u116 Z2646 116),Z6889,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u65 Z415 65),Z3863,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R Z5156 u84 84),Z1375,Z1375⟩,⟨(R Z2054 u56 56),(R Z6131 u28 28),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2933 57),Z7048,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R (R (R u14 Z675 14) u16 16) u30 30),(R (R Z4191 u26 26) u90 90),(R (R (R u14 Z675 14) u16 16) u30 30),(R (R (R u14 Z675 14) u16 16) u30 30)⟩,⟨Z1583,(R (R Z5341 u26 26) u90 90),Z1583,Z1583⟩,⟨(R u108 (R u107 Z2276 107) 108),Z6498,(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,⟨(R u126 Z3206 126),(R Z7191 u16 16),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z922,Z4470,Z922,Z922⟩,⟨Z1718,Z5465,Z1718,Z1718⟩,⟨Z2437,(R Z6761 u68 68),Z2437,Z2437⟩,⟨Z3430,(R Z7411 u16 16),Z3430,Z3430⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3445,(R Z7418 u16 16),(R u1 Z5 1)⟩,⟨Z938,Z4524,Z938,Z938⟩,⟨Z1729,Z5483,Z1729,Z1729⟩,⟨Z2443,(R Z6771 u68 68),Z2443,Z2443⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3663,(R Z7644 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1141 7),Z4844,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u117 Z1911 117),Z5715,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2655,Z6894,Z2655,Z2655⟩⟩,⟨⟨(R u65 Z427 65),Z3874,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1384,(R Z5185 u84 84),Z1384,Z1384⟩,⟨(R u120 Z2064 120),Z6149,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u57 Z2941 57),(R Z7070 u16 16),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z716 7),Z4231,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1589,(R (R Z5347 u26 26) u90 90),Z1589,Z1589⟩,⟨(R u108 Z2283 108),Z6522,(R u108 Z2283 108),(R u108 Z2283 108)⟩,⟨Z3231,(R Z7197 u16 16),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3503,(R Z7462 u16 16),(R u65 Z26 65)⟩,⟨(R (R Z994 u28 28) u52 52),Z4627,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1759,Z5544,Z1759,Z1759⟩,⟨Z2489,(R (R Z6792 u16 16) u68 68),Z2489,Z2489⟩⟩,⟨⟨(R Z298 u78 78),Z3713,(R Z7736 u28 28),(R Z298 u78 78)⟩,⟨Z1177,(R Z5071 u84 84),Z1177,Z1177⟩,⟨Z1952,Z5788,Z1952,Z1952⟩,⟨(R u117 Z2761 117),Z6921,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨Z499,Z3918,Z499,Z499⟩,⟨(R Z1445 u84 84),Z5215,(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u121 Z2115 121),Z6262,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z2962 121),Z7088,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z790,(R (R Z4274 u26 26) u90 90),Z790,Z790⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R Z5371 u26 26) u90 90),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2336,Z6606,Z2336,Z2336⟩,⟨(R u126 Z3293 126),(R Z7252 u28 28),(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,Z7517,(R u1 Z42 1)⟩,⟨Z1077,(R (R Z4768 u26 26) u90 90),Z1077,Z1077⟩,⟨(R u107 Z1799 107),Z5609,(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u121 Z2547 121),(R Z6831 u68 68),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z326 71),Z3763,Z7809,(R u71 Z326 71)⟩,⟨(R u120 Z1223 120),(R Z5092 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u7 Z1984 7),(R Z5994 u68 68),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R Z2850 u56 56),(R Z6949 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R (R (R Z569 u16 16) u28 28) u44 44),Z4030,(R (R (R Z569 u16 16) u28 28) u44 44),(R (R (R Z569 u16 16) u28 28) u44 44)⟩,⟨Z1487,Z5276,Z1487,Z1487⟩,⟨(R u108 Z2173 108),(R Z6346 u16 16),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z3045 121),Z7120,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4307 u26 26) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1650,(R (R Z5402 u26 26) u90 90),Z1650,Z1650⟩,⟨(R u62 (R u14 Z2367 14) 62),(R Z6718 u68 68),(R u62 (R u14 Z2367 14) 62),(R u62 (R u14 Z2367 14) 62)⟩,⟨Z3328,(R Z7300 u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3616,Z7583,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1108,Z4799,Z1108,Z1108⟩,⟨(R u108 Z1849 108),Z5665,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨Z2613,(R Z6862 u68 68),Z2613,Z2613⟩⟩,⟨⟨(R u71 Z363 71),Z3825,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1358,(R Z5132 u84 84),Z1358,Z1358⟩,⟨(R u71 Z2021 71),(R Z6063 u28 28),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u120 (R u116 Z2909 116) 120),(R Z6994 u28 28),(R u120 (R u116 Z2909 116) 120),(R u120 (R u116 Z2909 116) 120)⟩⟩,⟨⟨Z625,(R Z4151 u84 84),Z625,Z625⟩,⟨Z1562,(R (R Z5327 u26 26) u90 90),Z1562,Z1562⟩,⟨(R u107 Z2233 107),Z6414,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7153,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z887,Z4364,Z887,Z887⟩,⟨(R u65 Z1692 65),Z5437,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2417,(R Z6743 u68 68),Z2417,Z2417⟩,⟨Z3382,(R Z7356 u28 28),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3451,(R Z7437 u16 16),(R u1 Z13 1)⟩,⟨Z943,Z4532,Z943,Z943⟩,⟨Z1737,Z5494,Z1737,Z1737⟩,⟨Z2454,(R Z6776 u68 68),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3672,(R Z7689 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1148 7),Z4857,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1925,Z5736,Z1925,Z1925⟩,⟨Z2665,Z6900,Z2665,Z2665⟩⟩,⟨⟨Z436,Z3878,Z436,Z436⟩,⟨Z1389,(R (R Z5195 u26 26) u90 90),Z1389,Z1389⟩,⟨Z2071,Z6178,Z2071,Z2071⟩,⟨(R u57 Z2945 57),(R Z7074 u16 16),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4255 u26 26) u90 90),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1594,(R (R Z5353 u26 26) u90 90),Z1594,Z1594⟩,⟨Z2295,(R Z6535 u28 28),Z2295,Z2295⟩,⟨(R Z3235 u64 64),(R Z7205 u28 28),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3512,(R Z7469 u16 16),(R u65 Z30 65)⟩,⟨(R Z1046 u53 53),Z4654,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1763,Z5571,Z1763,Z1763⟩,⟨(R u108 Z2497 108),(R Z6798 u68 68),(R u108 Z2497 108),(R u108 Z2497 108)⟩⟩,⟨⟨(R u7 Z308 7),Z3737,(R Z7742 u28 28),(R u7 Z308 7)⟩,⟨Z1193,(R (R (R Z5075 u26 26) u84 84) u90 90),Z1193,Z1193⟩,⟨Z1959,Z5830,Z1959,Z1959⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6931,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z518 u43 43),Z3955,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R Z1469 u30 30),Z5237,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z6302 u16 16),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7096,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z802,(R (R Z4283 u26 26) u90 90),Z802,Z802⟩,⟨Z1633,(R (R Z5376 u26 26) u90 90),Z1633,Z1633⟩,⟨(R Z2345 u125 125),Z6634,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨(R u126 Z3303 126),Z7265,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3575,(R Z7526 u28 28),(R u65 Z66 65)⟩,⟨Z1088,(R (R Z4784 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1814,Z5631,Z1814,Z1814⟩,⟨Z2560,(R (R Z6840 u28 28) u68 68),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z330 71),Z3778,Z7834,(R u71 Z330 71)⟩,⟨Z1235,(R Z5101 u84 84),Z1235,Z1235⟩,⟨(R u7 Z1992 7),(R Z6010 u68 68),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6963,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨Z575,(R (R (R Z4126 u26 26) u84 84) u90 90),Z575,Z575⟩,⟨(R Z1497 u125 125),Z5302,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u108 (R u107 Z2216 107) 108),(R Z6362 u28 28),(R u108 (R u107 Z2216 107) 108),(R u108 (R u107 Z2216 107) 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7129 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4312 u26 26) u90 90),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1654,(R (R Z5410 u26 26) u90 90),Z1654,Z1654⟩,⟨(R u126 Z2382 126),(R Z6723 u68 68),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3341,Z7308,Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z158,Z3632,(R Z7591 u28 28),Z158⟩,⟨Z1116,Z4812,Z1116,Z1116⟩,⟨(R u116 (R u108 Z1858 108) 116),Z5681,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R Z2634 u52 52),(R Z6875 u68 68),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u71 Z370 71),Z3837,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R Z5141 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2030,Z6082,Z2030,Z2030⟩,⟨(R u120 Z2913 120),Z7016,(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4166 u84 84),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1569,(R (R Z5332 u26 26) u90 90),Z1569,Z1569⟩,⟨(R u108 (R u107 Z2269 107) 108),Z6430,(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,⟨(R u62 Z3182 62),Z7164,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z4380,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u65 Z1700 65),Z5447,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u107 Z2428 107),(R Z6750 u68 68),(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3388,(R Z7400 u16 16),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3458,(R (R Z7446 u16 16) u28 28),(R u1 Z17 1)⟩,⟨(R Z967 u84 84),Z4566,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1746,Z5509,Z1746,Z1746⟩,⟨(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R Z6782 u16 16) u68 68),(R (R (R Z2479 u16 16) u44 44) u64 64),(R (R (R Z2479 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z285,Z3690,Z7705,Z285⟩,⟨(R u71 Z1163 71),Z4877,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1936,Z5746,Z1936,Z1936⟩,⟨(R u116 Z2700 116),Z6906,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3882,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨Z1393,(R (R Z5200 u26 26) u90 90),Z1393,Z1393⟩,⟨(R u120 Z2075 120),Z6202,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u121 Z2949 121),(R Z7079 u16 16),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u71 Z739 71),(R (R Z4260 u26 26) u90 90),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1600,(R (R Z5358 u26 26) u90 90),Z1600,Z1600⟩,⟨Z2319,(R Z6551 u28 28),Z2319,Z2319⟩,⟨Z3257,Z7220,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3521,(R Z7491 u28 28),(R u65 Z34 65)⟩,⟨Z1054,Z4688,Z1054,Z1054⟩,⟨Z1771,Z5590,Z1771,Z1771⟩,⟨Z2504,(R (R Z6808 u28 28) u68 68),Z2504,Z2504⟩⟩,⟨⟨(R u7 Z317 7),Z3754,(R Z7748 u28 28),(R u7 Z317 7)⟩,⟨(R Z1205 u56 56),(R (R (R Z5080 u26 26) u84 84) u90 90),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z1968,(R Z5962 u68 68),Z1968,Z1968⟩,⟨(R u62 Z2790 62),(R Z6935 u16 16),(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u107 Z523 107),Z3990,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1474,Z5250,Z1474,Z1474⟩,⟨Z2136,(R (R Z6311 u16 16) u28 28),Z2136,Z2136⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7101,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z806 u78 78),(R (R Z4287 u26 26) u90 90),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1638,(R (R Z5390 u26 26) u90 90),Z1638,Z1638⟩,⟨(R u62 Z2351 62),Z6670,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3317,Z7275,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z7547,(R u65 Z70 65)⟩,⟨(R Z1098 u30 30),(R (R Z4788 u26 26) u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1825,Z5653,Z1825,Z1825⟩,⟨(R Z2582 u52 52),(R (R Z6845 u28 28) u68 68),(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨Z334,Z3784,Z334,Z334⟩,⟨(R u121 Z1274 121),(R Z5113 u84 84),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u7 Z1997 7),Z6030,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u120 Z2860 120),(R Z6972 u28 28),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z584,(R Z4131 u84 84),Z584,Z584⟩,⟨(R u126 Z1535 126),(R (R Z5316 u26 26) u90 90),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u108 (R u107 Z2221 107) 108),Z6378,(R u108 (R u107 Z2221 107) 108),(R u108 (R u107 Z2221 107) 108)⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z7134 u28 28),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u65 Z853 65),Z4328,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1658,Z5420,Z1658,Z1658⟩,⟨(R Z2396 u78 78),(R (R Z6733 u16 16) u68 68),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3355,(R Z7322 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z162,Z3642,Z7597,Z162⟩,⟨(R Z1126 u118 118),Z4818,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z1894 u53 53),Z5688,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u116 Z2642 116),(R Z6886 u16 16),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3860,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5149 u84 84),Z1372,Z1372⟩,⟨Z2048,Z6114,Z2048,Z2048⟩,⟨(R u120 (R u116 Z2923 116) 120),(R Z7043 u28 28),(R u120 (R u116 Z2923 116) 120),(R u120 (R u116 Z2923 116) 120)⟩⟩,⟨⟨Z651,(R Z4186 u84 84),Z651,Z651⟩,⟨Z1580,(R (R Z5338 u26 26) u90 90),Z1580,Z1580⟩,⟨(R u108 (R u107 Z2273 107) 108),Z6490,(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,⟨(R u126 Z3202 126),(R Z7178 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z4440,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1706,Z5454,Z1706,Z1706⟩,⟨(R u107 Z2433 107),(R Z6756 u68 68),(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3425,(R Z7404 u16 16),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3491,(R Z7453 u16 16),(R u65 Z21 65)⟩,⟨Z973,Z4584,Z973,Z973⟩,⟨Z1755,Z5515,Z1755,Z1755⟩,⟨(R u108 Z2485 108),(R (R Z6786 u16 16) u68 68),(R u108 Z2485 108),(R u108 Z2485 108)⟩⟩,⟨⟨(R Z294 u78 78),Z3707,Z7715,(R Z294 u78 78)⟩,⟨(R u71 Z1171 71),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z1948,Z5767,Z1948,Z1948⟩,⟨(R u120 (R u116 Z2709 116) 120),Z6912,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z3895,(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R (R Z1441 u84 84) u90 90),(R (R Z5206 u26 26) u90 90),(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,⟨(R u57 Z2089 57),Z6230,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2955 121),Z7084,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4266 u26 26) u90 90),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1604,(R (R Z5365 u26 26) u90 90),Z1604,Z1604⟩,⟨Z2325,Z6574,Z2325,Z2325⟩,⟨(R Z3261 u125 125),(R Z7248 u28 28),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z7503,(R u1 Z38 1)⟩,⟨(R u117 Z1064 117),Z4732,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1790 u43 43),Z5598,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6815 u68 68),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3758,(R Z7754 u28 28),(R u71 Z321 71)⟩,⟨Z1210,(R (R (R Z5086 u26 26) u84 84) u90 90),Z1210,Z1210⟩,⟨(R Z1975 u118 118),(R Z5974 u68 68),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2842,(R Z6939 u16 16),Z2842,Z2842⟩⟩,⟨⟨(R u107 Z538 107),Z4010,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1479,Z5258,Z1479,Z1479⟩,⟨Z2161,(R Z6322 u16 16),Z2161,Z2161⟩,⟨(R u57 Z3022 57),(R Z7108 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z810 u78 78),(R (R Z4293 u26 26) u90 90),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1643,(R (R Z5396 u26 26) u90 90),Z1643,Z1643⟩,⟨(R u62 Z2360 62),(R Z6713 u68 68),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3322,(R Z7295 u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3612,(R Z7568 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1103,(R (R Z4793 u26 26) u90 90),Z1103,Z1103⟩,⟨(R (R Z1844 u44 44) u52 52),Z5658,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2589 116),(R Z6853 u68 68),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3818,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1280 121),(R Z5126 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u71 Z2013 71),Z6046,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u117 Z2865 117),Z6984,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R Z593 u68 68),(R Z4142 u84 84),(R Z593 u68 68),(R Z593 u68 68)⟩,⟨Z1554,(R (R Z5321 u26 26) u90 90),Z1554,Z1554⟩,⟨(R u108 (R u107 Z2225 107) 108),Z6398,(R u108 (R u107 Z2225 107) 108),(R u108 (R u107 Z2225 107) 108)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),Z7146,(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩⟩,⟨⟨Z864,Z4344,Z864,Z864⟩,⟨(R u1 Z1672 1),Z5429,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2405,(R (R Z6738 u28 28) u68 68),Z2405,Z2405⟩,⟨Z3373,(R Z7343 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z194,Z3649,Z7612,Z194⟩,⟨(R u7 Z1132 7),Z4837,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u117 Z1900 117),Z5701,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u116 Z2647 116),Z6890,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3864,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R Z5166 u84 84),Z1376,Z1376⟩,⟨(R Z2055 u56 56),Z6134,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2937 57),(R Z7053 u16 16),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R (R (R u14 Z676 14) u16 16) u30 30),(R (R Z4192 u26 26) u90 90),(R (R (R u14 Z676 14) u16 16) u30 30),(R (R (R u14 Z676 14) u16 16) u30 30)⟩,⟨Z1584,(R (R Z5342 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u108 (R u107 Z2277 107) 108),Z6502,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,⟨(R u126 Z3209 126),(R (R Z7192 u16 16) u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z924,Z4484,Z924,Z924⟩,⟨Z1720,Z5466,Z1720,Z1720⟩,⟨(R u107 Z2438 107),(R (R Z6764 u16 16) u68 68),(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3434,(R Z7412 u16 16),Z3434,Z3434⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3446,(R Z7427 u16 16),(R u1 Z6 1)⟩,⟨Z940,Z4528,Z940,Z940⟩,⟨Z1732,Z5487,Z1732,Z1732⟩,⟨(R u107 Z2444 107),(R Z6772 u68 68),(R u107 Z2444 107),(R u107 Z2444 107)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3665,(R Z7645 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1143 7),Z4847,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u117 Z1914 117),Z5730,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2656,Z6895,Z2656,Z2656⟩⟩,⟨⟨(R u65 Z428 65),Z3875,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1385,(R Z5192 u84 84),Z1385,Z1385⟩,⟨Z2067,Z6151,Z2067,Z2067⟩,⟨(R u57 Z2942 57),(R Z7071 u16 16),(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4232,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1590,(R (R Z5350 u26 26) u90 90),Z1590,Z1590⟩,⟨(R u108 Z2286 108),Z6530,(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨(R Z3232 u64 64),(R Z7199 u16 16),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3505,(R Z7463 u16 16),(R u65 Z27 65)⟩,⟨(R (R Z996 u28 28) u52 52),Z4644,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1760,Z5550,Z1760,Z1760⟩,⟨(R u108 Z2491 108),(R Z6794 u68 68),(R u108 Z2491 108),(R u108 Z2491 108)⟩⟩,⟨⟨(R u7 Z302 7),Z3715,(R Z7738 u28 28),(R u7 Z302 7)⟩,⟨Z1182,(R Z5072 u84 84),Z1182,Z1182⟩,⟨Z1954,Z5818,Z1954,Z1954⟩,⟨(R u117 Z2764 117),(R Z6922 u28 28),(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨Z514,Z3931,Z514,Z514⟩,⟨(R (R Z1446 u84 84) u90 90),Z5216,(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨(R u121 Z2117 121),Z6270,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2963 121),Z7090,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z791,(R (R Z4275 u26 26) u90 90),Z791,Z791⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R Z5372 u26 26) u90 90),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨Z2339,Z6610,Z2339,Z2339⟩,⟨(R u126 Z3294 126),(R Z7254 u28 28),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3550,(R Z7522 u28 28),(R u1 Z43 1)⟩,⟨Z1079,Z4773,Z1079,Z1079⟩,⟨(R u107 Z1802 107),Z5610,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨(R u121 Z2548 121),(R Z6832 u68 68),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z327 71),Z3764,Z7818,(R u71 Z327 71)⟩,⟨(R u120 Z1224 120),(R Z5096 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u7 Z1986 7),(R Z5998 u68 68),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u120 (R u117 Z2852 117) 120),Z6950,(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R (R (R Z571 u16 16) u28 28) u44 44),Z4042,(R (R (R Z571 u16 16) u28 28) u44 44),(R (R (R Z571 u16 16) u28 28) u44 44)⟩,⟨Z1490,Z5291,Z1490,Z1490⟩,⟨(R u108 Z2175 108),Z6350,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7121,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z833,(R (R Z4308 u26 26) u90 90),Z833,Z833⟩,⟨Z1651,(R (R Z5403 u26 26) u90 90),Z1651,Z1651⟩,⟨(R u62 (R u14 Z2368 14) 62),(R Z6719 u68 68),(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨Z3333,(R Z7302 u16 16),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3618,(R Z7588 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1110,Z4800,Z1110,Z1110⟩,⟨(R u116 Z1850 116),Z5666,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2629,(R Z6864 u68 68),Z2629,Z2629⟩⟩,⟨⟨(R u71 Z364 71),Z3830,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1359,(R Z5136 u84 84),Z1359,Z1359⟩,⟨(R u71 Z2022 71),Z6070,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u120 (R u116 Z2910 116) 120),(R Z6995 u28 28),(R u120 (R u116 Z2910 116) 120),(R u120 (R u116 Z2910 116) 120)⟩⟩,⟨⟨Z638,(R Z4158 u84 84),Z638,Z638⟩,⟨Z1563,(R (R Z5328 u26 26) u90 90),Z1563,Z1563⟩,⟨(R u107 Z2234 107),Z6418,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7155,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z897,Z4368,Z897,Z897⟩,⟨(R u65 Z1694 65),Z5441,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2423 u43 43),(R Z6745 u68 68),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3384,(R Z7357 u28 28),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3452,(R Z7439 u16 16),(R u1 Z14 1)⟩,⟨Z961,Z4548,Z961,Z961⟩,⟨Z1739,Z5498,Z1739,Z1739⟩,⟨(R (R Z2475 u44 44) u64 64),(R (R Z6779 u16 16) u68 68),(R (R Z2475 u44 44) u64 64),(R (R Z2475 u44 44) u64 64)⟩⟩,⟨⟨Z247,Z3675,(R Z7690 u28 28),Z247⟩,⟨(R u7 Z1149 7),Z4858,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1928,Z5738,Z1928,Z1928⟩,⟨(R u120 (R u116 Z2693 116) 120),(R Z6902 u16 16),(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,⟨Z1390,(R (R Z5196 u26 26) u90 90),Z1390,Z1390⟩,⟨(R u120 Z2072 120),Z6182,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2946 57),(R Z7075 u16 16),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z725 7),(R (R Z4256 u26 26) u90 90),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1595,(R (R Z5355 u26 26) u90 90),Z1595,Z1595⟩,⟨Z2310,(R Z6538 u28 28),Z2310,Z2310⟩,⟨Z3254,Z7208,Z3254,Z3254⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3515,(R Z7471 u16 16),(R u65 Z31 65)⟩,⟨(R Z1049 u53 53),Z4666,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1764,Z5576,Z1764,Z1764⟩,⟨(R u108 Z2498 108),(R Z6799 u68 68),(R u108 Z2498 108),(R u108 Z2498 108)⟩⟩,⟨⟨(R u7 Z314 7),Z3739,(R Z7743 u28 28),(R u7 Z314 7)⟩,⟨Z1194,(R (R (R Z5076 u26 26) u84 84) u90 90),Z1194,Z1194⟩,⟨Z1961,Z5837,Z1961,Z1961⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6932 u16 16),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z519 u43 43),(R Z3978 u84 84),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1470 u30 30),Z5239,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z6306 u16 16),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7097 u28 28),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z803,(R (R Z4284 u26 26) u90 90),Z803,Z803⟩,⟨Z1634,(R (R Z5377 u26 26) u90 90),Z1634,Z1634⟩,⟨(R Z2346 u125 125),Z6642,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨(R u126 (R u120 Z3304 120) 126),Z7266,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3579,(R Z7530 u28 28),(R u65 Z67 65)⟩,⟨Z1092,(R (R Z4785 u26 26) u90 90),Z1092,Z1092⟩,⟨Z1818,Z5637,Z1818,Z1818⟩,⟨Z2566,(R (R Z6841 u28 28) u68 68),Z2566,Z2566⟩⟩,⟨⟨(R u71 Z331 71),Z3780,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z5102 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u7 Z1993 7),(R Z6018 u68 68),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u120 Z2856 120),Z6964,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨Z578,(R (R (R Z4127 u26 26) u84 84) u90 90),Z578,Z578⟩,⟨(R Z1498 u125 125),(R (R Z5313 u26 26) u90 90),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u108 (R u107 Z2217 107) 108),Z6366,(R u108 (R u107 Z2217 107) 108),(R u108 (R u107 Z2217 107) 108)⟩,⟨(R u121 Z3057 121),(R Z7130 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u65 Z847 65),Z4316,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1655,(R (R Z5411 u26 26) u90 90),Z1655,Z1655⟩,⟨(R u126 Z2386 126),(R Z6725 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3351,Z7309,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,Z3633,(R Z7592 u28 28),Z159⟩,⟨Z1119,Z4813,Z1119,Z1119⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5682,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R Z2635 u52 52),(R Z6882 u68 68),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R Z386 u68 68),Z3854,(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1368,(R Z5142 u84 84),Z1368,Z1368⟩,⟨Z2031,Z6098,Z2031,Z2031⟩,⟨(R u120 Z2914 120),Z7026,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4170 u84 84),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1571,(R (R Z5333 u26 26) u90 90),Z1571,Z1571⟩,⟨(R u108 (R u107 Z2270 107) 108),Z6438,(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,⟨(R u62 Z3191 62),Z7166,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z913 u84 84),Z4399,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u65 Z1701 65),Z5449,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2429,(R Z6751 u68 68),Z2429,Z2429⟩,⟨Z3390,(R (R Z7401 u16 16) u28 28),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3477,(R (R Z7447 u16 16) u28 28),(R u1 Z18 1)⟩,⟨(R Z968 u84 84),Z4567,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1749,Z5511,Z1749,Z1749⟩,⟨(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z6783 u16 16) u28 28) u68 68),(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R (R Z2480 u16 16) u44 44) u64 64)⟩⟩,⟨⟨Z286,Z3691,Z7706,Z286⟩,⟨(R u71 Z1165 71),Z4887,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1937,Z5752,Z1937,Z1937⟩,⟨(R u120 (R u116 Z2703 116) 120),Z6909,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R Z488 u78 78),Z3883,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1426,(R (R Z5201 u26 26) u90 90),Z1426,Z1426⟩,⟨(R u120 Z2076 120),Z6206,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u121 Z2951 121),(R Z7081 u16 16),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4263 u26 26) u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1601,(R (R Z5361 u26 26) u90 90),Z1601,Z1601⟩,⟨Z2320,(R Z6558 u28 28),Z2320,Z2320⟩,⟨(R Z3258 u125 125),Z7227,(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩⟩,⟨⟨⟨Z35,Z3524,Z7494,Z35⟩,⟨(R u117 Z1056 117),Z4691,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R Z1787 u43 43),Z5593,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2507,(R Z6810 u68 68),Z2507,Z2507⟩⟩,⟨⟨(R u71 Z318 71),Z3755,(R Z7749 u28 28),(R u71 Z318 71)⟩,⟨(R Z1206 u56 56),(R (R (R Z5081 u26 26) u84 84) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z1971 u118 118),(R (R Z5969 u16 16) u68 68),(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u62 Z2792 62),(R (R Z6936 u16 16) u28 28),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z525,Z3992,Z525,Z525⟩,⟨Z1475,Z5251,Z1475,Z1475⟩,⟨Z2145,(R Z6313 u16 16),Z2145,Z2145⟩,⟨Z3018,Z7102,Z3018,Z3018⟩⟩,⟨⟨(R Z807 u78 78),(R (R Z4288 u26 26) u90 90),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1640,(R (R Z5391 u26 26) u90 90),Z1640,Z1640⟩,⟨(R u62 Z2354 62),Z6678,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3318,Z7278,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3596,Z7549,(R u65 Z71 65)⟩,⟨(R Z1100 u30 30),(R (R Z4789 u26 26) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z1831,Z5655,Z1831,Z1831⟩,⟨(R Z2584 u52 52),(R (R Z6847 u28 28) u68 68),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u7 Z335 7),Z3789,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),(R Z5114 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u71 Z2007 71),Z6031,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u117 Z2862 117),Z6976,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4132 u84 84),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u126 Z1541 126),(R (R Z5317 u26 26) u90 90),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 (R u107 Z2222 107) 108),Z6382,(R u108 (R u107 Z2222 107) 108),(R u108 (R u107 Z2222 107) 108)⟩,⟨Z3071,(R Z7136 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u65 Z854 65),Z4332,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1659,Z5421,Z1659,Z1659⟩,⟨Z2401,(R Z6734 u68 68),Z2401,Z2401⟩,⟨Z3357,Z7332,Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z163,Z3644,Z7598,Z163⟩,⟨(R Z1127 u118 118),Z4821,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R Z1895 u53 53),Z5692,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨(R u116 Z2643 116),Z6887,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u1 Z401 1),Z3861,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1373,(R Z5150 u84 84),Z1373,Z1373⟩,⟨Z2052,Z6118,Z2052,Z2052⟩,⟨(R u120 Z2924 120),Z7045,(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨(R u14 Z657 14),(R Z4187 u84 84),(R u14 Z657 14),(R u14 Z657 14)⟩,⟨Z1581,(R (R Z5339 u26 26) u90 90),Z1581,Z1581⟩,⟨(R u108 (R u107 Z2274 107) 108),(R Z6493 u28 28),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,⟨(R u126 Z3203 126),(R Z7188 u16 16),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z917,Z4442,Z917,Z917⟩,⟨Z1712,Z5458,Z1712,Z1712⟩,⟨(R u107 Z2434 107),(R Z6757 u68 68),(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3427,(R Z7406 u16 16),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3498,(R Z7454 u16 16),(R u65 Z22 65)⟩,⟨Z976,Z4588,Z976,Z976⟩,⟨Z1756,Z5519,Z1756,Z1756⟩,⟨(R u108 Z2486 108),(R (R Z6787 u16 16) u68 68),(R u108 Z2486 108),(R u108 Z2486 108)⟩⟩,⟨⟨(R Z295 u78 78),Z3708,(R Z7733 u28 28),(R Z295 u78 78)⟩,⟨(R u71 Z1172 71),(R Z5059 u84 84),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z1949,Z5768,Z1949,Z1949⟩,⟨(R u116 (R Z2716 u84 84) 116),Z6918,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z3903 u84 84),(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5207 u26 26) u90 90),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u57 Z2091 57),(R Z6234 u16 16),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u121 Z2956 121),(R Z7085 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z748 71),(R (R Z4267 u26 26) u90 90),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1605,(R (R Z5366 u26 26) u90 90),Z1605,Z1605⟩,⟨Z2326,Z6582,Z2326,Z2326⟩,⟨(R Z3263 u125 125),(R Z7249 u28 28),(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3534,(R Z7512 u28 28),(R u1 Z39 1)⟩,⟨(R u117 Z1067 117),(R (R (R Z4752 u26 26) u84 84) u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1791 u43 43),Z5602,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u121 Z2541 121),(R Z6818 u68 68),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u71 Z322 71),Z3759,(R Z7760 u28 28),(R u71 Z322 71)⟩,⟨(R u120 Z1212 120),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z1976 u118 118),(R Z5978 u68 68),(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨Z2843,(R Z6940 u16 16),Z2843,Z2843⟩⟩,⟨⟨Z540,Z4018,Z540,Z540⟩,⟨Z1481,Z5266,Z1481,Z1481⟩,⟨(R Z2162 u44 44),(R Z6326 u16 16),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u57 Z3029 57),Z7110,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z811,(R (R Z4294 u26 26) u90 90),Z811,Z811⟩,⟨Z1644,(R (R Z5397 u26 26) u90 90),Z1644,Z1644⟩,⟨(R u62 Z2362 62),(R Z6715 u68 68),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3323,(R (R Z7297 u16 16) u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3613,(R Z7578 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1104,(R (R Z4794 u26 26) u90 90),Z1104,Z1104⟩,⟨Z1845,Z5661,Z1845,Z1845⟩,⟨(R u116 Z2590 116),(R Z6857 u68 68),(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3821,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1282 u90 90),(R Z5127 u84 84),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u71 Z2016 71),Z6050,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u117 Z2866 117),Z6987,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨Z599,(R Z4146 u84 84),Z599,Z599⟩,⟨Z1557,(R (R Z5322 u26 26) u90 90),Z1557,Z1557⟩,⟨(R u107 Z2226 107),Z6406,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),Z7147,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64)⟩⟩,⟨⟨Z865,Z4347,Z865,Z865⟩,⟨(R u1 Z1674 1),Z5431,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2409,(R Z6740 u68 68),Z2409,Z2409⟩,⟨Z3375,(R Z7353 u28 28),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3651,Z7613,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1135 7),Z4838,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1902,Z5707,Z1902,Z1902⟩,⟨(R u116 Z2648 116),(R Z6891 u28 28),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u65 Z421 65),Z3866,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1378,(R Z5171 u84 84),Z1378,Z1378⟩,⟨Z2058,Z6138,Z2058,Z2058⟩,⟨(R u57 Z2938 57),Z7061,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R (R u14 Z677 14) u30 30),Z4196,(R (R u14 Z677 14) u30 30),(R (R u14 Z677 14) u30 30)⟩,⟨Z1585,(R (R Z5344 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u108 (R u107 Z2278 107) 108),Z6506,(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7193 u16 16),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨Z926,Z4490,Z926,Z926⟩,⟨Z1723,Z5468,Z1723,Z1723⟩,⟨(R u107 Z2439 107),(R Z6765 u68 68),(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3437,(R (R Z7413 u16 16) u28 28),Z3437,Z3437⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3447,(R (R Z7434 u16 16) u28 28),(R u1 Z7 1)⟩,⟨Z941,Z4530,Z941,Z941⟩,⟨Z1734,Z5492,Z1734,Z1734⟩,⟨(R u107 Z2446 107),(R Z6773 u68 68),(R u107 Z2446 107),(R u107 Z2446 107)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3668,(R Z7647 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1145 7),Z4848,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1919,Z5731,Z1919,Z1919⟩,⟨Z2658,Z6896,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z430 65),Z3876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1386,(R (R Z5193 u26 26) u90 90),Z1386,Z1386⟩,⟨(R u120 Z2068 120),Z6166,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2943 57),(R (R Z7072 u16 16) u28 28),(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4248,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1591,(R (R Z5351 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u108 Z2287 108),(R Z6533 u28 28),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R Z3233 u64 64),Z7203,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3506,(R Z7465 u16 16),(R u65 Z28 65)⟩,⟨Z1023,Z4648,Z1023,Z1023⟩,⟨Z1761,Z5559,Z1761,Z1761⟩,⟨(R u108 Z2493 108),(R Z6795 u68 68),(R u108 Z2493 108),(R u108 Z2493 108)⟩⟩,⟨⟨(R u7 Z304 7),Z3733,(R Z7740 u28 28),(R u7 Z304 7)⟩,⟨Z1183,(R (R (R Z5073 u26 26) u84 84) u90 90),Z1183,Z1183⟩,⟨Z1955,Z5821,Z1955,Z1955⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z6925,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R Z515 u43 43),Z3935,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1447,Z5223,Z1447,Z1447⟩,⟨(R u121 Z2119 121),(R Z6294 u16 16),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7092,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z794,(R (R Z4276 u26 26) u90 90),Z794,Z794⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5374 u26 26) u90 90),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R Z2342 u125 125),Z6618,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7256 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3572,(R Z7524 u28 28),(R u1 Z44 1)⟩,⟨Z1082,Z4778,Z1082,Z1082⟩,⟨(R u107 Z1805 107),Z5616,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6834 u68 68),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u71 Z328 71),Z3775,Z7820,(R u71 Z328 71)⟩,⟨(R u120 Z1228 120),(R Z5097 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u7 Z1987 7),(R Z6002 u68 68),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6951,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R (R (R Z572 u16 16) u28 28) u44 44),Z4046,(R (R (R Z572 u16 16) u28 28) u44 44),(R (R (R Z572 u16 16) u28 28) u44 44)⟩,⟨(R Z1495 u125 125),Z5296,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u108 Z2177 108),Z6354,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u121 Z3048 121),Z7123,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4310 u26 26) u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1652,(R (R Z5406 u26 26) u90 90),Z1652,Z1652⟩,⟨(R u126 Z2377 126),(R Z6720 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3337,(R Z7304 u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3619,(R Z7589 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1113,Z4801,Z1113,Z1113⟩,⟨(R u116 (R u108 Z1852 108) 116),Z5670,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨Z2632,(R Z6866 u68 68),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z368 71),Z3833,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1363 u28 28),(R Z5138 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u71 Z2023 71),Z6074,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6996 u28 28),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨Z641,(R Z4160 u84 84),Z641,Z641⟩,⟨Z1566,(R (R Z5329 u26 26) u90 90),Z1566,Z1566⟩,⟨(R u107 Z2235 107),Z6422,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7157,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z909,Z4378,Z909,Z909⟩,⟨(R u65 Z1695 65),Z5443,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2426 u43 43),(R Z6747 u68 68),(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3385,(R Z7398 u16 16),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3454,(R (R Z7444 u16 16) u28 28),(R u1 Z15 1)⟩,⟨(R Z964 u84 84),Z4560,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1743,Z5502,Z1743,Z1743⟩,⟨(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R Z6780 u16 16) u68 68),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R (R Z2477 u16 16) u44 44) u64 64)⟩⟩,⟨⟨(R u14 Z267 14),Z3677,(R Z7692 u28 28),(R u14 Z267 14)⟩,⟨(R u71 Z1158 71),Z4860,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1930,Z5741,Z1930,Z1930⟩,⟨(R u120 (R u116 Z2697 116) 120),Z6903,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u14 Z447 14),Z3880,(R u14 Z447 14),(R u14 Z447 14)⟩,⟨Z1391,(R (R Z5197 u26 26) u90 90),Z1391,Z1391⟩,⟨(R u120 Z2073 120),Z6190,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2947 57),(R Z7076 u16 16),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z733 71),(R (R Z4258 u26 26) u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1597,(R (R Z5356 u26 26) u90 90),Z1597,Z1597⟩,⟨Z2316,(R Z6542 u28 28),Z2316,Z2316⟩,⟨Z3255,Z7212,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3517,(R Z7474 u16 16),(R u65 Z32 65)⟩,⟨Z1051,Z4667,Z1051,Z1051⟩,⟨Z1765,Z5586,Z1765,Z1765⟩,⟨(R u108 Z2499 108),(R Z6801 u68 68),(R u108 Z2499 108),(R u108 Z2499 108)⟩⟩,⟨⟨(R u7 Z315 7),Z3741,(R Z7745 u28 28),(R u7 Z315 7)⟩,⟨Z1199,(R (R (R Z5077 u26 26) u84 84) u90 90),Z1199,Z1199⟩,⟨Z1963,Z5845,Z1963,Z1963⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z6933 u16 16),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨Z520,(R (R Z3986 u26 26) u90 90),Z520,Z520⟩,⟨(R Z1471 u30 30),Z5246,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u121 Z2126 121),(R (R Z6309 u16 16) u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7099,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z804,(R (R Z4285 u26 26) u90 90),Z804,Z804⟩,⟨Z1635,(R (R Z5380 u26 26) u90 90),Z1635,Z1635⟩,⟨(R Z2347 u125 125),Z6650,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7267,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z7539,(R u65 Z68 65)⟩,⟨Z1095,(R (R Z4786 u26 26) u90 90),Z1095,Z1095⟩,⟨Z1819,Z5642,Z1819,Z1819⟩,⟨Z2579,(R (R Z6842 u28 28) u68 68),Z2579,Z2579⟩⟩,⟨⟨(R u71 Z332 71),Z3782,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1253 57),(R Z5105 u84 84),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u7 Z1995 7),(R Z6026 u68 68),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u120 Z2858 120),Z6965,(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u108 Z579 108),(R (R (R Z4128 u26 26) u84 84) u90 90),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1499 u125 125),(R (R Z5314 u26 26) u90 90),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u108 (R u107 Z2219 107) 108),Z6370,(R u108 (R u107 Z2219 107) 108),(R u108 (R u107 Z2219 107) 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z7131 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4320,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1656,(R (R Z5417 u26 26) u90 90),Z1656,Z1656⟩,⟨(R u126 Z2388 126),(R Z6726 u68 68),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3352,(R Z7310 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,Z3635,(R Z7594 u28 28),Z160⟩,⟨(R Z1124 u118 118),Z4814,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1871,Z5685,Z1871,Z1871⟩,⟨(R Z2637 u52 52),Z6884,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z387,Z3858,Z387,Z387⟩,⟨Z1369,(R Z5146 u84 84),Z1369,Z1369⟩,⟨Z2035,(R Z6110 u16 16),Z2035,Z2035⟩,⟨(R u120 (R u116 Z2921 116) 120),(R Z7038 u16 16),(R u120 (R u116 Z2921 116) 120),(R u120 (R u116 Z2921 116) 120)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4172 u84 84),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z1574,(R (R Z5334 u26 26) u90 90),Z1574,Z1574⟩,⟨(R u108 (R u107 Z2271 107) 108),Z6446,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7173 u16 16),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z4400,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u65 Z1703 65),Z5452,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2430,(R Z6753 u68 68),Z2430,Z2430⟩,⟨Z3422,(R Z7402 u16 16),Z3422,Z3422⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3488,(R (R Z7448 u16 16) u28 28),(R u65 Z19 65)⟩,⟨Z969,Z4568,Z969,Z969⟩,⟨Z1750,Z5513,Z1750,Z1750⟩,⟨(R u108 Z2481 108),(R (R Z6784 u16 16) u68 68),(R u108 Z2481 108),(R u108 Z2481 108)⟩⟩,⟨⟨Z289,Z3694,Z7707,Z289⟩,⟨(R u71 Z1167 71),Z4892,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1943,Z5761,Z1943,Z1943⟩,⟨(R u120 (R u116 Z2704 116) 120),Z6910,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z3885,(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨Z1427,(R (R Z5202 u26 26) u90 90),Z1427,Z1427⟩,⟨Z2078,Z6210,Z2078,Z2078⟩,⟨(R u121 Z2952 121),Z7082,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4264 u26 26) u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1602,(R (R Z5362 u26 26) u90 90),Z1602,Z1602⟩,⟨Z2321,(R Z6566 u28 28),Z2321,Z2321⟩,⟨(R Z3259 u125 125),(R Z7238 u28 28),(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3525,Z7501,(R u1 Z36 1)⟩,⟨(R u117 Z1058 117),Z4692,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1788,Z5596,Z1788,Z1788⟩,⟨(R u57 Z2509 57),(R Z6811 u68 68),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u71 Z319 71),Z3756,(R Z7751 u28 28),(R u71 Z319 71)⟩,⟨(R Z1207 u56 56),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z1973 u118 118),(R (R Z5970 u16 16) u68 68),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R Z2795 u53 53) u56 56),(R Z6937 u16 16),(R (R Z2795 u53 53) u56 56),(R (R Z2795 u53 53) u56 56)⟩⟩,⟨⟨(R u107 Z529 107),Z4002,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1476,Z5252,Z1476,Z1476⟩,⟨(R Z2157 u44 44),(R Z6314 u16 16),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u57 Z3019 57),Z7106,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z808 u78 78),(R (R Z4291 u26 26) u90 90),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1641,(R (R Z5392 u26 26) u90 90),Z1641,Z1641⟩,⟨(R u62 Z2356 62),Z6686,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3319,(R Z7293 u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3610,Z7558,(R Z87 u68 68)⟩,⟨(R Z1101 u30 30),(R (R Z4791 u26 26) u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5656,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2585,(R Z6848 u68 68),Z2585,Z2585⟩⟩,⟨⟨(R u7 Z337 7),Z3792,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R Z5117 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u71 Z2010 71),(R Z6041 u16 16),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u117 Z2863 117),(R Z6982 u28 28),(R u117 Z2863 117),(R u117 Z2863 117)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4134 u84 84),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R (R Z1547 u78 78) u90 90),(R (R Z5319 u26 26) u90 90),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u108 (R u107 Z2223 107) 108),Z6383,(R u108 (R u107 Z2223 107) 108),(R u108 (R u107 Z2223 107) 108)⟩,⟨(R (R (R Z3092 u44 44) u52 52) u64 64),Z7138,(R (R (R Z3092 u44 44) u52 52) u64 64),(R (R (R Z3092 u44 44) u52 52) u64 64)⟩⟩,⟨⟨(R u65 Z856 65),Z4340,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1663 1),Z5424,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2403,(R Z6735 u68 68),Z2403,Z2403⟩,⟨Z3359,(R Z7333 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z164,Z3645,Z7605,Z164⟩,⟨(R Z1128 u118 118),Z4825,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R Z1897 u53 53),Z5696,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u116 Z2645 116),Z6888,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u1 Z402 1),Z3862,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1374,(R Z5151 u84 84),Z1374,Z1374⟩,⟨(R Z2053 u56 56),(R Z6130 u28 28),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z7046,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R (R u14 Z674 14) u16 16),(R (R Z4189 u26 26) u90 90),(R (R u14 Z674 14) u16 16),(R (R u14 Z674 14) u16 16)⟩,⟨Z1582,(R (R Z5340 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u108 (R u107 Z2275 107) 108),(R Z6494 u28 28),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,⟨(R u126 Z3205 126),(R Z7189 u16 16),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z919,Z4468,Z919,Z919⟩,⟨Z1713,Z5462,Z1713,Z1713⟩,⟨Z2435,(R Z6759 u68 68),Z2435,Z2435⟩,⟨Z3428,(R Z7410 u16 16),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3500,(R Z7456 u16 16),(R u65 Z23 65)⟩,⟨Z982,Z4623,Z982,Z982⟩,⟨Z1757,Z5531,Z1757,Z1757⟩,⟨(R u108 Z2487 108),(R (R Z6788 u16 16) u68 68),(R u108 Z2487 108),(R u108 Z2487 108)⟩⟩,⟨⟨Z296,Z3710,(R Z7734 u28 28),Z296⟩,⟨(R u71 Z1174 71),(R Z5062 u84 84),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z1950,Z5772,Z1950,Z1950⟩,⟨(R u117 Z2757 117),Z6919,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨Z493,(R (R Z3911 u26 26) u90 90),Z493,Z493⟩,⟨(R Z1443 u90 90),Z5210,(R Z1443 u90 90),(R Z1443 u90 90)⟩,⟨(R u57 Z2093 57),Z6238,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u121 Z2957 121),Z7086,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4271 u26 26) u90 90),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1606,(R (R Z5367 u26 26) u90 90),Z1606,Z1606⟩,⟨Z2330,Z6598,Z2330,Z2330⟩,⟨(R u126 Z3291 126),(R Z7250 u28 28),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3545,Z7513,(R u1 Z40 1)⟩,⟨Z1070,(R Z4756 u84 84),Z1070,Z1070⟩,⟨(R u107 Z1793 107),Z5606,(R u107 Z1793 107),(R u107 Z1793 107)⟩,⟨(R u121 Z2542 121),(R (R Z6819 u28 28) u68 68),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z324 71),Z3760,(R Z7762 u28 28),(R u71 Z324 71)⟩,⟨(R u120 Z1217 120),(R Z5088 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z1977,(R Z5986 u68 68),Z1977,Z1977⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z6941 u16 16),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨Z546,Z4022,Z546,Z546⟩,⟨Z1484,Z5267,Z1484,Z1484⟩,⟨(R u108 Z2164 108),(R Z6330 u16 16),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u57 Z3031 57),Z7111,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4295 u26 26) u90 90),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1646,(R (R Z5398 u26 26) u90 90),Z1646,Z1646⟩,⟨(R u62 (R u14 Z2364 14) 62),(R (R Z6716 u16 16) u68 68),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨Z3326,(R Z7298 u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3614,Z7580,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1105,(R (R Z4797 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u108 Z1846 108),Z5662,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2602 116),(R Z6858 u68 68),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3823,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1341,(R Z5128 u84 84),Z1341,Z1341⟩,⟨(R u71 Z2018 71),Z6058,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2868,(R Z6992 u28 28),Z2868,Z2868⟩⟩,⟨⟨(R u14 Z605 14),(R Z4148 u84 84),(R u14 Z605 14),(R u14 Z605 14)⟩,⟨Z1558,(R (R Z5325 u26 26) u90 90),Z1558,Z1558⟩,⟨(R u107 Z2230 107),(R Z6410 u28 28),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z7151,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z877,Z4348,Z877,Z877⟩,⟨(R u1 Z1675 1),Z5433,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2411,(R Z6741 u68 68),Z2411,Z2411⟩,⟨Z3378,(R Z7354 u28 28),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3656,Z7615,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1137 7),Z4841,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u117 Z1903 117),Z5710,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u116 Z2649 116),Z6892,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u65 Z422 65),Z3868,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1379,(R Z5176 u84 84),Z1379,Z1379⟩,⟨(R u120 Z2059 120),Z6142,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2939 57),(R Z7068 u16 16),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R (R u14 Z678 14) u16 16) u30 30),Z4200,(R (R (R u14 Z678 14) u16 16) u30 30),(R (R (R u14 Z678 14) u16 16) u30 30)⟩,⟨Z1586,(R (R Z5345 u26 26) u90 90),Z1586,Z1586⟩,⟨(R u108 Z2279 108),Z6510,(R u108 Z2279 108),(R u108 Z2279 108)⟩,⟨Z3211,(R Z7194 u16 16),Z3211,Z3211⟩⟩,⟨⟨Z932,Z4514,Z932,Z932⟩,⟨Z1724,Z5472,Z1724,Z1724⟩,⟨(R u107 Z2440 107),(R Z6767 u68 68),(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3439,(R Z7415 u16 16),Z3439,Z3439⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43297 ok43297)
