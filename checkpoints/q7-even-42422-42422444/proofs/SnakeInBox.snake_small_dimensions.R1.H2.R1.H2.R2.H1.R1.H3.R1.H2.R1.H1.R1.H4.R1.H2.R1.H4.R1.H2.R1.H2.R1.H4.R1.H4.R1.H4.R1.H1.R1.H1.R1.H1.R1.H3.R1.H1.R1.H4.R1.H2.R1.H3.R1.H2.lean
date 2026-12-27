import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1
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
private def s24723 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981884783385329718) (lf 90117) (lf 90117)) (node (lf 15771984035) (lf 1053958872580833364) (lf 15771984035) (lf 15771984035)) (node (lf 53332287348761) (lf 1103509463195516966) (lf 53332287348761) (lf 53332287348761)) (node (lf 1728691) (lf 1044953867785797712) (lf 1728691) (lf 1728691))) (node (node (lf 1206973497100812292) (lf 1080983766396960858) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638307680279) (lf 9150620988537844842550) (lf 34638307680279) (lf 34638307680279)) (node (lf 1585320401457315920) (lf 747678907372978196) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178765)) (node (node (lf 116558232961156) (lf 116553870278680) (lf 116558232961156) (lf 116558232961156)) (node (lf 5033730115) (lf 1053965465221333064) (lf 5033730115) (lf 5033730115)) (node (lf 9076843046387410583718) (lf 1044936278955327514) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3342663)) (node (node (lf 12953329823) (lf 131948912115752) (lf 12953329823) (lf 12953329823)) (node (lf 15839346828) (lf 9372026973210245202010) (lf 15839346828) (lf 15839346828)) (node (lf 1957999) (lf 972868784883367974) (lf 1957999) (lf 1957999)) (lf 3506553))) (node (node (node (lf 1138823) (lf 125357211287563) (lf 1138823) (lf 1138823)) (node (lf 3288719399) (lf 1080983768879988826) (lf 3288719399) (lf 3288719399)) (node (lf 15034163412) (lf 1103509464806129726) (lf 15034163412) (lf 15034163412)) (lf 17114800375)) (node (node (lf 1695889) (lf 1144039658134208523) (lf 1695889) (lf 1695889)) (node (lf 9076653868811560468630) (lf 1026937276158738516) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7181459491) (lf 8560181044298291658772) (lf 7181459491) (lf 7181459491)) (lf 3277079)) (node (node (lf 2214797333) (lf 123151745466392) (lf 2214797333) (lf 2214797333)) (node (lf 14295802051) (lf 1144050653250650184) (lf 14295802051) (lf 14295802051)) (node (lf 66527500738633) (lf 891800692518862880) (lf 66527500738633) (lf 66527500738633)) (lf 3424599)) (node (node (lf 15235063971) (lf 1117015860944044072) (lf 15235063971) (lf 15235063971)) (node (lf 16040714443) (lf 9150639029324633423974) (lf 16040714443) (lf 16040714443)) (node (lf 140203907735759) (lf 8191246178216592326704) (lf 140203907735759) (lf 140203907735759)) (lf 9060024344))) (node (node (node (lf 1409392645) (lf 126452897726536) (lf 1409392645) (lf 1409392645)) (node (lf 12819226791) (lf 1144040760733057126) (lf 12819226791) (lf 12819226791)) (node (lf 122060489244826) (lf 1103512766159634536) (lf 122060489244826) (lf 122060489244826)) (lf 1121531563521802424)) (node (node (lf 270353) (lf 1144050653250650123) (lf 270353) (lf 270353)) (node (lf 1564735) (lf 1053967670016032868) (lf 1564735) (lf 1564735)) (node (lf 13134550210374361710628) (lf 8191093041535610290198) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3309863)) (node (node (lf 10403094669) (lf 1144050653250650136) (lf 10403094669) (lf 10403094669)) (node (lf 126457663250566) (lf 9150611997831264501844) (lf 126457663250566) (lf 126457663250566)) (node (lf 136355080093924) (lf 101166076264484) (lf 136355080093924) (lf 136355080093924)) (lf 3424613)) (node (node (lf 1026915284114751620) (lf 1008906383632629814) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14295916739) (lf 134702523645972) (lf 14295916739) (lf 14295916739)) (node (lf 62129856913489) (lf 972888582535184458) (lf 62129856913489) (lf 62129856913489)) (lf 136348770959384))) (node (node (node (lf 4899282969) (lf 123151745466379) (lf 4899282969) (lf 4899282969)) (node (lf 1080969475564880044) (lf 1053942375476953142) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 123710025195679) (lf 1044912086343876620) (lf 123710025195679) (lf 123710025195679)) (lf 140203706269886)) (node (node (lf 10403094675) (lf 125355869110296) (lf 10403094675) (lf 10403094675)) (node (lf 17114325167) (lf 1117009263874179144) (lf 17114325167) (lf 17114325167)) (node (lf 108203214755541699262988326) (lf 7305766419586253045782) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408183)) (node (node (lf 10805829787) (lf 1053942375476805672) (lf 10805829787) (lf 10805829787)) (node (lf 12175328513094792527882) (lf 1144037459110920278) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 131407411962027) (lf 882806693175001126) (lf 131407411962027) (lf 131407411962027)) (lf 3309935)) (node (node (lf 57727112241189) (lf 139650863038590) (lf 57727112241189) (lf 57727112241189)) (node (lf 1098997070629994644) (lf 134702523744288) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 974947) (lf 891820483728162884) (lf 974947) (lf 974947)) (lf 12886311047)))) (node (node (node (node (lf 155659) (lf 1080963975187660854) (lf 155659) (lf 155659)) (node (lf 95119232770189) (lf 119858310889558) (lf 95119232770189) (lf 95119232770189)) (node (lf 53332287332425) (lf 1103512761998884906) (lf 53332287332425) (lf 53332287332425)) (lf 2007253)) (node (node (lf 1187981) (lf 1035951068658057312) (lf 1187981) (lf 1187981)) (node (lf 11437512780695877238806) (lf 116561118134344) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025179297) (lf 891813891221798932) (lf 123710025179297) (lf 123710025179297)) (lf 3293453)) (node (node (lf 10256632915856673923090) (lf 125351037042712) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 14161584323) (lf 1053967664244621384) (lf 14161584323) (lf 14161584323)) (node (lf 62129454243941) (lf 828753601639006240) (lf 62129454243941) (lf 62129454243941)) (lf 3342667)) (node (node (lf 15100813457) (lf 1008922871206674472) (lf 15100813457) (lf 15100813457)) (node (lf 5436465227) (lf 9150621011627589025888) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897103) (lf 972878685991010346) (lf 62129856897103) (lf 62129856897103)) (lf 3359103))) (node (node (node (lf 1204363) (lf 136352327852152) (lf 1204363) (lf 1204363)) (node (lf 4228243499) (lf 1035951071141085280) (lf 4228243499) (lf 4228243499)) (node (lf 1794139) (lf 1103500669115629636) (lf 1794139) (lf 1794139)) (lf 17114783927)) (node (node (lf 1302663) (lf 1117019159478976523) (lf 1302663) (lf 1302663)) (node (lf 136352328261814) (lf 1144030866470584404) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789603) (lf 1044916484390387732) (lf 15369789603) (lf 15369789603)) (lf 3277083)) (node (node (lf 1270031589404983306) (lf 1053962166686400536) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 14295801989) (lf 1053958868151484500) (lf 14295801989) (lf 14295801989)) (node (lf 66528037642281) (lf 972865486348484640) (lf 66528037642281) (lf 66528037642281)) (lf 3391835)) (node (node (lf 12013887651) (lf 1080990361923141672) (lf 12013887651) (lf 12013887651)) (node (lf 62128917192777) (lf 9372026982006338224234) (lf 62128917192777) (lf 62128917192777)) (node (lf 131407411994799) (lf 891817192172601406) (lf 131407411994799) (lf 131407411994799)) (lf 9060286488))) (node (node (node (lf 4630814725) (lf 131950724382792) (lf 4630814725) (lf 4630814725)) (node (lf 62125695688745) (lf 1117024660526923888) (lf 62125695688745) (lf 62125695688745)) (node (lf 1826911) (lf 675616915288408076) (lf 1826911) (lf 1826911)) (lf 69826438225983)) (node (node (lf 5436088337) (lf 116553870016536) (lf 5436088337) (lf 5436088337)) (node (lf 1432213954964668462) (lf 1117019164310962278) (lf 1432213954964668462) (lf 1432213954964668462)) (node (lf 130307766132901) (lf 7305658333195195957270) (lf 130307766132901) (lf 130307766132901)) (lf 3195179)) (node (node (lf 10335977612) (lf 116559775957032) (lf 10335977612) (lf 10335977612)) (node (lf 48933703852103) (lf 9371999948313946046548) (lf 48933703852103) (lf 48933703852103)) (node (lf 61030076801099) (lf 7305793448880598712356) (lf 61030076801099) (lf 61030076801099)) (lf 3359079)) (node (node (lf 10846928735012546469922) (lf 1116992774689718326) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 981901281160872082) (lf 1103512760522489876) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 1657386792662138960) (lf 127555697705040) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 12886007848))) (node (node (node (lf 1188989886728962064) (lf 128651921014870) (lf 1188989886728962064) (lf 1188989886728962064)) (node (lf 1080969475564863632) (lf 8634031089679745056822) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 140202699612319) (lf 675621313334919188) (lf 140202699612319) (lf 140202699612319)) (lf 3318163)) (node (node (lf 12013723795) (lf 139649520484376) (lf 12013723795) (lf 12013723795)) (node (lf 9371810785588483047582) (lf 125351037157448) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407277777095) (lf 891795194960723990) (lf 131407277777095) (lf 131407277777095)) (lf 3244351)) (node (node (lf 10671579287) (lf 119859653066792) (lf 10671579287) (lf 10671579287)) (node (lf 15772278987) (lf 1144046255204073558) (lf 15772278987) (lf 15772278987)) (node (lf 1071986469458493610) (lf 972878685722574886) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 3482023)) (node (node (lf 7046766629) (lf 123156845822024) (lf 7046766629) (lf 7046766629)) (node (lf 47834326425623) (lf 1103478676735262756) (lf 47834326425623) (lf 47834326425623)) (node (lf 811059) (lf 972885277557784644) (lf 811059) (lf 811059)) (lf 125355869110283)))) (node (node (node (node (lf 548883) (lf 12886007880) (lf 548883) (lf 548883)) (node (lf 130304007577765) (lf 128654404042838) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933972287513) (lf 134702926594110) (lf 48933972287513) (lf 48933972287513)) (lf 8121147479)) (node (node (lf 1417357) (lf 1144037459715145824) (lf 1417357) (lf 1417357)) (node (lf 101717107859607) (lf 125357211287624) (lf 101717107859607) (lf 101717107859607)) (node (lf 123709958062240) (lf 855765298430066708) (lf 123709958062240) (lf 123709958062240)) (lf 3244303)) (node (node (lf 86871553228934) (lf 139646433034264) (lf 86871553228934) (lf 86871553228934)) (node (lf 15235342531) (lf 1053968763756265544) (lf 15235342531) (lf 15235342531)) (node (lf 66528037642343) (lf 8191102054232423186464) (lf 66528037642343) (lf 66528037642343)) (lf 3342673)) (node (node (lf 1335331) (lf 123151745466408) (lf 1335331) (lf 1335331)) (node (lf 5302214727) (lf 9150666047623862812768) (lf 5302214727) (lf 5302214727)) (node (lf 110620845065368920025317422) (lf 972878686393663536) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3473791))) (node (node (node (lf 1597587) (lf 116557292929096) (lf 1597587) (lf 1597587)) (node (lf 7449600047) (lf 1144037462198173792) (lf 7449600047) (lf 7449600047)) (node (lf 1558297154224275482) (lf 1103500669249847366) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 1693419988264484952)) (node (node (lf 1695903) (lf 1080992560946429963) (lf 1695903) (lf 1695903)) (node (lf 12819259563) (lf 1026940574693621850) (lf 12819259563) (lf 12819259563)) (node (lf 15772442819) (lf 828750302432985110) (lf 15772442819) (lf 15772442819)) (lf 3244321)) (node (node (lf 14698143899) (lf 1117015860944044056) (lf 14698143899) (lf 14698143899)) (node (lf 56630151028807) (lf 8855419056655101018196) (lf 56630151028807) (lf 56630151028807)) (node (lf 108807751488355205487591464) (lf 828753601907441700) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3318163)) (node (node (lf 6778331173) (lf 1117024657037197352) (lf 6778331173) (lf 6778331173)) (node (lf 101553901350691461298454544) (lf 134702523580428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 140203773452463) (lf 972885284000301124) (lf 140203773452463) (lf 140203773452463)) (lf 123151744958475))) (node (node (node (lf 11074183301) (lf 116557292945492) (lf 11074183301) (lf 11074183301)) (node (lf 106114751783085) (lf 954868686333313078) (lf 106114751783085) (lf 106114751783085)) (node (lf 69825498701911) (lf 828753600296828940) (lf 69825498701911) (lf 69825498701911)) (lf 1720444884026638398)) (node (node (lf 11879587985) (lf 131948911853592) (lf 11879587985) (lf 11879587985)) (node (lf 12953575583) (lf 1144046259633373296) (lf 12953575583) (lf 12953575583)) (node (lf 9003074085041039229092) (lf 8560036930209727168534) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3244337)) (node (node (lf 4228128799) (lf 125355869110312) (lf 4228128799) (lf 4228128799)) (node (lf 5436416069) (lf 1026940568519524438) (lf 5436416069) (lf 5436416069)) (node (lf 1630363545429098538) (lf 1044925280483409956) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3309929)) (node (node (lf 127005875298467) (lf 12886310998) (lf 127005875298467) (lf 127005875298467)) (node (lf 1531270608053633044) (lf 1103490770423824406) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507192107185) (lf 1044957171689521246) (lf 132507192107185) (lf 132507192107185)) (lf 9060401192))) (node (node (node (lf 352267) (lf 136348502523990) (lf 352267) (lf 352267)) (node (lf 12282388643) (lf 1008906378532274230) (lf 12282388643) (lf 12282388643)) (node (lf 9371954918371161129118) (lf 828750302298767380) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3547567)) (node (node (lf 7748434236364146507923) (lf 1116992771199516696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115288670369) (lf 136347495612488) (lf 106115288670369) (lf 106115288670369)) (node (lf 131407143526599) (lf 972859988790345750) (lf 131407143526599) (lf 131407143526599)) (lf 3195205)) (node (node (lf 14966579351) (lf 131954281152552) (lf 14966579351) (lf 14966579351)) (node (lf 129207314768067) (lf 8855446081551400173658) (lf 129207314768067) (lf 129207314768067)) (node (lf 1941739) (lf 7305766428382346068006) (lf 1941739) (lf 1941739)) (lf 3473779)) (node (node (lf 1342097980609806346) (lf 131952938975304) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 103367511432038939215151126) (lf 1103509463061299236) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007267) (lf 7969903275824812474438) (lf 2007267) (lf 2007267)) (lf 136350985551883)))) (node (node (node (node (lf 1138821) (lf 12885606411) (lf 1138821) (lf 1138821)) (node (lf 1062944631225090188) (lf 1008926174841929818) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769369) (lf 134704671424600) (lf 66526963769369) (lf 66526963769369)) (lf 8523800631)) (node (node (lf 1187979) (lf 1080989263955099748) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651925158) (lf 136352327729224) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181475939) (lf 7453376399873705295892) (lf 7181475939) (lf 7181475939)) (lf 3195157)) (node (node (lf 18143619768341) (lf 1053958868151468056) (lf 18143619768341) (lf 18143619768341)) (node (lf 55531042021443) (lf 1117021358502264904) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273269289) (lf 972878685319921696) (lf 57731273269289) (lf 57731273269289)) (lf 3473749)) (node (node (lf 6644097059) (lf 1080983764853276712) (lf 6644097059) (lf 6644097059)) (node (lf 7449731143) (lf 8855491123045232099428) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 882802289357127728) (lf 140203907735787) (lf 140203907735787)) (lf 100064618266635))) (node (node (node (lf 106501) (lf 119855827861576) (lf 106501) (lf 106501)) (node (lf 16040468655) (lf 1144039661221429348) (lf 16040468655) (lf 16040468655)) (node (lf 122610245066955) (lf 134705744511056) (lf 122610245066955) (lf 122610245066955)) (lf 136905775325369)) (node (node (lf 139277) (lf 1117024658043895920) (lf 139277) (lf 139277)) (node (lf 12752142490) (lf 1144034165005467738) (lf 12752142490) (lf 12752142490)) (node (lf 55531981545509) (lf 6125057705276382412822) (lf 55531981545509) (lf 55531981545509)) (lf 3162407)) (node (node (lf 14698143899) (lf 1117019159478976536) (lf 14698143899) (lf 14698143899)) (node (lf 12027736550504854519879) (lf 8634085149367948017748) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 136905372803301) (lf 828759099465662500) (lf 136905372803301) (lf 136905372803301)) (lf 3490145)) (node (node (lf 94569074278532) (lf 100067101442102) (lf 94569074278532) (lf 94569074278532)) (node (lf 6107619411) (lf 1103469879568367636) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762365821102) (lf 972886383511928902) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 131950455947288))) (node (node (node (lf 1368199) (lf 1117009263874179083) (lf 1368199) (lf 1368199)) (node (lf 132504104607917) (lf 1053947878135644214) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825364451415) (lf 7305793435686459179020) (lf 69825364451415) (lf 69825364451415)) (lf 140203773386943)) (node (node (lf 3422724115) (lf 12886310936) (lf 3422724115) (lf 3422724115)) (node (lf 140200686117039) (lf 1026937269984591944) (lf 140200686117039) (lf 140200686117039)) (node (lf 57731273252903) (lf 101165136740374) (lf 57731273252903) (lf 57731273252903)) (lf 3473717)) (node (node (lf 6375596059) (lf 136350985551912) (lf 6375596059) (lf 6375596059)) (node (lf 7047094345) (lf 1144034160575987798) (lf 7047094345) (lf 7047094345)) (node (lf 131407546245323) (lf 7305703377987562766374) (lf 131407546245323) (lf 131407546245323)) (lf 3457387)) (node (node (lf 1035927981531652230) (lf 126456723505254) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 119311307415701) (lf 1103475377529241626) (lf 119311307415701) (lf 119311307415701)) (node (lf 1085498367919587504) (lf 7969885257028256448574) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 136347495235595))) (node (node (node (lf 1400971) (lf 1035947770123173978) (lf 1400971) (lf 1400971)) (node (lf 417829) (lf 8634058111277509328950) (lf 417829) (lf 417829)) (node (lf 53332690018385) (lf 7305649324896429572116) (lf 53332690018385) (lf 53332690018385)) (lf 3227913)) (node (node (lf 5704458261) (lf 125357211287576) (lf 5704458261) (lf 5704458261)) (node (lf 106115624206496) (lf 1053962166686400584) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805189808295) (lf 8191327228716233981974) (lf 135805189808295) (lf 135805189808295)) (lf 3211591)) (node (node (lf 10625756950164884619280) (lf 119852807815208) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15906463885) (lf 8855491117547673960538) (lf 15906463885) (lf 15906463885)) (node (lf 16175177901) (lf 891803991053746214) (lf 16175177901) (lf 16175177901)) (lf 3408249)) (node (node (lf 129204227498147) (lf 981901278542774356) (lf 129204227498147) (lf 129204227498147)) (node (lf 66526426882133) (lf 134702523793446) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023635) (lf 8191327255104513048646) (lf 2023635) (lf 2023635)) (lf 100064618414134))))) (node (node (node (node (node (lf 155653) (lf 1008906381149601846) (lf 155653) (lf 155653)) (node (lf 8633859947400709554314) (lf 1080980470345105492) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 66526426882121) (lf 1103512761730449446) (lf 66526426882121) (lf 66526426882121)) (node (lf 1108019663920054450) (lf 1071978764487606352) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1206973497100812292) (lf 1117012562409111563) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 34638307581975) (lf 9150639002936354357302) (lf 34638307581975) (lf 34638307581975)) (node (lf 1585320401457315872) (lf 7969741118750436147220) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3195149)) (node (node (lf 47830433718291) (lf 5771952152) (lf 47830433718291) (lf 47830433718291)) (node (lf 5033746499) (lf 1117015860944044104) (lf 5033746499) (lf 5033746499)) (node (lf 9076870068535266164902) (lf 891797393983979546) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162443)) (node (node (lf 15100813471) (lf 136347495497768) (lf 15100813471) (lf 15100813471)) (node (lf 129755929673868) (lf 9372063002007264231514) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856929895) (lf 1044926379995037734) (lf 62129856929895) (lf 62129856929895)) (lf 3187075))) (node (node (node (lf 1204359) (lf 126456722931723) (lf 1204359) (lf 1204359)) (node (lf 4228259887) (lf 1117012565899018330) (lf 4228259887) (lf 4228259887)) (node (lf 16644776148) (lf 1103512763341062206) (lf 16644776148) (lf 16644776148)) (lf 16712130791)) (node (node (lf 1302667) (lf 1053968763756265483) (lf 1302667) (lf 1302667)) (node (lf 136902151184567) (lf 1053958873923010644) (lf 136902151184567) (lf 136902151184567)) (node (lf 15504023779) (lf 8781541973183208931348) (lf 15504023779) (lf 15504023779)) (lf 3293463)) (node (node (lf 5972893717) (lf 136347495612440) (lf 5972893717) (lf 5972893717)) (node (lf 15369543875) (lf 981901273039814740) (lf 15369543875) (lf 15369543875)) (node (lf 66527500738601) (lf 7969885240535582031904) (lf 66527500738601) (lf 66527500738601)) (lf 3490135)) (node (node (lf 11476983971) (lf 1035953265466703912) (lf 11476983971) (lf 11476983971)) (node (lf 14966972615) (lf 9150666050922397696102) (lf 14966972615) (lf 14966972615)) (node (lf 140203907735727) (lf 8560181059691454447664) (lf 140203907735727) (lf 140203907735727)) (lf 11543830552))) (node (node (node (lf 2483134469) (lf 126450682888203) (lf 2483134469) (lf 2483134469)) (node (lf 16040452263) (lf 1080992564973011050) (lf 16040452263) (lf 16040452263)) (node (lf 122060489179290) (lf 7305577262904345001996) (lf 122060489179290) (lf 122060489179290)) (lf 2007277)) (node (node (lf 401425) (lf 11543052312) (lf 401425) (lf 401425)) (node (lf 69823216672815) (lf 1080989267780304996) (lf 69823216672815) (lf 69823216672815)) (node (lf 1603336999258325028) (lf 8560027923010472411158) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424553)) (node (node (lf 10805747853) (lf 100067101294632) (lf 10805747853) (lf 10805747853)) (node (lf 1035941177349128326) (lf 8855473099850629562452) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880550) (lf 999900283352629284) (lf 136355549880550) (lf 136355549880550)) (lf 3457381)) (node (node (lf 125355869642884) (lf 1026920782142144566) (lf 125355869642884) (lf 125355869642884)) (node (lf 14295916691) (lf 1103490770289606676) (lf 14295916691) (lf 14295916691)) (node (lf 62129856913457) (lf 1071967774337515594) (lf 62129856913457) (lf 62129856913457)) (lf 139647037456408))) (node (node (node (lf 1188972293469110276) (lf 125351037157387) (lf 1188972293469110276) (lf 1188972293469110276)) (node (lf 1080961229026328720) (lf 1080963973643829302) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 140202833862863) (lf 6124994653782087483412) (lf 140202833862863) (lf 140202833862863)) (lf 3162371)) (node (node (lf 12013707411) (lf 128654404042776) (lf 12013707411) (lf 12013707411)) (node (lf 17114325151) (lf 1144030862041055304) (lf 17114325151) (lf 17114325151)) (node (lf 131407277777123) (lf 7305793441184017317910) (lf 131407277777123) (lf 131407277777123)) (lf 3424567)) (node (node (lf 10805829783) (lf 1080963973643681832) (lf 10805829783) (lf 10805829783)) (node (lf 12175328519692063694858) (lf 1080990361923141718) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 131407411765419) (lf 891813892429758502) (lf 131407411765419) (lf 131407411765419)) (lf 3408241)) (node (node (lf 3288670247) (lf 116559775957064) (lf 3288670247) (lf 3288670247)) (node (lf 52232775721031) (lf 1103490771094913056) (lf 52232775721031) (lf 52232775721031)) (node (lf 974931) (lf 7969885260326791331908) (lf 974931) (lf 974931)) (lf 12886310923)))) (node (node (node (node (lf 286731) (lf 1116992772206690358) (lf 286731) (lf 286731)) (node (lf 130303739125925) (lf 123156845822038) (lf 130303739125925) (lf 130303739125925)) (node (lf 66526963769429) (lf 1103490772168654896) (lf 66526963769429) (lf 66526963769429)) (lf 2023543)) (node (node (lf 11611021453) (lf 1035951066443415563) (lf 11611021453) (lf 11611021453)) (node (lf 105015777091763) (lf 12885606472) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101313240) (lf 101165002522644) (lf 15101313240) (lf 15101313240)) (lf 3326221)) (node (node (lf 10256777031044749778962) (lf 128649974579224) (lf 10256777031044749778962) (lf 10256777031044749778962)) (node (lf 15235326147) (lf 1080989262411497544) (lf 15235326147) (lf 15235326147)) (node (lf 66527500755045) (lf 7305658338692754096160) (lf 66527500755045) (lf 66527500755045)) (lf 3178833)) (node (node (lf 15101075617) (lf 1080980466318344232) (lf 15101075617) (lf 15101075617)) (node (lf 5436465223) (lf 9371981940512506298464) (lf 5436465223) (lf 5436465223)) (node (lf 62129856897071) (lf 7305793452179133595690) (lf 62129856897071) (lf 62129856897071)) (lf 3383707))) (node (node (node (lf 1335435) (lf 136352327729163) (lf 1335435) (lf 1335435)) (node (lf 7449468971) (lf 1053965469650600032) (lf 7449468971) (lf 7449468971)) (node (lf 52232909905995) (lf 1103509465208782916) (lf 52232909905995) (lf 52232909905995)) (lf 16577781943)) (node (node (lf 1433735) (lf 1117019160754192486) (lf 1433735) (lf 1433735)) (node (lf 16644513974) (lf 119859653066838) (lf 16644513974) (lf 16644513974)) (node (lf 15772475619) (lf 1071938082557263892) (lf 15772475619) (lf 15772475619)) (lf 3293467)) (node (node (lf 10404368998033136959498) (lf 1144034160575987736) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 125908377182341) (lf 1080980466318360660) (lf 125908377182341) (lf 125908377182341)) (node (lf 62129453998121) (lf 1044923081460154400) (lf 62129453998121) (lf 62129453998121)) (lf 3440987)) (node (node (lf 15235113123) (lf 1117019159478976552) (lf 15235113123) (lf 15235113123)) (node (lf 12396644407632502259728) (lf 9372063010803357253738) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 140203773485263) (lf 972881985465417790) (lf 140203773485263) (lf 140203773485263)) (lf 9060401176))) (node (node (node (lf 10000375941) (lf 136348502523976) (lf 10000375941) (lf 10000375941)) (node (lf 62125695639569) (lf 1144046258291196016) (lf 62125695639569) (lf 62125695639569)) (node (lf 53332690034775) (lf 6272586616372495335436) (lf 53332690034775) (lf 53332690034775)) (lf 1720444884563640414)) (node (node (lf 5436219409) (lf 123151745089560) (lf 5436219409) (lf 5436219409)) (node (lf 1432213954964602910) (lf 1080992566315188330) (lf 1432213954964602910) (lf 1432213954964602910)) (node (lf 128108474179749) (lf 747680006884605974) (lf 128108474179749) (lf 128108474179749)) (lf 3309867)) (node (node (lf 10738630796) (lf 11543429160) (lf 10738630796) (lf 10738630796)) (node (lf 5436416071) (lf 9150666041026793046100) (lf 5436416071) (lf 5436416071)) (node (lf 61030076604459) (lf 891802891542118436) (lf 61030076604459) (lf 61030076604459)) (lf 3408231)) (node (node (lf 10847144907794660253730) (lf 1144014372453990454) (lf 10847144907794660253730) (lf 10847144907794660253730)) (node (lf 1744981) (lf 1103473178237517846) (lf 1744981) (lf 1744981)) (node (lf 1657386792662138928) (lf 999917876880851032) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 12885229579))) (node (node (node (lf 1138699) (lf 131950455947350) (lf 1138699) (lf 1138699)) (node (lf 1466419) (lf 8855392018564662329398) (lf 1466419) (lf 1466419)) (node (lf 1144037465621479630) (lf 7969669061156398088212) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3350935)) (node (node (lf 14161207443) (lf 105565330522136) (lf 14161207443) (lf 14161207443)) (node (lf 106115691389105) (lf 126450683002952) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407277777063) (lf 7969885235038023893014) (lf 131407277777063) (lf 131407277777063)) (lf 3309887)) (node (node (lf 12819095707) (lf 123158187999272) (lf 12819095707) (lf 12819095707)) (node (lf 14698504387) (lf 1144050653250650198) (lf 14698504387) (lf 14698504387)) (node (lf 1062978719843958954) (lf 999900283486847014) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 3359091)) (node (node (lf 7046832169) (lf 125355869110344) (lf 7046832169) (lf 7046832169)) (node (lf 52232641372183) (lf 134702523777060) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 999906875724660804) (lf 679987) (lf 679987)) (lf 126455380754443)))) (node (node (node (node (lf 548899) (lf 12885491723) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 131952938975318) (lf 130304007577741) (lf 130304007577741)) (node (lf 66526426865689) (lf 134703329247300) (lf 66526426865689) (lf 66526426865689)) (lf 8121147447)) (node (node (lf 253969) (lf 1144037459110920203) (lf 253969) (lf 253969)) (node (lf 105015642841239) (lf 126456722931784) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101264032) (lf 7969849205141493235732) (lf 15101264032) (lf 15101264032)) (lf 3260687)) (node (node (lf 100065692762246) (lf 116554004594712) (lf 100065692762246) (lf 100065692762246)) (node (lf 14161633475) (lf 1080990361923141704) (lf 14161633475) (lf 14161633475)) (node (lf 62129454243881) (lf 7305703374689027883040) (lf 62129454243881) (lf 62129454243881)) (lf 3375445)) (node (node (lf 2617548835) (lf 131948912230440) (lf 2617548835) (lf 2617548835)) (node (lf 6375989323) (lf 9372026976508780085344) (lf 6375989323) (lf 6375989323)) (node (lf 110621361578709332299202606) (lf 1044936280431722544) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 3506559))) (node (node (node (lf 1597603) (lf 9060401224) (lf 1597603) (lf 1597603)) (node (lf 11879702699) (lf 1053967668673855588) (lf 11879702699) (lf 11879702699)) (node (lf 1558297154224209946) (lf 1103509465343000646) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 206716307161192)) (node (node (lf 1695919) (lf 1117021358502264843) (lf 1695919) (lf 1695919)) (node (lf 12819259547) (lf 1053962172457893978) (lf 12819259547) (lf 12819259547)) (node (lf 15772442787) (lf 7305631311597431685142) (lf 15772442787) (lf 15772442787)) (lf 3277089)) (node (node (lf 1269907) (lf 1144037459110920216) (lf 1269907) (lf 1269907)) (node (lf 56630687899719) (lf 9150566961834990714964) (lf 56630687899719) (lf 56630687899719)) (node (lf 132506789404901) (lf 7305658340891777351716) (lf 132506789404901) (lf 132506789404901)) (lf 3375457)) (node (node (lf 10773348921001831055364) (lf 1144046255204073512) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1728595) (lf 1103490769752735756) (lf 1728595) (lf 1728595)) (node (lf 9372026984762366017742) (lf 1044942878038360132) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 125353386082328))) (node (node (node (lf 13221666949) (lf 1026937269984591883) (lf 13221666949) (lf 13221666949)) (node (lf 132503030849709) (lf 105565330784310) (lf 132503030849709) (lf 132503030849709)) (node (lf 53332690001951) (lf 7305658327697637818380) (lf 53332690001951) (lf 53332690001951)) (lf 140204310388959)) (node (node (lf 1204243) (lf 136347495235608) (lf 1204243) (lf 1204243)) (node (lf 17114341567) (lf 1144050657679884408) (lf 17114341567) (lf 17114341567)) (node (lf 9003056068993060733092) (lf 7305703369191469744150) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3309873)) (node (node (lf 6375612447) (lf 126455380754472) (lf 6375612447) (lf 6375612447)) (node (lf 5973286981) (lf 1053962166686400598) (lf 5973286981) (lf 5973286981)) (node (lf 1630363545428901930) (lf 8191327236412815376420) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3359083)) (node (node (lf 127005875364007) (lf 119859653738586) (lf 127005875364007) (lf 127005875364007)) (node (lf 1531272257522401300) (lf 134700241387542) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 132507192074417) (lf 1071984267011932264) (lf 132507192074417) (lf 132507192074417)) (lf 123154362794024))) (node (node (node (lf 614411) (lf 139647037456470) (lf 614411) (lf 614411)) (node (lf 12282388627) (lf 1026920777310191670) (lf 12282388627) (lf 12282388627)) (node (lf 1144037465621381278) (lf 7305631310497920057364) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3383707)) (node (node (lf 1220629) (lf 12885491736) (lf 1220629) (lf 1220629)) (node (lf 869299194036617376) (lf 139646433149000) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 127008828350631) (lf 999881586957221910) (lf 127008828350631) (lf 127008828350631)) (lf 3227973)) (node (node (lf 14966841503) (lf 139650862661672) (lf 14966841503) (lf 14966841503)) (node (lf 8634058124478159274122) (lf 9150593986731289870426) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15906726061) (lf 7305793449980110340134) (lf 15906726061) (lf 15906726061)) (lf 3506547)) (node (node (lf 11745468587) (lf 136350985551944) (lf 11745468587) (lf 11745468587)) (node (lf 1777753) (lf 1103512761596231716) (lf 1777753) (lf 1777753)) (node (lf 2007251) (lf 972886377069412422) (lf 2007251) (lf 2007251)) (lf 139649520484363)))) (node (node (node (node (lf 1204357) (lf 119859653066763) (lf 1204357) (lf 1204357)) (node (lf 1062946280693858444) (lf 1026940573351444570) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 66526426767385) (lf 134705074077790) (lf 66526426767385) (lf 66526426767385)) (lf 7986798679)) (node (node (lf 1187975) (lf 1080989262411497483) (lf 1187975) (lf 1187975)) (node (lf 9076653869361651925142) (lf 139650862661704) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6778806339) (lf 891794095449096212) (lf 6778806339) (lf 6778806339)) (lf 3227925)) (node (node (lf 1677910037) (lf 1080980466318344216) (lf 1677910037) (lf 1677910037)) (node (lf 55531042054213) (lf 1144042956669141064) (lf 55531042054213) (lf 55531042054213)) (node (lf 66528037642341) (lf 1044936279357980704) (lf 66528037642341) (lf 66528037642341)) (lf 3490133)) (node (node (lf 11208532131) (lf 1117012562409111592) (lf 11208532131) (lf 11208532131)) (node (lf 7449862223) (lf 9150639028225121796196) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090831) (lf 7969876242132420296752) (lf 132507192090831) (lf 132507192090831)) (lf 9060401163))) (node (node (node (lf 172037) (lf 123154362794056) (lf 172037) (lf 172037)) (node (lf 11745452199) (lf 1053968768185483366) (lf 11745452199) (lf 11745452199)) (node (lf 122610245066907) (lf 134706147213392) (lf 122610245066907) (lf 122610245066907)) (lf 136904835801273)) (node (node (lf 2214731789) (lf 1117024657037197323) (lf 2214731789) (lf 2214731789)) (node (lf 12752076954) (lf 1053965470992777312) (lf 12752076954) (lf 12752076954)) (node (lf 57731139018789) (lf 7305649325995941199894) (lf 57731139018789) (lf 57731139018789)) (lf 3211559)) (node (node (lf 14698111123) (lf 1117021358502264856) (lf 14698111123) (lf 14698111123)) (node (lf 113263053914246) (lf 8855446078252865290324) (lf 113263053914246) (lf 113263053914246)) (node (lf 1117024664621465828) (lf 7305703376888051138596) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3514795)) (node (node (lf 125355869642914) (lf 954863188104085558) (lf 125355869642914) (lf 125355869642914)) (node (lf 5839151171) (lf 1103472078591655956) (lf 5839151171) (lf 5839151171)) (node (lf 9372026984762097385646) (lf 999907981276201030) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 131948911722507))) (node (node (node (lf 1630343) (lf 1144030862041055243) (lf 1630343) (lf 1630343)) (node (lf 132503030833297) (lf 1080969475899916342) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451407) (lf 891789697402585100) (lf 69825364451407) (lf 69825364451407)) (lf 140204243271902)) (node (node (lf 5570207763) (lf 11543314456) (lf 5570207763) (lf 5570207763)) (node (lf 12819292335) (lf 1035944469373550664) (lf 12819292335) (lf 12819292335)) (node (lf 61029808365639) (lf 972878684648833046) (lf 61029808365639) (lf 61029808365639)) (lf 3506485)) (node (node (lf 4228112407) (lf 139649520484392) (lf 4228112407) (lf 4228112407)) (node (lf 7047159881) (lf 1026943867054456918) (lf 7047159881) (lf 7047159881)) (node (lf 131407546245291) (lf 792724799251415078) (lf 131407546245291) (lf 131407546245291)) (lf 3506539)) (node (node (lf 8486322024707295297670) (lf 128655746760810) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1098997070630109380) (lf 134702523695130) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507124990128) (lf 8560181067388035842110) (lf 132507124990128) (lf 132507124990128)) (lf 136348770959400))) (node (node (node (lf 1663115) (lf 1035947767908483083) (lf 1663115) (lf 1663115)) (node (lf 303125) (lf 9371954895824997842998) (lf 303125) (lf 303125)) (node (lf 53332690018337) (lf 738671708118220820) (lf 53332690018337) (lf 53332690018337)) (lf 3260681)) (node (node (lf 10182981044251920580612) (lf 128655746220056) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115221553312) (lf 1117012562409111624) (lf 106115221553312) (lf 106115221553312)) (node (lf 9076870068535266394310) (lf 8560289131788860375062) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3227975)) (node (node (lf 1297089471455674384) (lf 125351037042728) (lf 1297089471455674384) (lf 1297089471455674384)) (node (lf 15906414733) (lf 9150639022727563657306) (lf 15906414733) (lf 15906414733)) (node (lf 1941733) (lf 7969885243834116915238) (lf 1941733) (lf 1941733)) (lf 3424633)) (node (node (lf 15772000427) (lf 1008922876307046484) (lf 15772000427) (lf 15772000427)) (node (lf 48934106603545) (lf 1103489671985922086) (lf 48934106603545) (lf 48934106603545)) (node (lf 2023603) (lf 8560262136579375169606) (lf 2023603) (lf 2023603)) (lf 954863185621057590))))) (node (node (node (node (node (lf 286725) (lf 1008906378532012043) (lf 286725) (lf 286725)) (node (lf 97318390292621) (lf 1117009267364134996) (lf 97318390292621) (lf 97318390292621)) (node (lf 48934106505241) (lf 1103478677137915946) (lf 48934106505241) (lf 48934106505241)) (lf 2040053)) (node (node (lf 9731940485) (lf 1144034161180262490) (lf 9731940485) (lf 9731940485)) (node (lf 11437512784544503578662) (lf 9371999931821271629878) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12986944728738332016672) (lf 7305703368091958116372) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3244301)) (node (node (lf 47830836387863) (lf 119852807815192) (lf 47830836387863) (lf 47830836387863)) (node (lf 13356277955) (lf 1144037459110920264) (lf 13356277955) (lf 13356277955)) (node (lf 9076870067985174806694) (lf 7305649331493499338784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3195211)) (node (node (lf 123708011454623) (lf 139646433034280) (lf 123708011454623) (lf 123708011454623)) (node (lf 15839297676) (lf 9150612004428334268512) (lf 15839297676) (lf 15839297676)) (node (lf 69826572574827) (lf 1071947978161913894) (lf 69826572574827) (lf 69826572574827)) (lf 3219847))) (node (node (node (lf 1335431) (lf 128655746220043) (lf 1335431) (lf 1335431)) (node (lf 7449485359) (lf 1144034163663290458) (lf 7449485359) (lf 7449485359)) (node (lf 16644833497) (lf 1103490773510832196) (lf 16644833497) (lf 16644833497)) (lf 16712130743)) (node (node (lf 1433739) (lf 1080990363466727526) (lf 1433739) (lf 1433739)) (node (lf 12886417590) (lf 1080980471687282772) (lf 12886417590) (lf 12886417590)) (node (lf 15772459235) (lf 972858889278717972) (lf 15772459235) (lf 15772459235)) (lf 3162395)) (node (node (lf 5972959257) (lf 139646433148952) (lf 5972959257) (lf 5972959257)) (node (lf 125908377182403) (lf 1008922871206690900) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139051561) (lf 8191246169420499304480) (lf 57731139051561) (lf 57731139051561)) (lf 3539287)) (node (node (lf 12013854883) (lf 1080989262411497512) (lf 12013854883) (lf 12013854883)) (node (lf 16040714439) (lf 9372063008604333998182) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485287) (lf 972874282441506864) (lf 140203773485287) (lf 140203773485287)) (lf 100064618266648))) (node (node (node (lf 4630618117) (lf 128651921014856) (lf 4630618117) (lf 4630618117)) (node (lf 16040583343) (lf 1117021361992040554) (lf 16040583343) (lf 16040583343)) (node (lf 120410617757850) (lf 666609716033650700) (lf 120410617757850) (lf 120410617757850)) (lf 1999084)) (node (node (lf 663569) (lf 12885229592) (lf 663569) (lf 663569)) (node (lf 69823216672799) (lf 1117018064799334500) (lf 69823216672799) (lf 69823216672799)) (node (lf 1603338648727093284) (lf 6494001593950499291158) (lf 1603338648727093284) (lf 1603338648727093284)) (lf 3457321)) (node (node (lf 10738679956) (lf 12886310952) (lf 10738679956) (lf 10738679956)) (node (lf 44535120453701) (lf 8855491114249139077204) (lf 44535120453701) (lf 44535120453701)) (node (lf 136355549880548) (lf 1044936279626416164) (lf 136355549880548) (lf 136355549880548)) (lf 3506533)) (node (node (lf 1368103) (lf 1053942379906416694) (lf 1368103) (lf 1368103)) (node (lf 14698569923) (lf 134700107169812) (lf 14698569923) (lf 14698569923)) (node (lf 62129856716849) (lf 118759604551760) (lf 62129856716849) (lf 62129856716849)) (lf 11543052299))) (node (node (node (lf 1188989885655154692) (lf 126452897726550) (lf 1188989885655154692) (lf 1188989885655154692)) (node (lf 8855301943827497320592) (lf 1116992771199664182) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 140202833862815) (lf 828744804740546580) (lf 140202833862815) (lf 140202833862815)) (lf 3187075)) (node (node (lf 14161191059) (lf 131952938975256) (lf 14161191059) (lf 14161191059)) (node (lf 140200551833775) (lf 119852807929928) (lf 140200551833775) (lf 140200551833775)) (node (lf 128108608643271) (lf 882787995705966614) (lf 128108608643271) (lf 128108608643271)) (lf 3522871)) (node (node (lf 12819112095) (lf 12885491752) (lf 12819112095) (lf 12819112095)) (node (lf 13893198019) (lf 1117019159478976598) (lf 13893198019) (lf 13893198019)) (node (lf 1071986469458690250) (lf 909828290939273254) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3441009)) (node (node (lf 7046766631) (lf 11543429192) (lf 7046766631) (lf 7046766631)) (node (lf 52232775720983) (lf 1103509462792863776) (lf 52232775720983) (lf 52232775720983)) (node (lf 974899) (lf 8191246189211708604484) (lf 974899) (lf 974899)) (lf 11543830600)))) (node (node (node (node (lf 548875) (lf 1116992771199516683) (lf 548875) (lf 548875)) (node (lf 130303739125901) (lf 125355869110358) (lf 130303739125901) (lf 130303739125901)) (node (lf 53332287332377) (lf 134701986218032) (lf 53332287332377) (lf 53332287332377)) (lf 8523817079)) (node (node (lf 11610988677) (lf 1117015861950873696) (lf 11610988677) (lf 11610988677)) (node (lf 101717107957927) (lf 119859653066824) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709958062240) (lf 972878684514615316) (lf 123709958062240) (lf 123709958062240)) (lf 3162383)) (node (node (lf 10256777044239291973655) (lf 131948912115736) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 13624729795) (lf 1117018059967332424) (lf 13624729795) (lf 13624729795)) (node (lf 57731273498697) (lf 747685504442744864) (lf 57731273498697) (lf 57731273498697)) (lf 3211601)) (node (node (lf 123708011454609) (lf 1117009263874179112) (lf 123708011454609) (lf 123708011454609)) (node (lf 6376005711) (lf 9150639026026098540640) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324327) (lf 891813893100847152) (lf 69826438324327) (lf 69826438324327)) (lf 3408255))) (node (node (node (lf 1597579) (lf 136352327884920) (lf 1597579) (lf 1597579)) (node (lf 4228243495) (lf 1080987067414872160) (lf 4228243495) (lf 4228243495)) (node (lf 52232909840411) (lf 1103512763743715396) (lf 52232909840411) (lf 52232909840411)) (lf 1144050661371723958)) (node (node (lf 1695879) (lf 1144040757645852683) (lf 1695879) (lf 1695879)) (node (lf 136352328261814) (lf 128655746220118) (lf 136352328261814) (lf 136352328261814)) (node (lf 15504007363) (lf 8191327227616722354196) (lf 15504007363) (lf 15504007363)) (lf 3326235)) (node (node (lf 10671579283) (lf 1026943867054456856) (lf 10671579283) (lf 10671579283)) (node (lf 1026937276495052932) (lf 1117009263874195540) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66527500509225) (lf 8191327234213792120864) (lf 66527500509225) (lf 66527500509225)) (lf 3473755)) (node (node (lf 8338730055520019054755) (lf 1080992560946429992) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12396716465226540187664) (lf 9372063014101892137072) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 140203773485231) (lf 891820490707484740) (lf 140203773485231) (lf 140203773485231)) (lf 119855827861528))) (node (node (node (lf 11074117765) (lf 136348770959432) (lf 11074117765) (lf 11074117765)) (node (lf 1369121227842846736) (lf 1144050656337707128) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 69825498701915) (lf 8781343810401557757964) (lf 69825498701915) (lf 69825498701915)) (lf 1720444884563640382)) (node (node (lf 10805715085) (lf 125351036780568) (lf 10805715085) (lf 10805715085)) (node (lf 12953575607) (lf 1117021363334217834) (lf 12953575607) (lf 12953575607)) (node (lf 130307497435301) (lf 7969741119849947774998) (lf 130307497435301) (lf 130307497435301)) (lf 3178801)) (node (node (lf 2214846491) (lf 119858310889512) (lf 2214846491) (lf 2214846491)) (node (lf 5973286983) (lf 9372026969911710318676) (lf 5973286983) (lf 5973286983)) (node (lf 58830516477995) (lf 7969885242734605287460) (lf 58830516477995) (lf 58830516477995)) (lf 3424615)) (node (node (lf 10847144912193109418018) (lf 12886310984) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1531272257522516036) (lf 134702523662358) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 13577312605488242360368) (lf 1044953873154637912) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 9060286504))) (node (node (node (lf 106507) (lf 131948912230411) (lf 106507) (lf 106507)) (node (lf 450611) (lf 9150539923744552026166) (lf 450611) (lf 450611)) (node (lf 1008928926708908190) (lf 8191029990041315360788) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3482023)) (node (node (lf 12013756563) (lf 100060390408216) (lf 12013756563) (lf 12013756563)) (node (lf 106115691389089) (lf 128649974693960) (lf 106115691389089) (lf 106115691389089)) (node (lf 135805324288199) (lf 8191246163922941165590) (lf 135805324288199) (lf 135805324288199)) (lf 3350935)) (node (node (lf 14966579355) (lf 125357211287592) (lf 14966579355) (lf 14966579355)) (node (lf 15772246211) (lf 8412724223781565628506) (lf 15772246211) (lf 15772246211)) (node (lf 16175177963) (lf 1044936279760633894) (lf 16175177963) (lf 16175177963)) (lf 3391859)) (node (node (lf 10920940892388331929636) (lf 126455380754504) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 65426780905495) (lf 1103490771363348516) (lf 65426780905495) (lf 65426780905495)) (node (lf 1666396739890462770) (lf 1044942872669454404) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128654404042763)))) (node (node (node (node (lf 9518817198302440800260) (lf 12886040648) (lf 9518817198302440800260) (lf 9518817198302440800260)) (node (lf 1062946280693907620) (lf 136350985551958) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 66526963769417) (lf 134703463465030) (lf 66526963769417) (lf 66526963769417)) (lf 8523800679)) (node (node (lf 385055) (lf 1035953265466703883) (lf 385055) (lf 385055)) (node (lf 135802505322647) (lf 128655746220104) (lf 135802505322647) (lf 135802505322647)) (node (lf 1859683) (lf 7305793440084505690132) (lf 1859683) (lf 1859683)) (lf 3293455)) (node (node (lf 100066162565254) (lf 1008922871206674456) (lf 100066162565254) (lf 100066162565254)) (node (lf 15235375299) (lf 1117019159478976584) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 891813892027105312) (lf 66527500755017) (lf 66527500755017)) (lf 3391829)) (node (node (lf 2886000675) (lf 1008926169741606952) (lf 2886000675) (lf 2886000675)) (node (lf 7449731147) (lf 8855473108646722584676) (lf 7449731147) (lf 7449731147)) (node (lf 110621361574202983892762670) (lf 7305766433879904206896) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9059893259))) (node (node (node (lf 7158066364012550996100) (lf 5771952139) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879702695) (lf 1080989266438127716) (lf 11879702695) (lf 11879702695)) (node (lf 1558295504352788506) (lf 1103512763877933126) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 206716307161176)) (node (node (lf 7600842271574581133446) (lf 1144042957273284714) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819194011) (lf 1080983770222166106) (lf 12819194011) (lf 12819194011)) (node (lf 8634112179769926238370) (lf 720658409120333846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3326241)) (node (node (lf 14698111123) (lf 1080989262411497496) (lf 14698111123) (lf 14698111123)) (node (lf 12027664488512367419458) (lf 9371927890719907987540) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 136904835916005) (lf 747687703466000420) (lf 136904835916005) (lf 136904835916005)) (lf 3408225)) (node (node (lf 125905692565667) (lf 1144050653250650152) (lf 125905692565667) (lf 125905692565667)) (node (lf 5839167571) (lf 134699570298892) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 909835988728627270) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 126452897726488))) (node (node (node (lf 13221798021) (lf 1035944469373550603) (lf 13221798021) (lf 13221798021)) (node (lf 132504104607919) (lf 1026926280371372086) (lf 132504104607919) (lf 132504104607919)) (node (lf 69825498701855) (lf 101164465651724) (lf 69825498701855) (lf 69825498701855)) (lf 140204310388927)) (node (node (lf 1543675923) (lf 139646432772120) (lf 1543675923) (lf 1543675923)) (node (lf 106115691372719) (lf 116554004594760) (lf 106115691372719) (lf 106115691372719)) (node (lf 9003074083391570215076) (lf 792716003158392854) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375413)) (node (node (lf 2080595991) (lf 128654404042792) (lf 2080595991) (lf 2080595991)) (node (lf 7047028805) (lf 1080983764853276758) (lf 7047028805) (lf 7047028805)) (node (lf 1630361895557480490) (lf 828755801064947750) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3391851)) (node (node (lf 819750800901554310) (lf 123158188621920) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 119311307530437) (lf 1103509462121775126) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507057856689) (lf 7305793463174249873470) (lf 132507057856689) (lf 132507057856689)) (lf 131950724382760))) (node (node (node (lf 1155211) (lf 1008926169741606923) (lf 1155211) (lf 1155211)) (node (lf 1466531) (lf 1080963973643943990) (lf 1466531) (lf 1466531)) (node (lf 1144036915530023070) (lf 720657309608706068) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3178761)) (node (node (lf 1677893651) (lf 116561118134296) (lf 1677893651) (lf 1677893651)) (node (lf 106115624272048) (lf 1008926169741606984) (lf 106115624272048) (lf 106115624272048)) (node (lf 135805726941383) (lf 1044917583902015510) (lf 135805726941383) (lf 135805726941383)) (lf 3342661)) (node (node (lf 1318945) (lf 116553870278696) (lf 1318945) (lf 1318945)) (node (lf 15906463941) (lf 9371954915616207143002) (lf 15906463941) (lf 15906463941)) (node (lf 16175177957) (lf 882796791798988838) (lf 16175177957) (lf 16175177957)) (lf 3252619)) (node (node (lf 129204361732267) (lf 139649520484424) (lf 129204361732267) (lf 129204361732267)) (node (lf 53332287348821) (lf 1103475378334548006) (lf 53332287348821) (lf 53332287348821)) (node (lf 2007219) (lf 999907975236288582) (lf 2007219) (lf 2007219)) (lf 105565331185718)))) (node (node (node (node (lf 1335429) (lf 123158188318816) (lf 1335429) (lf 1335429)) (node (lf 1433647) (lf 1035947772606201946) (lf 1433647) (lf 1433647)) (node (lf 136904298930389) (lf 134705745166440) (lf 136904298930389) (lf 136904298930389)) (lf 7986798647)) (node (node (lf 1302673) (lf 1117018059967332363) (lf 1302673) (lf 1302673)) (node (lf 9076626847213796245654) (lf 981901279884951636) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6778806307) (lf 7969885233938512265236) (lf 6778806307) (lf 6778806307)) (lf 3162391)) (node (node (lf 2214797335) (lf 1117009263874179096) (lf 2214797335) (lf 2214797335)) (node (lf 11953868501719538221060) (lf 1117024657037197384) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 62129454227529) (lf 7305793446681575456800) (lf 62129454227529) (lf 62129454227529)) (lf 3359063)) (node (node (lf 11476967587) (lf 1144034160575987752) (lf 11476967587) (lf 11476967587)) (node (lf 13893198023) (lf 9371999957110039068772) (lf 13893198023) (lf 13893198023)) (node (lf 132507192090799) (lf 891809488611885104) (lf 132507192090799) (lf 132507192090799)) (lf 123154362793995))) (node (node (node (lf 303109) (lf 125353386082376) (lf 303109) (lf 303109)) (node (lf 12819226795) (lf 1080990365949755494) (lf 12819226795) (lf 12819226795)) (node (lf 122610245001371) (lf 1103509466550960216) (lf 122610245001371) (lf 122610245001371)) (lf 1121531563521933528)) (node (node (lf 3288473613) (lf 1117024658312331376) (lf 3288473613) (lf 3288473613)) (node (lf 11946770586) (lf 1117015865776078944) (lf 11946770586) (lf 11946770586)) (node (lf 1603338648727339076) (lf 738672807629848598) (lf 1603338648727339076) (lf 1603338648727339076)) (lf 3227943)) (node (node (lf 10805797013) (lf 1117024657037197336) (lf 10805797013) (lf 10805797013)) (node (lf 1035941177349128326) (lf 9150593983432754987092) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117024664621465828) (lf 7969786163542802956324) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3375461)) (node (node (lf 1026915284114751620) (lf 100067101556790) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5839151123) (lf 1103473178103300116) (lf 5839151123) (lf 5839151123)) (node (lf 9372022478413690945710) (lf 1044943977549987910) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 136348502523928))) (node (node (node (lf 4899151889) (lf 119855827861590) (lf 4899151889) (lf 4899151889)) (node (lf 132504104607889) (lf 100061330079798) (lf 132504104607889) (lf 132504104607889)) (node (lf 123710025195727) (lf 7969885229540465754124) (lf 123710025195727) (lf 123710025195727)) (lf 140204243271870)) (node (node (lf 1812127763) (lf 11543429144) (lf 1812127763) (lf 1812127763)) (node (lf 12819292319) (lf 1053958868151468104) (lf 12819292319) (lf 12819292319)) (node (lf 61029808136231) (lf 999900282413105174) (lf 61029808136231) (lf 61029808136231)) (lf 3522869)) (node (node (lf 6375596055) (lf 105565330522152) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 1080987063388209238) (lf 1663051) (lf 1663051)) (node (lf 130307900137643) (lf 7969786164642314584102) (lf 130307900137643) (lf 130307900137643)) (lf 3162479)) (node (node (lf 26940786663461) (lf 131954281644144) (lf 26940786663461) (lf 26940786663461)) (node (lf 1098997070630109332) (lf 1103486372645683226) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 132507124957360) (lf 972881979022901310) (lf 132507124957360) (lf 132507124957360)) (lf 139646432772107))) (node (node (node (lf 1155085) (lf 1053962168632688730) (lf 1155085) (lf 1155085)) (node (lf 169328146415636) (lf 9371972910223507357750) (lf 169328146415636) (lf 169328146415636)) (node (lf 53332689952801) (lf 828753600833699860) (lf 53332689952801) (lf 53332689952801)) (lf 3293449)) (node (node (lf 14295408787) (lf 131954281152536) (lf 14295408787) (lf 14295408787)) (node (lf 1597507) (lf 1144034160575987784) (lf 1597507) (lf 1597507)) (node (lf 9076870068535266394278) (lf 828753601236353050) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3260743)) (node (node (lf 10625756950164884619280) (lf 126450682888232) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 15839346884) (lf 9371999951612480929882) (lf 15839346884) (lf 15839346884)) (node (lf 15906676909) (lf 8191246172719034187814) (lf 15906676909) (lf 15906676909)) (lf 3449251)) (node (node (lf 11745452195) (lf 1026937274816561236) (lf 11745452195) (lf 11745452195)) (node (lf 53332287348809) (lf 1103490771497566246) (lf 53332287348809) (lf 53332287348809)) (node (lf 1859795) (lf 8560289158177139441734) (lf 1859795) (lf 1859795)) (lf 100064618528822))))) (node (node (node (node (node (lf 548869) (lf 1026920777309929483) (lf 548869) (lf 548869)) (node (lf 130304007577771) (lf 1144030865128407124) (lf 130304007577771) (lf 130304007577771)) (node (lf 66526426882073) (lf 134702523826218) (lf 66526426882073) (lf 66526426882073)) (lf 2007269)) (node (node (lf 11611021453) (lf 1144034160575987723) (lf 11611021453) (lf 11611021453)) (node (lf 11437512784544503578646) (lf 9150666024534118629430) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1585320401054597152) (lf 792714903646765076) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3260685)) (node (node (lf 47832447000599) (lf 123151745351704) (lf 47832447000599) (lf 47832447000599)) (node (lf 13624713411) (lf 1035953265466703944) (lf 13624713411) (lf 13624713411)) (node (lf 1908841) (lf 7969732118148251156512) (lf 1908841) (lf 1908841)) (lf 3293515)) (node (node (lf 12953329809) (lf 981901273039798312) (lf 12953329809) (lf 12953329809)) (node (lf 1695823) (lf 8855473106447699329120) (lf 1695823) (lf 1695823)) (node (lf 69826572574823) (lf 8191327237512327004198) (lf 69826572574823) (lf 69826572574823)) (lf 3416479))) (node (node (node (lf 1597575) (lf 131954281152523) (lf 1597575) (lf 1597575)) (node (lf 3154468903) (lf 1026943871886327904) (lf 3154468903) (lf 3154468903)) (node (lf 136354476007636) (lf 134703328395332) (lf 136354476007636) (lf 136354476007636)) (lf 17114783975)) (node (node (lf 1695883) (lf 1080990361923141643) (lf 1695883) (lf 1695883)) (node (lf 136352328261814) (lf 1117009268706312276) (lf 136352328261814) (lf 136352328261814)) (node (lf 15369789635) (lf 999880487445594132) (lf 15369789635) (lf 15369789635)) (lf 3195163)) (node (node (lf 1269787) (lf 1008926169741606936) (lf 1269787) (lf 1269787)) (node (lf 15369674949) (lf 1026937269984608340) (lf 15369674949) (lf 15369674949)) (node (lf 66528037642313) (lf 8560181050895361425440) (lf 66528037642313) (lf 66528037642313)) (lf 3359067)) (node (node (lf 15235080355) (lf 1117018059967332392) (lf 15235080355) (lf 15235080355)) (node (lf 16040845519) (lf 9150666053121420951658) (lf 16040845519) (lf 16040845519)) (node (lf 131407411994831) (lf 8191327243009885143088) (lf 131407411994831) (lf 131407411994831)) (lf 12886007832))) (node (node (node (lf 4630683653) (lf 131950455947336) (lf 4630683653) (lf 4630683653)) (node (lf 1450033) (lf 1144042959756312682) (lf 1450033) (lf 1450033)) (node (lf 999919527894007962) (lf 7305586270103599759372) (lf 999919527894007962) (lf 999919527894007962)) (lf 2089087)) (node (node (lf 3288604689) (lf 4832165912) (lf 3288604689) (lf 3288604689)) (node (lf 1432179319744348190) (lf 1144039662563606628) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 130307766132933) (lf 828753600967917590) (lf 130307766132933) (lf 130307766132933)) (lf 3522857)) (node (node (lf 10738679948) (lf 11543314472) (lf 10738679948) (lf 10738679948)) (node (lf 4899528773) (lf 9150639019429028773972) (lf 4899528773) (lf 4899528773)) (node (lf 1925227) (lf 7305766427282834440228) (lf 1925227) (lf 1925227)) (lf 3539301)) (node (node (lf 56628540153895) (lf 1080963977670688822) (lf 56628540153895) (lf 56628540153895)) (node (lf 14698569875) (lf 1103509461987557396) (lf 14698569875) (lf 14698569875)) (node (lf 62129454063665) (lf 122058139484240) (lf 62129454063665) (lf 62129454063665)) (lf 100064618266664))) (node (node (node (lf 1188989886728896516) (lf 126450683002891) (lf 1188989886728896516) (lf 1188989886728896516)) (node (lf 1080969475564880016) (lf 1144014369366540342) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 140202699612367) (lf 7305586274501646270484) (lf 140202699612367) (lf 140202699612367)) (lf 3195139)) (node (node (lf 10403111059) (lf 136350985551896) (lf 10403111059) (lf 10403111059)) (node (lf 140200551833759) (lf 123151745466440) (lf 140200551833759) (lf 140200551833759)) (node (lf 135805726957799) (lf 7453376400973216923670) (lf 135805726957799) (lf 135805726957799)) (lf 3211583)) (node (node (lf 14966595743) (lf 116561118134312) (lf 14966595743) (lf 14966595743)) (node (lf 14698537163) (lf 1117021358502264918) (lf 14698537163) (lf 14698537163)) (node (lf 1071986469458690218) (lf 101166210482214) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 3457393)) (node (node (lf 3288670245) (lf 119858310889544) (lf 3288670245) (lf 3288670245)) (node (lf 48934106488855) (lf 1103473179177041956) (lf 48934106488855) (lf 48934106488855)) (node (lf 811091) (lf 8560181070686570725444) (lf 811091) (lf 811091)) (lf 11543830614)))) (node (node (node (node (lf 286739) (lf 1144014369970962486) (lf 286739) (lf 286739)) (node (lf 97318390243469) (lf 126455380754518) (lf 97318390243469) (lf 97318390243469)) (node (lf 66526426865737) (lf 1103509463866605616) (lf 66526426865737) (lf 66526426865737)) (lf 8121147495)) (node (node (lf 1155205) (lf 1117015860944044043) (lf 1155205) (lf 1155205)) (node (lf 105015777091751) (lf 123158187999304) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101313184) (lf 7305766418486741418004) (lf 15101313184) (lf 15101313184)) (lf 3211535)) (node (node (lf 819742003734659206) (lf 136347495497752) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 14161600707) (lf 1144039658134208584) (lf 14161600707) (lf 14161600707)) (node (lf 57731273498665) (lf 7969741125347505913888) (lf 57731273498665) (lf 57731273498665)) (lf 3244369)) (node (node (lf 1008911880453079184) (lf 1144030862041055272) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7449747535) (lf 9371999954911015813216) (lf 7449747535) (lf 7449747535)) (node (lf 69826438324303) (lf 101166881570864) (lf 69826438324303) (lf 69826438324303)) (lf 3441023))) (node (node (node (lf 1335443) (lf 139650862661643) (lf 1335443) (lf 1335443)) (node (lf 7449468967) (lf 1117015864433901664) (lf 7449468967) (lf 7449468967)) (node (lf 1558297154224275530) (lf 134703462613062) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 2039929)) (node (node (lf 1433759) (lf 1080992562489983082) (lf 1433759) (lf 1433759)) (node (lf 16644571321) (lf 1008926176184107098) (lf 16644571321) (lf 16644571321)) (node (lf 15504007331) (lf 7305604289999667413014) (lf 15504007331) (lf 15504007331)) (lf 3178785)) (node (node (lf 1302683) (lf 1053965465221333016) (lf 1302683) (lf 1302683)) (node (lf 47834058006599) (lf 8634058127770183745620) (lf 47834058006599) (lf 47834058006599)) (node (lf 108807456308923179341512744) (lf 8560289137286418513952) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3490139)) (node (node (lf 1351717) (lf 1144042956669141032) (lf 1351717) (lf 1351717)) (node (lf 12396716473473078771728) (lf 1103466580496564236) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 140203773452495) (lf 107764488208452) (lf 140203773452495) (lf 140203773452495)) (lf 123154362794008))) (node (node (node (lf 13221601413) (lf 139647037456456) (lf 13221601413) (lf 13221601413)) (node (lf 11216124826914795094032) (lf 105565330669622) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 53332690001999) (lf 7305631306099873546252) (lf 53332690001999) (lf 53332690001999)) (lf 1720444884563509310)) (node (node (lf 11879456909) (lf 128649974317080) (lf 11879456909) (lf 11879456909)) (node (lf 12953575599) (lf 1144042961098489962) (lf 12953575599) (lf 12953575599)) (node (lf 9003074085041039229124) (lf 8191102048734865047574) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3211569)) (node (node (lf 2214846487) (lf 123156845821992) (lf 2214846487) (lf 2214846487)) (node (lf 7047028807) (lf 9372062998708729348180) (lf 7047028807) (lf 7047028807)) (node (lf 1630363545429098570) (lf 972867685371740196) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3457383)) (node (node (lf 100617059360931) (lf 116561118855252) (lf 100617059360931) (lf 100617059360931)) (node (lf 1531272257522515988) (lf 1103489670912180246) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507192107241) (lf 1071975470918910040) (lf 132507192107241) (lf 132507192107241)) (lf 9328721960))) (node (node (node (lf 221195) (lf 131950724382806) (lf 221195) (lf 221195)) (node (lf 1499315) (lf 981884780365398070) (lf 1499315) (lf 1499315)) (node (lf 1144037465621479582) (lf 8559964871516177481748) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3514795)) (node (node (lf 14161240211) (lf 1053942375476805656) (lf 14161240211) (lf 14161240211)) (node (lf 106115691323553) (lf 131948912230472) (lf 106115691323553) (lf 106115691323553)) (node (lf 128108608413863) (lf 8560181045397803286550) (lf 128108608413863) (lf 128108608413863)) (lf 3547567)) (node (node (lf 12819095703) (lf 128655746220072) (lf 12819095703) (lf 12819095703)) (node (lf 15772377291) (lf 8634085152666482901082) (lf 15772377291) (lf 15772377291)) (node (lf 15906726117) (lf 1071957877524906022) (lf 15906726117) (lf 15906726117)) (lf 3424627)) (node (node (lf 1400875) (lf 128654404042824) (lf 1400875) (lf 1400875)) (node (lf 103367511432038939215151174) (lf 134701180911652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023669) (lf 1071964470836330564) (lf 2023669) (lf 2023669)) (lf 131952938975243)))) (node (node (node (node (lf 1106053) (lf 116561118134283) (lf 1106053) (lf 1106053)) (node (lf 1062946280693907596) (lf 139649520484438) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 53332287234073) (lf 16443179088) (lf 53332287234073) (lf 53332287234073)) (lf 8523800663)) (node (node (lf 9961593105864873607178) (lf 1053967664244621323) (lf 9961593105864873607178) (lf 9961593105864873607178)) (node (lf 7010591510958326464662) (lf 131954281152584) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6913040483) (lf 882786896194338836) (lf 6913040483) (lf 6913040483)) (lf 3326223)) (node (node (lf 819742003734659206) (lf 1026937269984591896) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1613893) (lf 1080992560946430024) (lf 1613893) (lf 1613893)) (node (lf 66527500754985) (lf 101165807829024) (lf 66527500754985) (lf 66527500754985)) (lf 3424597)) (node (node (lf 3422871587) (lf 1053962166686400552) (lf 3422871587) (lf 3422871587)) (node (lf 6375989319) (lf 9150621013826612281444) (lf 6375989319) (lf 6375989319)) (node (lf 132507192090855) (lf 7305793455477668479024) (lf 132507192090855) (lf 132507192090855)) (lf 9060024331))) (node (node (node (lf 1089541) (lf 9328836680) (lf 1089541) (lf 1089541)) (node (lf 12819243183) (lf 1117018063457157220) (lf 12819243183) (lf 12819243183)) (node (lf 12765570287405265141786) (lf 134704670638160) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 206716307046488)) (node (node (lf 1187857) (lf 1144042956669141003) (lf 1187857) (lf 1187857)) (node (lf 12752142506) (lf 1117012567241195610) (lf 12752142506) (lf 12752142506)) (node (lf 1876069) (lf 7969714098252183502870) (lf 1876069) (lf 1876069)) (lf 3195173)) (node (node (lf 1794203) (lf 1117018059967332376) (lf 1794203) (lf 1794203)) (node (lf 12027736546106405347394) (lf 8412724220483030745172) (lf 12027736546106405347394) (lf 12027736546106405347394)) (node (lf 136905372803303) (lf 7969741127546529169444) (lf 136905372803303) (lf 136905372803303)) (lf 3440993)) (node (node (lf 125905692565637) (lf 105565331488822) (lf 125905692565637) (lf 125905692565637)) (node (lf 6107603027) (lf 1103509461450686476) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 108863999836230) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 126450682494987))) (node (node (node (lf 1237127) (lf 1053958868151468043) (lf 1237127) (lf 1237127)) (node (lf 106114751766673) (lf 1035933479626129462) (lf 106114751766673) (lf 106114751766673)) (node (lf 52232909938767) (lf 972878683977744396) (lf 52232909938767) (lf 52232909938767)) (lf 140204310257855)) (node (node (lf 1812111379) (lf 100067101294616) (lf 1812111379) (lf 1812111379)) (node (lf 140200686117047) (lf 1008922871206674504) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 891813891356016662) (lf 1892455) (lf 1892455)) (lf 3391797)) (node (node (lf 4228112411) (lf 131952938975272) (lf 4228112411) (lf 4228112411)) (node (lf 5973352521) (lf 1117012562409111638) (lf 5973352521) (lf 5973352521)) (node (lf 131407546245347) (lf 828759099599880230) (lf 131407546245347) (lf 131407546245347)) (lf 3441003)) (node (node (lf 1035923583015338118) (lf 125357211877476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119311307530389) (lf 1103512760656707606) (lf 119311307530389) (lf 119311307530389)) (node (lf 132507124990184) (lf 891817185193279550) (lf 132507124990184) (lf 132507124990184)) (lf 136348502523944))) (node (node (node (lf 1269899) (lf 1026940568519524363) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 1116992771199778870) (lf 1466515) (lf 1466515)) (node (lf 1843297) (lf 7969714097152671875092) (lf 1843297) (lf 1843297)) (lf 3211529)) (node (node (lf 1677893637) (lf 12885606424) (lf 1677893637) (lf 1677893637)) (node (lf 106115624272032) (lf 1026940568519524424) (lf 106115624272032) (lf 106115624272032)) (node (lf 131407143297191) (lf 1071939182068891670) (lf 131407143297191) (lf 131407143297191)) (lf 3162439)) (node (node (lf 1297054836638023696) (lf 5771952168) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 13624713357) (lf 9150621008329054142554) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 7453376409769309945894) (lf 1974509) (lf 1974509)) (lf 3375481)) (node (node (lf 11611234467) (lf 116559775973460) (lf 11611234467) (lf 11611234467)) (node (lf 48934106603593) (lf 1103478676869480486) (lf 48934106603593) (lf 48934106603593)) (node (lf 2023651) (lf 1044943972181082182) (lf 2023651) (lf 2023651)) (lf 105565330522123)))) (node (node (node (node (lf 1597573) (lf 123158187999243) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 1053962171115716698) (lf 3288719403) (lf 3288719403)) (node (lf 136354476007636) (lf 134706147819630) (lf 136354476007636) (lf 136354476007636)) (lf 7986667575)) (node (node (lf 1433745) (lf 1117018061242564708) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651826838) (lf 1008922877649223764) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7181492323) (lf 8191246162823429537812) (lf 7181492323) (lf 7181492323)) (lf 3227927)) (node (node (lf 5972893719) (lf 119852807929880) (lf 5972893719) (lf 5972893719)) (node (lf 11953940559313576148996) (lf 1144046255204073544) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 62129454227497) (lf 882793493264105504) (lf 62129454227497) (lf 62129454227497)) (lf 3408215)) (node (node (lf 12013838499) (lf 1080987063388209192) (lf 12013838499) (lf 12013838499)) (node (lf 14966972619) (lf 9150666049822886068324) (lf 14966972619) (lf 14966972619)) (node (lf 140203907735783) (lf 7969885249331675054128) (lf 140203907735783) (lf 140203907735783)) (lf 126452897726475))) (node (node (node (lf 565253) (lf 125353654517832) (lf 565253) (lf 565253)) (node (lf 16040452267) (lf 1117019162968784998) (lf 16040452267) (lf 16040452267)) (node (lf 122060489244874) (lf 1103509466953613406) (lf 122060489244874) (lf 122060489244874)) (lf 1121531563521933496)) (node (node (lf 5435957261) (lf 1144050653854679160) (lf 5435957261) (lf 5435957261)) (node (lf 104465551409306) (lf 1144037463540351072) (lf 104465551409306) (lf 104465551409306)) (node (lf 1603338648727339044) (lf 7969732112650693017622) (lf 1603338648727339044) (lf 1603338648727339044)) (lf 3260711)) (node (node (lf 10805797005) (lf 1144046255204073496) (lf 10805797005) (lf 10805797005)) (node (lf 126457193447558) (lf 9371954912317672259668) (lf 126457193447558) (lf 126457193447558)) (node (lf 131957033582820) (lf 891813892295540772) (lf 131957033582820) (lf 131957033582820)) (lf 3391845)) (node (node (lf 125355399856260) (lf 981884785868357686) (lf 125355399856260) (lf 125355399856260)) (node (lf 14698586323) (lf 1103478675661520916) (lf 14698586323) (lf 14698586323)) (node (lf 1974385) (lf 111063023091786) (lf 1974385) (lf 1974385)) (lf 136347495104523))) (node (node (node (lf 4899282961) (lf 123154362794070) (lf 4899282961) (lf 4899282961)) (node (lf 864788446912544912) (lf 1026920777310076982) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 140202833862875) (lf 972854491232206860) (lf 140202833862875) (lf 140202833862875)) (lf 140204243140798)) (node (node (lf 10134659219) (lf 123156845821976) (lf 10134659219) (lf 10134659219)) (node (lf 17114325175) (lf 1080980466318344264) (lf 17114325175) (lf 17114325175)) (node (lf 108203214782563847118798886) (lf 1044936278686892054) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359031)) (node (node (lf 6375858207) (lf 100060390408232) (lf 6375858207) (lf 6375858207)) (node (lf 12175256455500754599946) (lf 1117015860944044118) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131407411962059) (lf 855785095410728998) (lf 131407411962059) (lf 131407411962059)) (lf 3285391)) (node (node (lf 2751782949) (lf 136352328155256) (lf 2751782949) (lf 2751782949)) (node (lf 1098995421161226388) (lf 1103492969715548186) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132506990739632) (lf 1071961172301447230) (lf 132506990739632) (lf 132506990739632)) (lf 100067101958198))) (node (node (node (lf 1206973497100812292) (lf 1053962166686400523) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1499191) (lf 8855473083357955145782) (lf 1499191) (lf 1499191)) (node (lf 53332287299617) (lf 7305658332095684329492) (lf 53332287299617) (lf 53332287299617)) (lf 3326217)) (node (node (lf 14295408773) (lf 136352327729176) (lf 14295408773) (lf 14295408773)) (node (lf 4765294659) (lf 1026943867054456904) (lf 4765294659) (lf 4765294659)) (node (lf 8781695141208057757862) (lf 972878684917268506) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3293511)) (node (node (lf 1297089471455625232) (lf 128649974579240) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 13557596300) (lf 9150666044325327929434) (lf 13557596300) (lf 13557596300)) (node (lf 1941677) (lf 8560181054193896308774) (lf 1941677) (lf 1941677)) (lf 3473785)) (node (node (lf 15772016811) (lf 1035944474071318612) (lf 15772016811) (lf 15772016811)) (node (lf 66526963769431) (lf 134701315129382) (lf 66526963769431) (lf 66526963769431)) (node (lf 1859763) (lf 999917870841004112) (lf 1859763) (lf 1859763)) (lf 100061329932299))))))
set_option maxRecDepth 524288 in
private def p24723 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1df4361473b8efa1d0234dc7750d351a363c1868c8cc71e0c33147038f061d72377c7830e051b7637786dc8d8f1bbc36347398e761ce2397c73b0e5d1c8e39d87228e371cec38d47538ed21d623a7c7690e9d1d0e3b487428ccf1e2c33347498f161d4a388c78b0e911bb637687108deb1bb437a47318e621d823a8c7310ea11ace3af86b2802b1e1400a46f18f0a1bc235bc7850d6d17b63b985ec8ed71dc42f646678ed617b200ac6670029198e33180149daf030476b4f05829a3c12762c0591d89395603c8e549c9701e472544d18c0e13420eac05903a9075e02c81d683b301640ec420380f2080a31ec6050c790f7630483dc822b015c08a411780ae045a089c0570225044602b8110899f181c26744d38c0e134a26ac60709a90f8630483e087b718241ed43df8c120f7a31fc6050c7d19063028640867f016c19f434180b60d02730c6231cc138be1868e2e83b701640ed4ed79dae018a35fc16300ae1afa782c06f01ae04a2781c4b100691b3606186cc8d9f15ec32246c98d9e1b22768c15705063b421a1c05b06853c062b982169dff166433046eb8e621baa007c15b001d3bf62288a088e131bb43844efb8d021a963c186a480ff01b405e804300fd046606a811902113be60d88e188d27058c05a40978d26025a77bc5c507593bd637b86748cd301cc3348ee69de71b043a547058f0a1c12778c06112553bbe12d80b49d43025c750810a86e701ec1b94eed86a20eaa775c283001d3ba60508266810700e40414ee787120c0c1a583368d231a4404b4ee58e160eb2348c6911dc719e403346978d2e025a765c3d908413a9e1ec84269d2304740854e2188fa38823c3c6790e1d1db608e8eca8d1b1a3404b46c18f0e1db42f646898d121b02351c1df007a018a007c6a30e621b040e4800f000a3a42351c67d0d463a9a365c7310d953b8602b817102211aae0ab806f0d551bce3ba86f29dbf067410b47018dda1c02355c2c702521bac39886aa9dbb01341048edb833a06e2347c68f012d3a4e04b8e930251388604b83b11c421a3276cc0cf04bd3b5e75881769d33066c74c4eb380a23aca087c05702de043a76ac0b900fe0194769c6790d093b4606e81089d9f0ee422584309d9b0edc1e641f180e207c2362cec103da1b143bf4ecb8182053c0bb81090d3e1ac2764c25903713b1e38886ed0d151a2639886889d8b08d40ea46c58ed21b12761c3b708263a02760c60d0c653afe29a84fc9d7b1e34394c7870e51390e2418e430c691dee3be877a8d2b1a5404b4ebb8e461cec3c947158f0e1c5275cc18b05f13ade30b84510c9d3ad62858e188f131e2c3c48e7c9d67066c0dc46bd8eea1af2758c6b10cf31dd433c46cd83c600ec03146838f0a1a0a127c6cd049d3a76706873c9d1f12fc51ec5ed1d1e1cf237fc18b05f51ae604b80810d1a1e0c340466b8b0a28f2334c701012e19ac34b46658d721b0433286690cea1bfc74e4eaf8d22025a74ece9d00cd1bee3ba86fa9d5b0e7c23a4eab832a072a754c0dd1d3d3a9e031800302113a9603f824d0d061b3e3c286ce9d473a8404b4e9f9d3e025a34fc7750d3d2356468858511a93a8634f87750d213a7e3498e3502111b4e33486d29d3b001c19b469d8f061a7274dc03d01820474744c063012e3a2433a4e998482016414781d48d531d7c3544e9783622d6a74ac7830d711a9e3c286a68def1e0c37b4e938d4e1e1434746bf81be043a350c6a10ebe1afa748c10900c61a743c186748d331e1434c4e8f8f161daa716c07b1c593a3633486c08eab1e340e1c7870ea906ee0dd801d03853a2e12686cd812e1b34744c7830d191d9e1ec81008cdb19b43b34e878c1a1934707ce0f0c613a1600f803303713a0e1d184749c8f106c4744e118c1a3842372c59f0cb919c620a83a90a4e391a0d3c6710dc906960d281a70c053a061e7866f8e3618d433787808ce719cc3c44e7f81120e1273ec60d0c9d39ee3bc86d78f0e1b5a339c6730eee18d273cc6250c0a0a8c3204e618c0a398273bc60d0c6938c671880349ceb1c5c1e74e73809a06f2738c6190c9d1b7e3c586de9cdf1c543c387349cdb0edc1e74e6b820e0a1a3b7c76f0bd91c5e3be87169cd3188432e4e6788c63962732c7130e4f1e2c3934e638e4e1e2c3bb4e618a6e18f272fc18b09251c763c5871c9cbb0ae415d82750405396e17c8e5984ba095405a4e57811206240a34e55835608fc1014e53830e02240a34e518c3e1004727c10707e139362f886449c9708ec1014e498ae20dbc1be4e478c6239162408e438ef61df439b4e418a52251a71fc3f7076a0f3271ec19f033a0af271dc2b9057a01e40ce823d040538e616982b89c6f01ec1ce830d06e50cee02d833a9c6b1d7c35044e589ca13b43014e33814e02b401a4e31833e06843014e2f80b60e7419d4e2d873e0dca715c5d70bbe08e4714c3a7016931b66568c6d07ce327a713c16708d9389630286210c81388e06882f104cd38863c1870a9c3f1884313853a88df08e42dd433d80b60c1419e446b88de02c42354e1d8c26106431a4e1b8be6191270cc633097e385e3bc873f8f0e1cfa70ac5f31c2715fc3224e118c661934707c7771c1b1e2c3c44e0b8c22101c31a4b5d87f22d72704c52d082a18da703c6130c690f0e1e083c30069076e0d1823b03b5381622583b9085d) (q (ReplayFast.packedGroup 6 0x1e7e2268482886f0efc1ee420d841a1de4411420d9ede22540e1820d1eda228a106c1c3041a3d6c394806f00e610dc44586450be618243cf8f80886f070c1068f5b0e523dc4456806f00e63e9c43d87eb0c8a01bc03881fb026e2f62106cf6f112a229c28d81c30e521cfc1068f71115a1834317806d086e222c7d188551f1e0f7c1ee831707e612f431884950efe3dcc33688430a760ea42e485810aca0ddc6304fa39ede225428d81c308161fac7b98867062e2f72433c7150e7e12f42f383cc886f3dbc44a88a70a36070c394873f041a3dc4456806f00e63dcc7d188551f1e0f7c18b84bd10ce12542f3843710f60dbc2b58565087e08fc22e85ba886f116421b4fa39ede22547d1831b10853e8e43383f9076a1c541e64f77877e0f7a7b7c8230ef2070c7408f71115a01cc03885750ade3e944534e818c0e19125eec09107092ebe09b814890473dc4456860d108618d42018866841b208c106887b01e6191430488551cea103c421420d841a208e7b78f76841b3a04106888b0c8a1e7e3cf806b00de01b441187eb1f4604dc5ee8441175e0b44167845d010e02d27c1c1fb05793dbe106888b1ee222b4306807300e23dbc45185850aa61d5c3a9877b0f22192c2248f829d0303cc7b888ad0c1a0ecc1df885510ce0fe47404fa59146154e2c285529f470b0409b82b91f3b17d4322443383160bda106c43310aa102c0798f9d01e60834219885508163e8c73a887b00e601c424084491f4a1de438a81c3079e179c2aa88a31f530dbc21f4fa59ee222b42198855081639da7d1cf71115a0ecc1e788670e2a11443db4433841a3dc44568433077e3e3c43d88670e5211341ff87b78e6a1202219c20d1ee222b430687b7083218d43c087391f521202106c20d08321eda106cfa510aa03cc7b888ad0c1a1e7c035806f00e63e8c31887790eee1e0436b87290386383439c8f8f1f5a10cc327848310f60b040ba80fd01fe04dc0a3844505760ae413585ff04ea09f401a81af06e20c1c3f588a3041a3db426a88949f5b3e9442a87291f1e3dc44568fa9889211347cf887a9f473dc44568fa30a0e3dc4456860d0c6a1de43bb81c31c1a192c2c085c1114e3d6c2eb4fa7889a10ca7c7c06f00e60ecc1df8f8e9f4b03cc0398071081639d443d8fa50e6a1c540e183cf07a6179c18b8fa69f4b03cc2058e7510f63ea47d24fab8f0218d273ac06f00e63d5c1db8e750e553e9e7248fa69f5311f40ba840b1ee222b43068137028e012c31a80f31ee222b4306879f00d601cc03887790eee1c540e18e0d079e193c1d985e70582111415c80e304ea00d41b88fa78aaa228a7d2c40b09063dc44568fa388a2219a7d0c7790c691b3e30386ce9f3f04dc2204f9d8e6a1cdc38a877b079e178c31a4f9b81fe0f7a7ccc4a9094e00d27cbc40b079a0c5c1c24f95877e10fa7c9c07300e2154a777c2531ddd3e462f786449f1f10d443d4f8d8b4616847c5cf87091d3e262d180b49f0f06240c180b49f0b15bc3224f838af6122c44a83f30a3618c22acc5b70ab219127c0c87b1eae21527bfc25905f13df60fd85669ee33dac03780731ee2228c32286090bea181c42a88951eda208c3ad8e390e5e04dc7ab887a9ee33dac7b886450bea1fac7bdc1fb056d3de612c85da9eef229c2bc87ea9eeb06741014f738ae215ec4518f6d11293dc616988229edf15cc3f54f6d80e601c47ac4f6b8afe1faa7b4c77b0ead3d9e0ba82f89ecb195c15c4f639d9e3d863958f5f8ef618d27aec2d30cb93d6e03980710aea15b444a88a31eb312642aa4f57876e10d2005ceaf0016072a7aac075019a02d27a9c01b03713d46182833a9de73bcc26f4f4f86e60c1c1c24f4d80a206fa37cc6830df13bd619b8ef500cd3d2e30381be9e9300fc06181eb06aa019a7a3c4ab0ac93d1634a86eb8dd60b1a7a1c03f068e0cdc77a80649b37366c6cf83531b2d366e1a3834d1b350e0e2bf83829e83056c14181089e7f0c147844f3d817e01140404f0f8ade3c3a79dc03d00cd3c0e2598f0289e313c427a86029da31824322431186220c3c3014e9380e208a474946a185063b4435081c89e73168432d4f37846e0344177825e9b8738f40df4db5871e0e2c6e18db509d20d0a79ac6751e670e343464f3180720d44797c0651e5b3b4c0404f2b8ae215aa794c4a5099d1a4e02b86929e4f08443224f2582ae04a2791c2e91e4309bc15e4f1f8af2086278ec2d101693c6e2bb86449c5305cc7144f19895615aa78bc2ff06693c562cd80b49e270444018833a9d370e9c74d4e29848a38a2788c3a306813c3e252856a9e1b15b42b54f0b9d6205e2784c3a306753a6e32c8e9a9e0f0cb42bd83809ddb1a840e64ee586f6191276ac6050c893a963468ee49d3709142dd4e91874a0cf23c5c27f05491e1617f83368f071c2c1d5477d8ae219123bac659048a0ba23b9c4cb06591dc639185ec8edf0c14196430b86160c24301429f82b21a320eec739090102f611081dd008702f4021876e852f0a5c2fd829e8edf01b475246b980da1ae2334c3910cd11da60a78e9a8ec30314776475f80da3b5208cc14f02311d760a78e90810701b4041475980a206e2094c06f025104ae037812a86c301cc1b0435f80e60d7a1b1c07306c5020603680808e9b1df43b747418efa1d32390c77d0e411b8e3be86e28d87) (ReplayFast.packedGroup 6 0x2a46e58ced8c821ed6310847283bb345c3da81dc98e331c408e812118c931c6638811b1961333e011801702011ed605680a908e51cce08d8cd883bb0774054809b00ae371c31d86390e66063c1518cf31a5641d2399c1dd1b8e18ec02c80570f6a1ccc66747b580b604746888d2f1a4a0d3c3e6473380b6015c67d8ced069e07943e641dd83ba18ec68b80ad015211cc6e3448580b636ea0eecd1707e61ebc3e187330f6a1e943d3863f0bf61eac24282c103b912163d782b905ee049c0ba8485026e1cd43d687291d9d07760ee8e708f6b189431f47338f5e345c3e183f3002e009431c8d350e661e940df907d20da1ed430a81dd0c9d1cce3e1907f0c32005c01281bf037241b42be87b509021ccc706864b0b02161c2ec87b8a0ff186413f805b00b212043998e0d0c96160428187b51aa2161c3dc4d359a6a1e820eec1dd0f2541f602c80571b1f0b046c7507b823a04846344d8380b601642cf85029a2f345c31d805b00ae1f241518d830f9a41d4674834f19e941e6836832ca0ef0a8c83a4d839a2e18ec3e482a30c4234ac83b4d5b820e20ca695c017004a34d40df906d00b2015c03087f91082071c6c18ccb03d604746ad82f11a5541de3108059002e00943d487a51a6a06fc838906d1b063c9e0e387b48f933c9c3e4507180b601641a781e51af13c9e40880610f4d344602c8d1103ca34ba764c05900ae0b7c6c7c26f054134ae02c8d0d03ca34aa6a8c017004a3b241524d3580b235440f481e51a69354602c8d8303be354268bc6210c7e181479385370a72345a68ac05b00ae335c08e8d149a2f02a404d805b1b6e363c0c78d1720cb1ed43d483330f55363e02c8d6700ae336400b802520ca41d40f181df1b1e350412c81bc9e4f02ac04d805900ae33646b3907120ca41d40f181df1b1e35047938262a0eb1e843e881070f8d34e60f181df1a7141ce3fc81c7108141c602c8d67015602a404d818f04ce345c6c7906f83c61e8268bc05719b2047468b506d80b601642518500a0d7016c0ef8d3ea0d3016c0f18d8c8f6f1b043db5067802e00940df506580b2015c16b8296a0c703e47b846658cca072a830c26f057105a60b48110a0bf064c11781caa0bb0eac771cee30e1d416e1d28342a0b302c4050818ea0af028404f86590b791c1e314865c834b06940ea459186c216443988706a0ab057434a5051813602641838053006921be0c6848e90d71844309860b14ea21ac5aa845f05be197a435c6110c2629d416f86110c16184c3078b6314ea197c32e846508c616c42d2826f085221bc4359051056d414e3a9872ca0a302d48288203011615fc7a78380a0a300bc0e8904f82220a82826c05903ae00ac05a504b8ef21cfc25e50498b3e411e313865aa08b183c31850438c4a14fc31e5041863640fe24c84bca07b18a416b865e9cf7146c81e8743097e17842f486331cf609f281ec6d90efe09f42f286329f4711347d185e70bc6153c3aa864a9f4711347d19036a077183431850398812147418d886690ab161424c88550a9d40de226842ea06b126439e87490a9d40ce2c1849f0a9d40c62bf8091042d3c6603d80791e3140be12385caa05b35841a38d62a05735546b2854b1add40a645585130fb5409e38e83f09e0f01ec03a802d00323c1c1bf46e58c4e1b92812c0f3079d408e03d807708854086311863ea03f041c66e501d8056075280dc5ed20331c6c1e650178202052280ac5810c9940362bb900ca02701d400c8079005606fc10c50118a4638627fac07500f209647fa500580ea01dc802500f8b261cc434a500d80f601d41c0500b893212fa804c07b00ee117c22150078a5218ca802c18b028d400e28f84bea00310347364ffb80f601dc7fd4fff876a0fec1e74ffd80ea01dc0a34ffb877e11127fcc4e30c053fde03a801900f200ac3228f4b04313fd62bc82169fe711342184f2f80723cba35fc07500ee051c35f81489fe31d343c74fef8b32176a7f2c23b0346075a25dc35503d212ec4bd4235846a3f927f6c5e10bce0fba7f5c1a90356180a7f4c60303560af27f3c071043e1a527f2c19b03ad3f8e24484729fc3064c3314fdf81a20bc412f439380e60e4c3464fdd83d635b27edc6150c993f660688fd782ca02d21bac3750c893f560688fd382ce02d27e8c3a506813f3e17882ed1b293f36290851b16251e263c487769f97146c2628fc99c2e18ca261c49909853f1e7db80b500ee0af27e2cf690aa13f0e2e5866d0efd3af675e84309f830a943204fbf80a20402094c15501ba04a27dec23704bd3eee3c383ac9f7302e40414fb780f208f405a4fb5802a19da7d9c4cb037d3ec602a8034895b12b47d7c62b0c053eb612b857f0116085a364c21f049a1b240f84ea382d2039c08b430d873a0c32086c14f1d4604327d2c2c103de0ada7d1c72f0f261cb43a985850a9e09a62f0864a84c309a404f82609f1f0b342c7c26f056d116e22d858f0c953e06048814a9ee7125c25f4f71876a0fd41e74f6f89be3dae388873c915b0ed44564f5b8e7e12fa747c4971d1d31861fa84511d6e2f6624187390f2522b61fa8eb7079e1c5c3c748a98b0a1932453c23d05d1228e1df83da912b15b4322430d861a0d0a445c57d0c8921ee3028e1290ab12f4421c73b0ead208e2b986448fd70de4322420d841a22a43028f6b0c89))) (q (ReplayFast.packedGroup 6 0x1c742f283ef07721eb422f87c30c9e08b477581df04f906660e683bb0a06329c2448d1f11720fcc6678609083a0f643d586450f7a18443ca80c100b6016402b8daf1bc233946ba834f06660cbc1f48ded0c621dfc3bb866d032e066411782211bde17342e787b89b5f18441a583590c621de43bb873f0e3a3fb425e857b0f65347e02d8c9f195734741a58d1e994f329c1a58c9f1bd5329e02d8de5193f0f646674c97804e005c367832c9173008c00b876700b6015c64b834b1bca338c24488b8992f37ac6728489023a347a05ec05b028602f462e4c7b8506375a63ac05b00b235ec420c3571af113066a683571a950d6e1ad835706b237ea1adcdf306b637da0e6c1cd0777140c63d41cd839a016c64d835906ae0d44062884100b6015c6338c9f193a1224639811d1942322431d805918fe1ef42118795064e1eac3d986110c621de43bb873f0e3a3fb41f784c107760ef401e81931f6a1a8a0e6c34b069e32a428181cd18e932460f187d298eb0d1c1a58c75192d31ee3d780610fa531d663a8d1518f531d602c8c8103be1f4a0e6c34d069e0d2c2818057194e322c652863b091231d4060907b00b2320402b8c690f561e543de833307d20fb419786310eee065c0cc822f045a32ac6488e871b5d06660a780970d2a1acc746814f039a041c0be41978332065c3334ea78c62199c3bb450388ee140a004c6fd0df638d475780090215360e25184d09ab733143224ccd8a8a150c25184d4998b02ac04d85d50a8a15f41314503998a360c2838d11199a0d346ad85029bb301646c0822103be015c678811d1a52050c0218c5e8a0733341a683471b06140c688801300b200946f48dd91c8b132c7a64dd98fae353c0ef8d80999b004c6668d1100b637ca6c1c5031a22016c6c18dd906b60d546f9801300b63a9c6f04dd980b637da6c1cd11068e0d3c6c18dec9b5f19643e14d83869a004c2818ea7069e344470045039a22360c281834f1951140e688805b193513fe28185f709fd360e688805b193634441a3834d192e36bc6c1906718f5360e28380591902077c0098d829b8f02a404d818e9b5f016464085070026132c63d81df1b071f5c6adce450c6d35466db8d35868e36ba3b9c027002e1dca68ac4cb20cd34461a8835906ae0d2c1d4801300b6109461888998c8a1b3c44c45e58bd617941f748b9823a3472457c05b00ae32cc08d8c72913315dc45788b91132126482586369a1f1e5c3464cf38c1a192a676c1df0f4133461b78564821b0a0c116810c999b105420b87bc998b004c2124bdd8afe2f72452c4d70a852046176818e8f8f004c21344858c4e360a0eec30306bd004e054809b03ba1f1c24280131022063c1a5863b00b601646b18d15114a1e8429c906720d52226137829c902312144084013890a222440840058026001477a48898152121404d8889031e077402d805706b20d2c677811d1a4d22be2bb8571115d22260ee87a90c0a222432247b58c4218fa242c7b50f5212143da87c70c76077445288890bbe09643d144858f6a077402d8017004a1ea445284850a6e14e43d090650f6606fc0d88d3e998700fc032831f0de219da65fc25905f532e61a88ce2911315dc452484180b60d2c1a88c948f6b1f1c3da863b03ba2104444834b06a2016c02b8cd71b5a046c1ec8c8891131814322857f0fc9210621087c6907b0d2c1a88dac8df31be404047b58f6a202631282a30c7d1ed60ee8809090a0d2c02d805706b2018483b8cee890b077431f87b506961212404c7f900ae356c30280ab0136016400b80250f9a20246638cd103d607a46628cb91aa2098c44581be9013015c00b80250f9a071c420862320da20f40df81b103ca330a3e3c05710be1f1c4448e79101218f43d487f90f6a20cc0838cf8901333b44448e790f8e217c0ee805900ae1ea43fc8cbf1012356c6664cbf99da222442f8059002e009468881bf197e343c69b82f103ce357265fc1df03c632fc1788d3c99db1f1c3e6488990221f1e42f81dd1b8e33b43da863d111239e402d805900ae0d2c7938ceb1af60bb469a8dd900c20a0c3e348898152026c02d8059002e00940c7834b19e635ec3d088a503be14e44444f2780b601641a58cf31af634d64528e611a69371e02d834b1bf133ce02d8057069633ac08e8d22914b1ebc1d487b8911306fc6a648098a6a14e46798889075220240e388a4947b09b451e4d1785fe3d0a683c05b00b234cc0f38d5899e714d483941dd9a2e33cc0ee8d0710be1ed43d080ab0136005c0128dc703be078c31e8d4f1b4a06fc29c82669b8f01646c04d078152345c04d818f03ba217c6948057023a33c265fc057197e04746834d0f80b2015c666811d1a1d345e0ee80591a2e217c6c04a3d892e3dcc30e8a3c9a2f345c42fcdc71e4e217c20b88329e4f1004202883a9b8f1ebc3d483fd0f5534be20487a89113200c0e388888f6b02b405487b49a2f345c67981dd00ae33c415180ad0152005c012847320ea18840f181df0c7a36946a782f1037e34a429a811d1a6933ce0ee8dff00ae34bc6794d358f423c9c3d24d2f9a4a047c3d783fd0f5134ae2b885b69a4b1eac3e880611065345e0ee8ced00ae016c02c8dcb1b7633746b583e70c82188c31288650ffa071c3e84ced815a02a46764d11815a02a402b8d11023e33b466e4d11815a) (q (ReplayFast.packedGroup 6 0x88406186cd02ba19d434e86a50d1a042c22b812b0f5a04dc681448d8236016c02c8d7f1bee368c6fe8221018a1b340ae8f34889f0d5402d8059089e35fc6fb8da31bb6088406281e31bdd113e02d805906b241c46bc8d9d1bae08840618dee86ab016c02b8ce906b233ba117c05b0366016c0bf863b084a04640c58003045e046c3d3422f80b6015c65c8ce88417016c1058645194e1232105c2f1077506ce0d9835106aa37da0d9cde106b2379a0bfc17f06ae0d4c6f0417f9bc60d446f941198006016c08c817f1a26082c0d9821300b62f8c32241b380b62f8c055809b0366349c32285d504c5082e02d803b189e02e410586850101082e02d8c4f0172015c65980d500b2342c07988af007619e434d80630d4603ec0f28d050796349c3b98d1d06a234820bfc003023205fa0d9c3591a4105fe02d80571966035407988af00b2342c36686770d6e1a6401d80fb0796348402c805b1a16078c013801706a20d646558d270ee60cb468284b7032606ca08cc00300b6016402b80c102420464105814f199233a4669822f0d9a19ec359817e8417000c09080c10076016c02c80570d3e35e46748d9d01aa1b340f182210cea065434e84770eba082c6f98797089d1a7e0018121018200ec02d805900ae0d441ac822f02f21ac433c869b00c617343ac86cd199235cc34f8d7e8eb3016c02b8d971b46334c34fc77301aa0f2c07d469780b601648348d628233000c02d80f30d2e046460a883d1dca052a08cc697045e0d641ab8003024203043cd814f0eb20bac0bc86b10d3e1e2c08c422f88ee08ba3acc0030d2e0d441ac876d06ae1e6c06a87588edb016c02c8c7517fa1db46bf479b80b6015c5e88ceb19de1db631d8d5a8eb30484060803b00b6053c3b681771dae0a0c35881df1baa376c34d8d470e4703ec1e587728d2f000c02d805900ae36dc6bc8ce901aa1a5c1758c7b0ed91a5e07980ab01363e0412f444f829e035409080c1007619d433b867b0d3a1a3434c86b30eba03ec0bc83cb08ee113c3e343ef8c220fbc3918faa8b9b37ec02d8d0703be34ea1adc0c102f108be23e8d10817702ec040420b87ca0ff42018013111906662ea8e228007000c1ad822f00b612343224195823a3c2c0314003800606541a8822f0d2d000e0ca835506a20d6c02d8df70b9a000a0cac35b045e000c0cc805b00ae36b464a8c2519c605746f080c5071a0d646f3863b0f361f4468e8645032a016c02c8d73198a365c0f182210fce15dc45281ca832b016c02c8d73004a06540c98d8b1a92082c3ac47e780b601646b982210d7a3abc036814318b11f462248175091d1e6e02d8de106b2379c31d84248ed3128c26747678efe18da1adc35b00c20d2c1a38199045e015c67283eb0fa11a5e02d8d5086b70664117834706960d6c260c3eb0f550d6e02b8ce4845f000c01180170ece13040cc822f072e0d6c653800300ae0d3c6548c6902ba1a5c7728c448d2f329c31d86971ab6321a34bc0b90072016464082210d7113061a5822f86b6329c18b800307e6066402d84c119360d64650863b045e0ea444c422f80b60d64650822f0c76015c633815d071a031402c8c7f0f363abc34b86bd0dda1da41d785bf0a891da62658c7903be064c3b481c918e609fc14182a905da323a3cec193039108be02c805b18fe0884116822f190a323c65182eb0ba622e23cdc05b00da01cc62183771931130664f800286b7000c02d8c9707b232241a58c8a821b0d341a98dac817b184431a4003833204343f3805b00ae000c63a80bd06ae33a46ce83e510bd02f602d835b18ea112402b80251be6367c6758351071a078c1108de31c8a130424580bd1a4611f43ce87688007016402b802506620d1c1a6834b1bd236046788da51c8a000c6ec8d4e80070e5c0ae83eb0f36030c0f182210d1a3a8433a800300c5317e340808090bf078c3e8410d821a1f9e02d87e7193a0d5c64d47e7869a0d2c652410d821a016c2f2c5e5069a0d2c6e245e59b720d5c6db410d83321794086448d985e07361a88c24821b112432281cd091a04341ddc57711710cc61a68330821b0bac1dd839700b2015c1a5834d1a5236046788ddd018204741f5879b02190eee02d835b198a39e442f8f271be50cc61a5834f1c010736054809b05e2122c0c7419981560eec0cc87e706960d1c1a687a3039a37142498f1b1c4507363f381cd03320cc23d1cca718510cc61a6834f068e0d2c02c8057004a38046c08c371bd233c46d286451c8a030c0f18d4f007a15fc1bd8c5f0f460cc23f3c1cd0776066402d8057004a0d6c63a87e706a60d5c6f08ce91c8a047c6768d4a8fcf31d402d835b0156015c0128db919d637cc6188351018a378c72284931a9a00f432285771c46367c1ba857f06f608846f88c5d07121f9a699c2271d55314e6fd80c300b601646998c53007a3a360418ed300c537ee12381e31a0d37be0ad8eea8fcf1ae43d1c7a3020a1f9a6f2c7891d8136be2bc8644866308840c986b901020cc434286bd0395347e310863c994f009c00b86090c0e0cb245cc0ab0136099a2f2c023002e182408045cd8c7615ec2e645cf826e41822e6c5770a89140e3148ec883330fcc1dd81cd00b6016402b819906a20d541a38ccf083a37d46bc8ce909123484060811d029e1ef43d586110c621de43bb86d71c1a) (ReplayFast.packedGroup 6 0x10241fa8902917306740df48af847e16e20cac0c103291646062905c872b0e542c848a582ae3a4a0ccc50903311a8611686a08cd3031433443338ae60cca44cc5851f4522362858fcc90bf02fc040481d846e3f62401c1671fc51f9e05f8f308faf00e43af44c18712130205dc04101751f4e0b181108fa3039c0b447c78a123dca3bac1730ee91ee62b08e548f6704dc22147af826e110430082bc8f470e9c11f80b48f4317ec15b479b848e0be23ccc7990fd215bc3f647998afa15cc44b47978ef618ca3cac18b091d16d609b85b48f1714d431f84fd09f6090414783a31ea2134c3b9c19b03a91db62bd876d0afe1fa23b6c76d0afe15dc3f7476d8afe15c43f68f6d09321d5c39d87410f891d7613782988eb303e47ff47418362400a399c6271eb91c8e2c086cd85ae1c1a365c02f003606fa35bcf690c691a7e2ff85008d3312942b784d0800b030c0024665874208fc2b185b6800b001433245d58a3a175234bc34b03651a262c38585162118e631584a309f517a62f485110a5225f22f4c9830a262c522f2c5d5161a14a44bd45d58a56149c4d344578072115a0e4c193045a07220dec19d037917364a08061136916d61df84408b6702fc1c786b889ff1834707864a89830c041af448d89d2416a242c1a31c95115e05c8e8c889f15c4258836d0ac90fb6068825f1b5e099a1ddc5b3016616d2199c1fb04290cc62c3864d0f1e1b8c3a082850bd2137a0ccc4971ee6161c7b7411987f610042038b3c80bb0bfc1c580451e7a1ae434281050df60cd2021cd2f0f5d002e05680ab0aee34aa001c0570086002c001834d069633c2001c0430016066402b805d000603cc01d834b069e33d431d8119196a41ec0058043069e015c1a58cf50332329c1988d5b19a90cc6005805700860d2c02c906f1995046631d805700b2332c6538d15197a077c0c9811919aa030c11086450aee131c29d837b09ae31240e586890101066602b834706963392005c04300b60664199834706960eec0058cab09120fb46f5400b83320174021834706960d3c1998ded0c760cc402c8d750006046c0058d5b1b310eee0cc80430006046c1dd43ed8006046c260804287770fb421243338332017419983bb0c76329c1938f1b0a890eee0cc805d066618ec21143338006046c0cc804306660eec20e83ec877701740cc83330c72010c013801707750fb62608012877741e4832433383321ef4211833303320fcc021805b00b21eac193906507d60fb43d984ff0a421604318877f0eee19b4706864b0f8612142e487b886ab19cc32543338696010a0f8c1f10d963f9a197c0ab0136098a005c14f0182035436681e3044219d433c869d1d2a1d74199832f00150cc66538c26823302ac08c41998332010c1a5834d068e0cc43d1800300ba02ac2498355023236921aac0591b02046c83741998006046c02184c10332000c08d822f80261ef2105c1e30fad0666021834b069a0d1c6f480591b020cc41a7800301e602b4054819907d60fb46ff863108da1e0421b87390ee6353c0ef84810fa50666001811b0f5504660cc864480bb000c02e804300ae0d2c399405f85061ff202ec05d00be1e8202ec043069e0d2c02d805900ba35446b38dc90d4634546a0405d80860d3c1a58dc900ba046465383748233000c021834b00ae336406a80591ace19dc34c8675007636fc03983031fc21c8c6a0409782ba0fac085405d80860d2c69a404380b6010c02e8063907a36da02ec05b008601746de83591b6d0176001805700b6010c66b811b00b2358c00b80251b6e031402e86750d463ecc69f405d8086000c02b805b19ae046c06a811900ba36dc0628063091236ec0ae838d012e3054117820b1b1908be02d80591ac6078c1108d0e80c7010c02d800300ae335c08d8db7018a01646b180631b7605741c6822f1b1a1a5c11086cd1a1e19d2117c0430006015c02d8cd70236035408c8db7018a018c6dd815d071a025c60a820b85de0eec322409780ae016c66b80591ac60a5c6d4822d05061e6474f40638086016c08c805719ae36dc02c8d6308923444031809705820a0c14b8802812f016c6c68da905de2072031c05b008636dc2248d1100b232446b1405d80b61794021c11900b6082c021805d1b3e0d5c6ce405d808608bc65380031dca017408d80c30076016c63a86cd0cee1a0c0408c5b06ae317202ec05b00ae33ac1ab8ce8808708bc0018119041600ec02d805706aa34542e68063023601746698cbb089e33840218c47012e04fc06b8cae8087015c02d8059023633241108042812f015c02d805919920884674813f08ae32bc354806f02ae025c1c4837719cd115e02b805b027e3c94657444f80ae016c02c8cc91a2a32ec0c982210c76329c22b827f03921aec34180811dca311a031c0030232082c02d822f06aa34542e6863b0076015c22780c500c619d434e848d20de334c06a8f411f9e36546e38457091209fc6d0815d0211123602d83551a2a18ec105803b00b2015c6648d5901aa015c02d8059199203143ca85cd00c619d434e848d1ae2088c0ad868d0712314c1bb8d76891b015c02d805919920bb422b8dc704fe1224084815d1af9115e17682a8889f046402d820b00b235e48378d9c86ab082c02d805906aa046c06a8795089e0bb46e38489091a0d646bc8d9d1bea)))) (q (q (ReplayFast.packedGroup 6 0x2dbe0d8895a96bb11443254b5b82720b8c2208b518bf2197a5a6c4970c1e3ad25a5c26d0c3a199a5a4c26f0c560a7235bcf8f03de1ada5a3c089202d2d167d2864c967f14848204b3b8c42196a59cc5810bad26be30789ae8a7314e42eb4b3587f2102c5ad4ae3816602845714b2f893e16342a74ae384be3252568c4a30a66134255dc1b11ee52a762fd8e38935f142c319499b85be18a432f499784de12b24cac6010571263e09b8c7e8f431e8432f49879f3a0af241dc003107525e63118504927f14b428a89a2926b105420c8908925302c417448b588a22d42434c3291f35212e3068f5e908b000c42746718006212a332c003108917364348451116914ae2058ce90c6d12f65678ce71575121e64481ef06ba12f4338852b090e17343328aa51552154c3ab877b1d82149c54445cd890e14ac33881ef0cca3a041ae85cd1a0e3d644948553158d24a61ae8f5915a2183468a89348b9b2ad455c8d051561121e2958671012207bc1ae8ccb0f2a173449f8979090e183444c855312522622243cb3f131e121c3ab877b1c122b8a243c5550bc2179c8038ae30ef21e0420a83a90e521ce42438d21086925e649f8b4d1676262c2268adf082a349c704493f96622cd44c3860d0aa624a63ab877b200d17363ca835d0b9a341c49485530aaa1784497840b081e2c12497c09119dd24a604889290c1a2d7467749299726335407c893e8b9b02441ae85cd125218342a987570ef624bc2059007132924be81d85290a4e25e2494cb75133a102c2948c430c6d1736048835d17022dc4306840b188618d2295c6710a56173476a8aa68b9b0d746658ed50f2a2d3c5a58b3311322cf2295ce810a5619c40f7835d0b9a24a46838c450aa63d645614929956a2ac455c84990aa61d5c39d874112d117360f7835d19422adc683855509322b12295c67103de0d746658ed50f2a14ac68385cd0aa62e4466980f9127917362e68b208a572dfc5c18b731336154c2c281c30ec62bec1d4852b0b911cd6136827c8ce31cd43388aa30e6a19c44948665159e183468a88fa8ccb199467049298e6a2acc338cccb0f2a24a45a28b2f169219c459c492981221e541ae8929125e0edc2058ce719d22ea44d785290c6d24a65bc8b7d16de265c30690070ef21c5449480f919c6323a497ca9d125e183468a4b01804e33b254ec795171d1cd654e8b010e6a3b545a347358e6a3b545664735876e0d7476a8bab0f2a1cd45c64b019daa2dea54ecca119962b3225ecc89012207bc1ae8e8118b2340c5808d13153a2e746878d1d097a2a82693c7790f021ca439c8fa7090634860938175028d12f60f784990aaa1d5c39d8bdd0bae0c5c28384bc9a3b1834048835d1a0e339c7ac892d9a2a33bc1f9848b125933be1db8cee9a2b03e47614d0f95520d746838c458aaa12645634b9d9a263b545538d1306ba341c7ac8ed501223d3c1b28bdd0c8a24dc07c832d055e014c5e04a9d9a26340c7408b9d1a1e2a7430681ef06ba34545ee848b0bae0c5c1f98507188934560f7835d155e2ac420586b789321adc2aa4d139a063de2687cf7915712e7676a8f79156d2c066448d03012231646878b011ef22a8a580ce8101220d741db8b011e9e0d945ee848b062e0fcc1e6832d0e26014c3938149024e3d5a580c3b701220d746888b9d0c1a339c5808cee973b02445ce8b8f081633a431b8523135d34461db8ed506ba2e345d58735889a40dc39587290e2e1cd46888483079e05d40798f809a23103449d4d0f9a063de45594d0b855e2faa621c77919d2070c6214d058a363412683c3b701220d743ab875b0e2e1cbc7ab8127029203cc67183d09a0b338c42a466581220e841b98031003e405c15a86649a070e841b9830717b9316662c8ca5056a0dcc0a48cf58062007c0804cef8c6a1de438a8729079e3d5c0798127029133b6056837299d70c541b94ce98ef21c547cb4ce7876e32a439587171f2d339639787930c95338e18b8bdc99c319142f7865a99b318342058f61195119c6306844d0ce22b72639cc730f1d2c062078b0099af14448224b5d88162d7266ac3b708160f3c38987271c0a2da2669c3b719521cac38b83cf08122c722f5c5eb079d332e16986649993146c2e54cc5824e32f616690608f2f1e5c3ab4cbb8582049c15c4caf8a6a128c65747698a6a1da265cc6150b0e192a65ac4990e8132be31184fa995716142c68b1283670d3c0d94b878b0a16345c34b438b0a16345a149b5881a26d2650c6050c42196c1d0837306260c546504ca9876e40da64cc3b7206e183464c4c458c1a3112653ce65079932967c88f389947219c3bc4ca18c42180c158865e993f0b8c62c4c9d81963a9264dc5231df132667318632992f058417c4c958742176a648c23d1f1519be33783d2991f102c1e94c8b84ae086a644c1371c2a1102643c7890c6932162c2851b09fd320618d8e3e98ff386c2204c7b8b0a3a1a63cc055070919ce3398eb68f23154c2c287530f22193263ac1b709a931ce3bd8ec098d31d343ab4c678846122a62ec5871fb5316e0b080b498b33e4432f44d989b213fa629cf692089313e3068e1898930c6c2614c478466099a622cc450ef218c2622c71503860f34621c5e70aa9309e7b485528ccb198432f86270cc92ff615582f697c7188432f4b118812102c1fa8af0936b) (q (ReplayFast.packedGroup 6 0xa3c15b45cd8b9a004a453c2bd114e0ae26f3c2df19752e2e2c18b8a9bc7161430c864a9a270b4c6894de185d239726eec77f0e9e137a6edc0f92001376668a88d89baf128c2694ad18aea2b426eac0f9121d371e2c285c89b7f181c2518fae9b5b0edc7f94da59b4a24c26c6c40b1b1936a67e286329b4b10342088b02866318641984d9f84da184c1424a9f9b3e2a7a6d1c2b90576365413a8d789b4304046934d9f882a2a22498c931121e102448e4d9d9d6e39c453b4b7981462de26ccc39f08e5365e00187a89b2b01dc0108d7096bf149c4684b3d9a5e0ada0d6c025035a07f405a4b11967a2c446ac8119923a04645964b3d967a36345af4d799af2351a59ecb25167a100c56b4d8d87f2103c573402b80ee00ac5c8400f99b635a46c88c8d1b5608b4141811b0186003a5afcb0307ee2d7a6c5c111052d35fe31082d31a0639a41d3846d1a3b028c68e4d7d893e160c2a84d798156080a693cd27057205940a24d77856e0be46bac2331ae7033c1314d7185720aec03c8d2e9ab701dc03c82ba9ab310641ff84151205354604c80a3031e3ff26a3cd2f006a35060998b9082d3323c09981689a1f343c203841b15cd343e4838403124105a664781691a1d34fe050846c9a77288c7678a149a5f09d413b803494a718d4309861114a5344e15d82b900f217ec6894d2b816602841314a9d953a340a694c2d317f9349e0a28149019a063a690c233040534760b68b789a270b4c72e82bb1a2308fc32e4a718c22184c5384d0f84de0b7c3148b9d0541341e23683a70cb9341615b87b90c05340e169865e99df16146794ced883210544854b818bc60b042a8843103de2e02673c18705f133862288aaa87ab17e41ea863c99b30b34137904e99ab3f0c7604cd38a0213f4665c3a506752de605781731cb912860f78b7888b711441ff84fe83e3161430c8ec11c221de43bf877705860b140e1866d1c1a154c2a785cb0b92116c25080cb03e110d60938434997718941378ca9856e0ae4652c485194304bc099904e993f06c44aa4c99829205141b38f54992305d40a24c8f84de0b7c15c4c8983de31fe13782df056d1c86390872a97332e6428d852716112e665cc8521162d2dd66658b74950b18343098a8498b315ec7684c5384063e3a622c5771da922d622688b4988706c44a74ba98c5612bc3014959836225625cec485056d0ca6047832907092e4615e82b9047a080a5c6c52112c9121e2438b838aee3b425bcc2c105752cbe2ff82b69603385c31849739936250a3cbc575094614cc26745bd84de0b6c15b452b997639f2243c4870a562804243852b16f22cbc551452b8aee3b5429545398aea14e2295cacf0a56121c5bc8b2f140a2de42bb8b2f12e6121c5808e3700f61e5c1d0837300660c542de82cf047e24b67ce82b68b7b15dc2de82031f1e24b41018f8f0bbe09747628b7f0bf61402496c50712592dfe05a820305a20ada3cbcb790aee2cbc4b984870bb6175c12a85070f2e24b64dd86130c661de439f89fd125a25223cbce3706ba3e3c1018485035619142f785050f2d2cbe2bb8d1293ff0ee44fb479793fa281c3cb89fe95c715e47bc452b95c6121c29589ce95c72b3c57147978c1a142c3cb8b2e95c7121c5718aa9154e183424389cf17ba0c5c4b3852316712d5e13782be96733f2481f4ae3890e2a82567c5751d012b36597850b18a525ce5bc852b12e51d163a2903e957f0c6c8208745a0321d124b5c3b516ad25a60d88944890f2de4243852b12e625a4580837300660c1c4b585a3040615dc32287a10bea327c73f8fc692e70b4c33087a10742168c5c1837292d715dc67049698aee2b8a295c57716f22c0403d852b193e3294777492f840a0af2243c577090d12f60ea8504890f3b5425e8b79090e25a2261c0f9079d121e5bc8487097a130c4b5892f0f2a2b32497c35d0c1a122c1f9892e92d71e5455944c38f2a2b3a25ec48716f212f41ae8a47143e25ac2618b8c92d728ac3068ca9089a326439785070f262ce432544c399b2291225ec52b04b22de41ae848701222acc25e8d10890f3b547408b790986121c4b4c48f12d202cc0508c950316097a4b4cb0100f63d3c322813f0bea0af464882b8925b12640d884be890f121c5ee8091060e0864396c05506591ade2c686150c95130e7408b7906ba130c49689690d6e28dc51183b716fe1264396872f0ea63d640f78f8f139209b430c85ec8d6f0d743068973157e0edc4b586b716db0fe450546b789321adc4e08ad384da2b163608fa0957f2864205860d156f18d43bc873f167e279a4b9ca1b19b2289a4b5c3b709321834654844d0e561cb4397874d0ea61e4c1358f591f4a39f24b4ca25149a0d7451c8a3112d21cac39d8b3f13e925a67028a16925b130c5bc835d13c2274c4ea8cd913bd130e26182590a57121c81844c38a5624b455e8b7906ba121c0488219035e2b1455b8ca90e561cec261831b153124b64b4860d16f20d742438091043206bc4968499202225aa496c60d125a2db24b4c60d16f20d7424380910432339c0d78ab112d21264808452b95a62de40488abf158e2ae44b983b70a4614aa5c7c1ef04312e0e019820291d3272c50b810711d12e0609382ba96ff288c6548a2e96f315dc4c74b7585a61e825b9c1ef1f1d2dc61378f8f059a189415184850531) (ReplayFast.packedGroup 6 0xedc2268c61024e36b439587171bb6239a3a6c26d0c321d32630ccbd05722724160826d0c323fc473848ad834e04dc15c82c1149a22b450a80f3192231825ecca3b0c023aaa5cec57707091d563aa855094771b3c51d8a27173a28ec3678bd91a26049c09b8c6902d2102c50d89c30c263d8c5064c698d9e28ec4fe4bd99476392a5ceca3b1727069c3678a368d93032c3644b8b93b6274c4db849916ff0edc56947678e861d9a539ca730c6d093e06585c5044a093a51dca3b141605a451d8b7f170e0fe41da89c115a612645154b87834e28ba5bfc9fb147728ec0b48d13026e2dfc5c3840b1716284424c8a09076e26f4569c61315a52e2e2058d13026e049c3088f63143e0ed4308849915a626fa5c3cb7f147605a46898137024e069c50a83b515572aac24c8a44955734ec55589c896ff28ec0b48d13026e049c4fb8a01093227e44dd83b91d9e2aae35f872a94f7069c5024a3b93aa29ec4e78b47081628ec55589db093227444db8611076a09b4360877914a528ee20589d113b62774308851b14762d8613d8a7894f7273c5a38a7b026e323c20589d113b626dc4ee8611076a1264136851b1d4d2d1e0d389de95570b7c3148c8f13361974097846d8b4211b253dcf1b0bea04dc233802b11d238ec15e82b917221214171801d03562d1c0d64a798c6229ce70b900a84f3187c13c4a3b881618d43bc87151ee20f3c1db8aaa84f3041c13c47b78b463964390cce7016909e63908430847b04dc1df823d088a21a475a41a78d9e069c51381a704f228aa328c26f173a1d7213cc6510f6e35fc5b881a7188a28c424c8a191416270413c8a2c91d300bc6a042798c2e0ee422c82788e4b023c0a54651826e12640d387b716e2344c6228eab076617f43008e5300560ae415e8b9105820b4416781ef090a009405a83670f6611241d383a312f21c943288d5314f62d8435f87568f6f069c4ea4725970e2e2c5c946bf84da187c3a643fd824e051213cc26d19c907864a48a03137606c463441a787fa1edc367827914721afc23588b514362dc453985cd141a270c47083b904da10040838e5119f23374392863b034e06ec4a88cfb0512078466046bf8d9e0ff45b88a730f6e3aac2fc8601077e0f1c09b8b91004a007415c82cf05a20b0471b8b7f020205d43208c9907e61ecc2248bd90c9d17367518113005e09dc5c84279947629e43db846b07fa09e42e68a47089a31145b886bf1422290c4e288e30802041c67c8cdd0c763a7c67d4279947629e43db846b07fa1b3c474844d0026113424c8c4516e21afc67081b104f2255c4a589430c2e350a672cff11bc53386622844d16e206ec6708cc11426271c08388e499c306ec6608ce1129626f4634c61918d1338630b8c691186041c4a14c698b0a147c3258b539d3a402a474ca3b14f21edc23583fd0d9e2d4c0098b7111d21afc0dd8b6f19812dfe15c8b9105da00bc71b46bf9d46044c08a86bf1ca600bc13b80af01622dfa5a9c44b142d29e63db8a3b143e29e46228a2094f328946a8849914f21e3439f8b5294f3378c53c4a3b87fa1edc09b8eab076617f4300802b057a0ae45c8802505a20b0424281ef026e2dc47298c451f6e0d9c3d984491c520e8c4bc8c6919c228444e28ec91476185c136878d092e1b02670c66b0ca3354c3aa865098d3292c52384991482272c30e858304da31a46a9426984d215425c0c44d093216143288b810c952d4e3a0894c87fb0ff40938c451b42338476b4a7994f22d4c537858519760b043284a798c2e3adc32582c10b0a32ec53c4ce193ba33844e889d313b6185c767858519c929ce30b861914e535462268efc9a87378c1dc8ff087fb1b3c4eb8da107fa09bc6a882750f6e11ac3678ed71cd60b0472e809f015e063c0a38e73054a350a735ced71b420ff4137826b188a277467089db0b0a19443c786e3136e274446c86191cd5247e2268451123d350e67089691a8533862268ce09daf1edc4f043fd9c960ae43db82bd188a0ff43028ec30c460b040f789e11d921e340e189db1aa616344ec43fd9b42349c5c88033005e0f241eb8e3b0f6e368423583fd13c1354e24c855087fb27444b489cd13a60ff422c8d528cd716343354ec99d6e284c62e8a0e9d873fa45c84da1826e1edc7558601172200741e383bf1b413ad61b58d2e9d5704dc2228f9f06ce2de42394ea586f2051a3dbc7b71a2604dc6bf4e8d8362255a3dbc6050c8a15dc4ee8de70d9e3a344eb89db13a6273446c89b709320ea420b826d13a2187c22583b90f6d3a7e28e851f128d3a4e18d851d076e1d12746c6210c0a04dc74683bf0b6a3fec222886908920dac0098d2f04793a366f3862108423f0273cc49f0c3a160c732c1c709bd398e73483a717c508f6233802b17220af415c801d004a00bc11e8feb05c602d41df8b4688cf119c1b384428e431c841f84e55873e11b22a7cf5720a6153a725c6cf13ad39163108fc09c7f2e4415e802f1c7d0d0e18883429c7f00cc1e48fea9c6f05140a3804b809604026f9cdf315aa10044804df59bea2b9c1fd89069c47028423948ad949a22b450a4e198c223d8a3c5c4a30f15383e059823f1bfd38260978e01874e11b26ffc46d0cc1211e00188469bfb161466a4dfb862e0df26fac3f7082224826f9c3fd082e244a6f8c451197137be02781489bd7))) (q (q (ReplayFast.packedGroup 6 0x274a339c02b034e04dc5c88e57004a02d41b3845d0f65154647481a7026e229c0c18e3685c70b8c09782b88a9b0b842d1865c896b118c33043159f1a196a013c1a7004e18843148315095f062c69443158c42277a013c23d034e23a4015854d0aa2277c3f081a7188a18146f3802b11d208f471f80270c06125409784a105c21b244ee8315095e12d44ed81910ce51b261db89fe8ce726dc4ec89d104da187c35f85090b063bcc3ab87650b92354c2e581c70d91154611e89d28a9b062c68982d31a060be409782b70cba118c24282330f72080c019819d035a0f241b980890942190c1c044af834e04bc2578d47011e15342318f8719d6052c02982688a9b196c24785af1f0d15261db83b916590c56185831504d11286682865c804f04bc2fc83c9004e0c2c189826908cf0b8468882b684d30dfc09f8089091e118c05a423d834e00ac09b845f05722e445ad82e1004a395c23380b4834f08f40d386cf144d069e367823d14661b3c25085510bf609ac30081a7047a1d544a78935143628e4506860d116a18d41dc87790eee1ca40e186c11c1a38142a6854904d119967b384828aa31b3c2a884a114f6069c11e8665143628343088a6f08960ee44ad8a388aa308f43678673034e28ec2a88a39116a286c306863513fa28341da852a8ce71b3c11e81a70aa228ec09b82b9058228e430686731419199620c88e08aa32cd41ff8b26894308f472541a78d9e08f40d38a36847b08f4515823d0e6e128446f841b13d112863db87370cca08f42a8826f0942270450c8a3103e22e0c51641f189322b4c28d8c85085607c2250c7b709421cda3dbc551047a1edc2fd894f13a91ede11e81371a26275239bc1a7047a28ba332c665115a08f45b64665915a08f42a8826f0cca12644fd89c116fe2862332c8ad1476128611e855104de180409b8f9f088a11241ae89c11462184c250423d834e08f43328ced1276105c58c46658aa208f44a5894d04de069c3328a8513b6287c5078a468ccb154411e894b04de17ec0d386cf13b60b4c6898d030cba01dc0978449074e2ff40ba84830e6e19943bd87b7173218da4a6c601026e3aac68989da929708f40d38a449293326c4a448d7937e26ec68a88d68e9b396417d44a18c6a1de43bb81c31c1a3d642508e7c847b282c2a8826f0bf6180411e8755129e2b144a6874d0932285c306844d190a326c4a58b83138d252e56983b91295285e50b83b9139525364a68a24958b15442fd823d0c021d544a78a0b093209bc5c98a710c1a326c4a1894b18c22522538cb81140d28a61db8ac4847b08f450584990aa209bc4e9874d175108f62a88bd90c023aac7fd85fb0bea1f8411e4a0b89321544137826b0c02069c5a3875513922854511861f08960ee4360871f1ca2239a4a7c2d31a26340c704865c8eab04dc6898eaa8aa315445158b87093215446608c8714f623a44a78f8f197a05a40f78485025e3364305862b141628645188a2908b216343aa864a929f1264538894e970f15445c34cc18aa228ac24c88ad0aa23304306894f9936253a660ca3b0aa228c264cc13705712db65b689fa992311642954c878aa22752634c32107bd1ade75d83f08aa31adc3a685509557146c6398cee8e9b10641ff88dc8aa31d3435b85511556113430686350a56179c64d8954955715443a686b713b6291c5378a108aa31d3435b84990aa218342268c851936183446189571a2a2e0c4a44a0f8c6a1134555495b8a5618d22a8c95b09321d3435b8c690aa2285c1dc89cb198a29ca2a8c609085238e4169816914de04bc15b88dd137a07bc7078ad31c3a080c1d987791fd6070c3138551141e160c5c18a1298d312645d4816913c12ea64e883b915a626da5bec3b70a571de43bb87291c1a14ac2184a6f8c2229ba5acc3dd027a3b0a537ca6f1c712c8e0f781c31aa52aae3bb87811c1a1ce473e8483058205d45fe4a6f824e3d8a50ec60d190d212e16082b9024e29ca3b3c767097d1d3635b874d14f6212c4a6ca1f0c1a2532425c6b70e9a29ec4258b7d16b212643088c9b1339212e35b874d14f605a45378ba88e9b1d3435b88e912b6212c6348f8f197a12140978cd90c56287c5918d5115562872634ca1f164612644fc89bf141231861da8ad29557163428584fe90971adc4ad813705722e4c51d8eab05820ecc5558a111d6e212c3c74aab826e32f4306849915a625ca3a6c6b70e9a18345558a7b1753287c4a6c49912992aae3a68aab13a52c8e1ff840b16452aae35b813705720b045558b9387fe102c4fb4aab8c1a19cc4e8494d99362532256c4ad1752351a3c9d0270eed1d364ad8a7b13a51ade5c98429034e23a45a3874d02d23e3c65e8485024e04bc66c862b149a113435b872f1a751ade3c98a450d6e28fa3a6cb93034e3184555844d05720b046ce878f148a272450a849907721d32630cb471726069c6308aab824e285421483b91555318671c8a4c972722b40d38a7b1445194616f86290ca129ee09b82b90c120efc2da8eab0cae3b0a539c3ff1c3129be308861314dd256e4568a3b14f6291c205895b16de29ca5c0ca25076e272e56989ca94f728ec503495b8a46256a456cb93034e28bc0d38a7b14762d1c5268a45093222b430085f504de27247558a23076e1d3439587570f1e2e0478d8a48915b069c52688ad1446) (ReplayFast.packedGroup 6 0xc6613481a7004e0c641ca860107ba0f6c43483211b4604f42494395834e00ac15b837503fa08fc32e85f907b621a41908d7886eb1ee413c4319834e009c304826905be0c6430082b107b60dd42458775072a0aa46c48a451b9e152c6e043958bf63f0218cc2e1034e00ac13c828180061f9213cc48b0926118c7c3426b860a0cfa134c1a7004e10744ef423d834e00ac171823d1d86180c09e8269091e0e7c67541ad8a42148c28d8980804f009c31782810e4e09ac13781ac84d70a0439382790a9e16fc29581a7004e2a145008a1f0f2a11243db826b148e1f841db863109fe1de43bb872910ce1b04706842f0632125c73e823107291f8629189548f6f2a1450f83b712b6291a2a7c1a70e6e09dc2a7472785021c9c29580270f6e290c5008a850a3618c43bc8867063627ba3dbc02705021e6e3178717895e069a2f6c4590bd909e60d3818b0e2e17d42fd82790c891c9e137879a8a5714ac2fa8f1b034e0a0429585f50c8a09bc2fd826b0c0212640c580270a3a1c9c3db8a71079a1834514472789320b4c17c865d048e16040f087790efe19b4664886b0d821c9c59883b916551c9e1db83b516a914ae24c8281004e18bc39b87270e2e06b4538860d0fc22adc4b9852b1c0d1f863068499129106b647481a7200a062c7c78cbd059a121409782f904aa097410181bb003a00940d581ad0202052c3ca839f074e0e8c2bb88b506f91ee601282028e4f0a0439b8499034e062c01387270f361edc5c083cd0c1a0edc56988d68f6f12644fc8a03137607c4538479b91d2069c0c58f8f059a0be411982031aee1d1600e810102951c9e0d382810316009c31782d302d22ff238bc1a7200a062c17182d3056e0be412a82030f2a009473343cd9442289428d8c7b0e2e0b043cd4281939e0a041378601004e18bc0d38b8b12320f32295c577076e1de4295871508923b342438dfa85030a043938027139e1d144f089d30c1a3762393c0270e4e1edc11e8b8a8e4f2a8c11e802709321c9c4fc47b78c520b7c654472b85be1b92393c6c915a605a44dd42818e4e273c14089da8e4f009c09b823d05720b044ee89db0a3631ec4f0471f95722acc55a85850a363a1c81d82c10ef22c8c15b47178b0a3f0c81d45ed8772393a0f0c6350c6e1844309851b14e9009e01385f51e3607822a7c18b026e38da13cc2d305f2174432e41e1804e078413785fb0bea09ac30081a713be062c3228a0504f2147452281a70316126438f87b91446152433385ed0e261cbc1e780f3028a049c3f0451d826e3a942224279834e40140c589191a260b4c681846505f219742248581047214745b38b7b150609e449d451d824e126451185490a9e10c41ae872b0e2e3b341e7831701f21ef413443cd84de09dc30081a7026e3e7c222846100f60dac08b8de1015634bc1548e37006e023c2448c571b8a336c67f885f1df604a2159c2a50c7d07860d3826f04ee0784159851d079a049c09b8a01143e0edc52387b706363b3438987270fc310c435fc4490f2914760f089da856717d40d38f1b04de09dc13a85ff0bf6276c0c582d305ee0be4762891a83c317d40d38f1b04de09dc13a85ff0bf61f840c583cd024e0acc09b82f705f23b1448d81e1126a0edc28e8a131496271c45688e48a3b0edc28e86bf13e924d65108a0913ce0ed428e41e193f227dc503845903c1246e7348e63047216dc13180890296124c080863b003e334a3f0c5f5034e3c6c4e787e10501246622f8f9e8fc33b5413785fb0c0204dc7cf844506f2051c2448fc08503274c4ee8e931399009e013802b034e0a044ef818b0e6e1f842bb848f1a3a11d405680b3073e0e9c1d1837d070222d60d385770316123c68e8f1b0bde393404780891c560cb42a0803318a612f23f0ca4513be1c7c45a8a150c2e1f842c28a48916b1cdc511471f96d62d3c5d683b50a3a2c8213cc3b50c3e041c13c83f1024e1c7c0a2871520491d162bb81a7026e1d140128b908f73185c30c8a768e8b04dc4c782b9057a395c22e84611f6d1ade30c84590772041c35b8de28aa31c14386428191d215443dc8b71079a049c1408a470e8a0edc4a587b795da2984456890a8e8b2ca4534894d12310a062a887b9188a0a021e6c1a7031638da140c49916e222d43db83b71236182c3118935129e0c6c3a283cd203614343898b6314fe383438e845907e20a04738494f95de32ac3f04935876e147449a491b8f6e0edc5b884290c0a38fc09386bf12360c6c3a2852512ad246e5778a63121a22b622c82788d7f0edc28e85850d7e27923dbc7b70c16188c5a188ac8f6f2dc421486051c7e049c3db8b2b14d6246c4a6c45911bf0ee413c48b5940e0edc45a88de8f731ee44ed494b9422116418d8ca70861237e58f831b0e8a14944d947b9988a15444ee87b9076e147446f860b13ea24d62c287e113c9237e3dc83b70a3a10a43028e3f024e237c2c286bf1515237e1db88b593ea147618d851d0e891ee66228aa50f72182c5038585115b27dc3f0c4590d7e192c093878d16460af23dcc4290c0a38fc0938aa90f6f16144fb86bf8c2e11641dc8ebd0c95154662285510e6e2dc435f8a1e8eab028423a46bf893226fc4fc8a251412288430c8585076a1afc3ab878f168a354a39bc13705720b3c16886728aa3154465d82db05ba19cc4e945518aa2)) (q (ReplayFast.packedGroup 6 0x26d61378f7a8bb315e412c85d892f325cc0fd8b2e92e715cc7be461589ee1ada0ccc6150331235e2b688d6870702441c141b58afa06d24b5c0df0fa525861c48db48f17188c3c5495b86a200fc032425784ae094405a495585a60be412b8d12929f188432d824517c523be4778a6100c225824a6c4231831252e39f84c49293189c2d8865c926b1194247492b8b423e22493c2391fa9249616c865d04723ae2491c18d05f1248622f848e923f323408d8cda8f131e2481d491b810e322a48cc07700f2028c0528f231b29129e2538325099d1a9e353867691d3104c20789028f1f062c0a545018c561402254cd2f0f1e00d20dac4a9036a1342472c14b028e03847df48e3806a04cc6b848dd8b3a22442ed48d78b2e159a45ac07700f20af2423c07b108d0d960b982b8826b04d41b248ad88e6110a448c2330472159a446c2c11c2109ce25284d104e621be02a84ce90d300bc7a9485f859a0aaa423c30700691f363e68c77023a31aa3f2c0d502151f8612c821a8f9b046c0908cb68f7336440f18d688eab02743aa47b78482075a3cdcd99088904b6096814502c603c22a4c54912d62cca098c13108811e3e07e81331a4d1cde31582710c0512b62568d391a611c9e6ac8d0e8e3f0a7438bc0eb0c0509ce252856b1db61342138c27104e504661e68118895b079c256427384e600d2371c0030f991ade12181d68cd719ac480841915ad19ae209840b120d0d5630683548233369408c45cd9122221422588728aab364c0f18d6c8a9f02441c044098a562a645538409157914ae54f840f08162a3a28ec91f124e116449044ff936a37ca257c92b08962492256cd391aad1246029810088231b8c3c743fb81c6039430143f78ae63b521eac27305310e560f581e51aad0dd6043814686cb0f1c220431998e633ca0f8c2cf1e3906ae09782ba8307021c12b82168057009c1f981a71cbe009c1f981a7063209bc01588e9035607c42bb8f1b0926122c2f7818903060d9409f82bd17220ae424281fd004a38a408885db1fbe0a720f8c9db004e0fcc18c81ab06ea07c424883d5072a27c21eac40307ed0e564f289e708b22aaa0f8c02707e60c640f889df034e0dd413783d4835709bc09b82bd17220e540fe8672809306ac024841107f62bc21bac26f0056069c63f82df0e0e08fc1ba436587023d3c1b28e2c8923391c4fa431986320f5c013442f881e106c48943d787ae27941fbc41b11b90f5e201840711b50f361e6840f07f227921e6c9f70806278a18cc31913bd0e560d38b790306124218cc395004e0fcc0d381f1079a17e42fd83dd0632124a1e6c3f31f8107c601381f1139d0e564ef802707e6391211ec12f08e907c60f888dd07ee236a0f8c41107f627920d5cb2d123a10145704049921e0fdc4914027834e009c30480490c8a062c78d823d03563e3c65e82cd02d204bc17c823304c6028423a886e8357069c013804903161824322823d1e3606ac3cd81f1143e2a145cc86310eee1c7452389c5142217b447141f189320f5c1e6839509322b4c1dc81f114250f5e50b8a24847b0efc28e41ab804e01240d3818b0c123c6c0d5823d04de32f416681690e6e04bc6bb84ff029508f60d381ab083a182478d8671085e0f5c38b8a45047a288a217c1a70356107439b84af148a1074511841d0c123c6c11eca15149a29244e486b711cd06ae72f81a6809306ac013804904de0a041eb89db047a274a1ebc60110d204dc295426594b223ec0838aac847b12645d44049804e182478d83d70356009c024823d07c20c5c31b87790e7e40fc64f84c4847b009c1eb81ab009208f413289db085e12647468766885f03cc31b8e7b0ef21cfc81f831707b617e465482c118f62dba1ebc1ab0a362772134c60d0c222da211ec1ab032a009c0d58049047a09a44ed84990c6e1de439f903f062e0f6c1d98ad3139626fc1cac9bd138e1164642423d8092009c140823c84cb140c11ec02b034e0e5417082788093009c0d5804913b605a4393871f047a18dc3bb8e0d13c227740f089d0847b148428d8a96809301244ed41e188b233ba024c1ab032a12640d58027009207843b3877903621cfc81f831707be0ecc5698942832b148428d89f08093276c0d5862f004e01241eb80ff0c120654140816907ae03fc30484ad077614ec1578dd30cd615520cac51b111a211c256404993b6009c0d38727009210bc09784fe8093069c01385cd035618bc15483d907ae182423b8281047a182c3138e1f111a36cc66f86310ef21cfc0e1900b1eda01240d88265027a346c0a7819484cb0b8c15c82bd1cae340417086551f6e09940aa8dd3070e364c1278dc8894307bc2a7423d89420b8411e41ab804e182478d81aa8eeb04dc22241ab8356277a393c1a7026e16d415c8b91057a395c68e845d004a3eda18cc183027a229a134c1370b6a347445341ab84d206ac2fd826f1f8106ae0d382690632009c0d583d5892632ec16d82dd0ce61894320828f0c120f5423a83a716b217f48218e8312f10f5624581a68357069c0138269063210bc2458137025e11d405983a707460ba424982b7027a121410183dd07c206ac1ea89790a7d155652585831481153e1ae85548a97027c04e82e88a5718047fd8eb5088912b601584ac89ff0f6409e8141091e3ab41bf442f834e229c5bc8183091d) (ReplayFast.packedGroup 6 0x244a390c2570e4120460fd8f8e901f30ac02a87fc9017064c0e5c22103952006062895a8ffb181c304876e8a3b125c3078c9a895f147425789328ff718ac15047f596a622a238fc5730956159a288c61d1cc910e624f85830a2236a20b0c16702c22a721b9c08704350c4e189843906e50a7614c829d02de1c7c08847df8526045a3e6c34d1a951f0e2be84d08f1739a43c58b3a8f7b167c2bac5330aea175a3d6c3a7124d1eae1b787b286cb05b41b2417b88fa05ea3d3cb3f081e2c023d2c613200d1e4e25588d68f03165c7a347398732250237ac0b900cd1b861dd85b7074e197a353c41d0c7919963388665134e26c428489aa8ce319c435389a50a22268a355c1b113851a9e285851b135119c628b85230a522e52332c665173e144c5cb46658a1e147c5d146578a4a2e7a316d01d0169187e0f580688c1700f403245cd824a047466d45b586060e4419b4595807201922adc17102291376038806f1895093e1c7824e89b31bd434544c5894614d4268423b834608ec0ea448387361652240c579042911ee1b78444886f117c220411381be044a20cc3890759070602a81c0880315c476a43e582be0f461c68f44877b32542cd85648733317474e87c686ab032c1c68e8a865f161444682f9048e3352178c055108d00161108004845f1cfc38a84c504f60f42101c2b90bea0aec03c86450ae215fc72e419783fe07cc0d340bd81963bda04dc12b0d4e019202fc39106060cd2021c563115d004e2cc856680173494021800b1076016c02b80bd032e080c0098e250892197c04d83bd0136004c001883b00be11f411781070f5108be02b8cf0813702a404d8810840720ec101822f05e202f408387a685e320ec05e8203045e065c021805905a626fc6b482831b55080e1ff8202845f065c05e827f00ae0aac66d4197817a010c2128d97020e002c00984490cbe0b0441d844b0c3e000c13682870dc21c5483188310b6a20e2085c0c300cd02f605e84490026010c41d85030f4a202c70587790e2a418c3fd86090fbe191205ec0430016340c02185030fe9017e02d8057196e0fac69140438086017c3178424815712ac4b9405f9a4a20ec419805f015a02a4239800b002602ac4df880b015201640118cd9105102ae02b80ab203e202a055c05900ae222202fc1971075010e05680a908e6002c41d80570156010c02f80bd0216065e3de884f0025042e200891e817b1904438405f80ae017c3d58419123d017e02b83ff123e213c6e54043815602b405484731076016c02c8057108a010c306805f1cee1ddc70680bd08a23adc6fc8d8719f231b4197822d07d2136406a815b023604240cb8eec817b010c422805f1cee1de438a80ab015a02a423980bd0b9a10dc42887ab01f20f3c1d98f9e817b000c02d805900ae37e46c38cf9195a0d5450e84d907320ce406a815b02361bf471a810a80bf273c021c83b108a017c0218451080208ba021c05f107602ac43880130b9a10dc428840d0085017e42280ab015a02a42398057017a21c400985cd086e21443d580f918d61f34054809b00b21eac0c780f905da0a8c649805f190502f641d805b00ae11440098cf918da046c3de40ab815a02a423980ab10e6333c17887c3017a22fc00985b50b9902f643980ad015211cc41d8057017a1e042da87390b9a137467c42f185e220ea1dec3e507c611ec65942f188021f0a105c137132902ae0118017020202b40548473001620ec1de85cd002602ac438820b05e21ff44e5832e85e3016402b8d8f0417272c50e40ab877a173405680a908e602ac05680a908e6004c41d809b00b2015c24087bd0802361c67c811d1a5a063c178820b1b4d120602d805719ba372c1f38dba8157185c41d83ff00b2361c02b8cf900b637e41f4879309020474060814f0f5a0ffc30b8a1d045a02aa240c83b07fe185c72143bd815a02a423985b4840710043de41038bf617e409b8f651f3d002e00587c8815718d43c087390eee1c743bc8729077229cc702848107e201bc1c48ea8804b03541de83f0801720ec338800b004a02ac0818873110a1f0c1dc8e0b14e61ddc093871d1ca232f44074103890602ac05680a9004a11cc005883b0ce218bc08184250ab5040e317860b0cae382c50e83550eee08c438e862d0c56080c2f681028407015c10188008c5b28741aa82310c5e182c2f7862d04fe040c43c85870b1a220444a887c8207382c3bb871d077229cc1f881030d55195e2fd87ad109628722adc05b00b2361c6fc84d910ca18ac3fe832f1439120e4e78670865f016402b8d87050633e2101c2ab203d02ae05680a9004a11cc4e240258bde19142ad86571076182c33889cf0c6a1e0439c800b090605d417c80250ae615b41974025907617ec0558025056e080c10386648fbf15fc3ef49cf939e20ea2adc6270bde0b4c3d08661015a02ac322855b0b6e271e6d781a68017002c4e349cf87fe272e20c87aa8017112431385ef05a619140058660938f173422489c58bf23e7a4e0c5ef0bf210fc322857716e9137608e848289b3137426c4793943a0a0c3c980bc82ef03040bb8eb100c921761a38dec8b9b20ec2e68451089a2172419c0031065213e3e184510f5519c641d80030ce2004c31088339066114442749bf84fe0aaa4dec05b00b2358c1f58d6a9377318c02b81e518dd))))) (q (q (q (ReplayFast.packedGroup 6 0x165c05548738af209642ef459d8b3a3c52438c5e3079d21462bf821a909701ec1cf8fd2909305b472a4847923e047c0918c64908b096417a45cd8c4a0a6e3e8829a84b7016412d41938b9a064a1dcc3b919211c260b984728d5b15cc0fd856a8d530dbc79546878ae215fc0d3454f8afe153a335c2451fad04ae063866a800f0e3405f842d02561ab435487090d0e0d7c00380808f9f03247994789809e211a3c2c3bb0b760e842b5471780ea023c471470386d21a8e2b88f4684b7066c12d46a1807e0d4412940f1807e0d4407846938696094a335c2251d5d18561c583450f09135625284d48c1705440be448d860a12322c9c57f04c50e4e0a9839289f30e9c32c880289e703b407784f309f2180a1d2c1530749042e0f1810a89cf030409280648013002419a44bd868a3c5a25dc0c50d21122e1c4830106c10ffe2e28c9c87eb03a438b43a5871a38821cec15104461a32189c07104523aba12dc30b1f61094e0628066846b0e7c189422789ce3fe20f4c57d199907561a3834b1bd1068e3358d8d0836105448a41939a32047c65841099c0e29f2078c0c51dc6106202dc5410bad00a63028259055e00a2025c4631e7100a6084820500ea03c401486050c12094c12c804b0286211460387d3179a064c2df81d508ee046c01e8c17018a068c60c848b10523f541c5805b1829075623b811b007a16fc1c38c17018a20a40d18c18839b21cc61b41a388ee122460d838d03461c2c1d741a39836057406a80710d3a1a343f280970452089c11589bd182a304460f83a51039012e025887d0925012e08480f1005218143048259009621140c9c3f5084e3062084c25903aa064c3eb825b018a064c2bc80f1035e086401e86050c12096415781d501021a1437d867900ce07a40ef8c1d17f2174c11a81a30212307c26b8c15071e21c419c84071299072679686f48327181412c81cd0c0a182412c8357055e2532078c19301e215e40e4425b84b218140e641d58c0a0abc5d841cd855e305a0e4c7cf0709064e12c809481e3096410780958c0a342a014c60504b20abc01480c5182d00a6011802901e23bbc04a80e10c0e1b2c5f5803d0bea096c12c8193125e051a0c9c03100360e1c30386090b7e050c0c78bb108ee020460b868b0dda0ec41a8832d182503c630386cb17d600f404a80df179a008c014802f0bde17d412980b101e204745f0881d02860a6c6088bb103aa02e40408bf90d0a077c14186bd039103c6058809501be03845ed86070d962fac0118029005e094c078881d025b02440a340f1979a17bc2fa829b182207545fc81df03261a8204ac023005217d42f9825b04a6025409680b4812b17d42f981cd01e20e7412c8605055e181c3658beb07fe305c06280d30062006c017860904a615e41968095182612ec60e41cd81ce05140b1802300523bbc1c382590c0a0abc5ed83ff1832305c06280d30bde096c12981cd031d0e7612c8605055e21141ff8c19182e03140698023005217bc12d8253023604845e68be101ce1a4c0b18bdb070e41640e6c489062a05241028c071e46229460841098c2a13bc2eb4095870e181c30285d30a82212404a86750c161a8c4ad834b17f613bc61240958c0a181c2a084d70a0e0e1c34e87031096214404a839d06f9025626b85f10bde16fc25e827f021202540ae815b0b261e24438834b039921c63038605161a06c44c1485189ae30b46018d1709de30d2425ce950d3a077c7a0905f1a66308c15a8c089093135c5eb8bcf10e2256c277867517963a540ef905e908b18141578bc087ff096c12982590af20fcc011802907fe124c2458fd5073e153a414c0c506ae0ec43c3806487ff17d42f983ff025a063a1fac3f510510ffe30386cb0c0a212468583f58c0e18141fa884507f22e140d889a087eb181c302860907ea0ffc42848498c0e20a45dd8bc5177211fc425482d9d8e0eb211acfe5046a08623fec2a718391f6e3ea842318511f5602787fc8f9f181c304805507020c1c19645559d420024008c011066905ae15e816b056d0e561ca8554814711c405180b48d3f25a44b641c186ca11d2019c32d0066070231cc579202516e62dc86388c7f01ec03c8f0c8c5b0ed41fc83ce80430084806862d109214b43ea462d804214a429387ce814f01d403c8f1e8147029c051807b00ee22b2010c021014e00b419d42bf8ae63c620d9c507036500860108927057e18b415242bf81460294316807900ee141c3da82e90c7e17ec15f462d8a0e01e403b8d5b057a17ec31f82ed1ff9008605380a50146008404c807900ee141c3ed889f105a40140d38927057a3fd4316869f1265227e03c88af113e143c28f88ab0f2622f2499d02911791a7e2fd869e926301e403b82df16ad249e03c80771e41244e1ec832c91d315ec26748d7960240fa42ac38507020c5c1ae8854917f00d409d8d70915f01e403d8f0e911b15f41958c749113181c445487990f230e2407c34b06a2203a442c3690ac9220630386050a8921f630286090845203e4078c3290f30d2c6194873869630c2438cbd317a22f3c0628d1690cb03140618c0c90a32d040d8898c909f310c513484b9d2e2642414c123105121163038609166e06c44c44833826e32f2414c8290c0a18240798833126120e657181a69067181447f88e703163e02414c60911d2) (q (ReplayFast.packedGroup 6 0x19ae001866a8e43000c390473780061cda45fc003117d28860018f988147000c0514a1f80062cf212bc00304ad24ae001892a8f5b000c3d648e38006238a254c003095107c600181f084e3000c138474d80061d3250ec0031a5d28660018d70942f000c7ea4a1380063eda508c0031f8d2076001881c941f000c7774a0b80063d52501c0031f0d28060018f8c9063000c71448158006396205ac003016900d600180348787000c1e1446d8c520b7c4cd85cf08da19722a6c1c30e950c564d38a91102a000c18a8f1b106217d42f785f100560b8c2a6804b113e004c05a82b51cad0c56001845f02060c524d3c9a7151127fe3028900934f2a444d389f78c0a26524e0c137191d25ce1fa8972934f2a2c4d38a9116222a641da86870c222a5c28d8631151e25f44e649bb88be3ea24d3ca91132a17d42f788b508ce09e6211800304f12656709877d00551416717850492fb0244674483b8362143c51e443581220e0c0a4835d086920c62bb8e130122153c0148c951fde3d3a10cc57f012208623fcca970a362a6212fc25f019e051a3e4c3f90c611ed6291850b12f911ee2b685990bad04ee29f87b4810b000c23d813b1f520dbc2b682b5132a15a4714808507011ea60fd8b2f0d59082e10587748d531aa415a847a88e70e9c23946a98ae20dbc354856909563a6a371cfa90bfa157a2d2c1370575157e1b786a9056a110a289c45f0bfa17dc21f855f078d140e2cc856d1f220f1a1fac0031e050fb62d280aa878f117c32d41938c921592083c2e10b5a1972054c9c11a05016600187af1f3e07dc1e3405785de0fb2011c0d1188d005e06f811080170fd4088400380161f2472f819300061f2405482a30016016402b8023002e107431d87a910621b8c69287f9020203e408389ba8327140c6cb81930015140e00580a9083a27da23ac2ff06390a061aa85c8815311d441d828101521f240118017055604044d344759b2e0a0405480570046005c23b8427055604044234281850202b62bf8ed08153140c00580ad0152144c4ff85cf08e927fe3ca87c88a270b343e44331838e144c19849fb912a069a0c9c7c900ae062c0c949f78f92008c00b81010016269e0c589a693db181c7c249e98afa3b42428c09110a1024e049806493c30f6424849a780ae31c46cb471b8a36184c38d485d892e37721bac18706e917860298dee8a4b15cc7ce8f828a330b4c6ad85e08a1b143428c8b970a4a2c5228cc5190a1e2c32286c983134e14344d546978d2e21746fb49dd8a0e21cc0d6475d9fca1d7232bc2df113d17960d885231a8901de03b8c5a835b195c0d685e5161614b44d2465793ba2c7432b89b093bb17542f2851f130515562bd8d82801b27741d740098aaa0034004439388fa0e4a4eecec70101276630183c7878e0f1401a440b8816262a4eac38f0b8a0ec2438c71510e110e6307843893a71ab41d0897293a301340df49cf83f63c023d1c0790f450a7e037829e87270e2406483930f0500161a58004889711342258af293970b4c15b49c599ae3da46be43ff871e0ffa36ac071043e3aba2b5c6d50ad526fe2fd85ff09f91a8e1b786a2937b0c4428246998a861a624b0c0bf12c126e64dc85230a5a2a424dccb8d12d91dbe02a84cb0edd25861c486b8929b38347ed4229845a08a46aa410f81d2043a480c77d12011f8630b8b5c8c3f030c30f40bd871e02f21dec56d077900ae25b802a804f12dc01346f583c63f720eec39103b912f61c584bc840b08146ba459581721652240c2590901010e01c86f4805b0e8402140138ada004a00cc02d00311ee62bc87e08f0315bc79444dd8ada1e021a2c06d09b9003e3dc800e80bb0d1402e4919870e25822f6c6170bd9006600c891891bb15b446e4049885e012249fc521127d24565728afd08a22bd2424ce2f0701192621e884884830144718423f847e158c7ba41d582be1924807417f82fe0d340ea41d984820762489cca30c6d240e2bc8ed09203384c0d3443b8c0217e4681843b1c71167e2cf86cc8e9f2b3c2a0471b9f8618ca1fec3b71cda10c407983fc8db7386c21f46d98a6a202236ac6d5174616345d346d58b0a161c5d0456b974a2eb42c18baa822f362c08b44ff8ad6159411f85ba885f13fc201842e89ff13fc203841315a913fe48083f91205101627f8df515ae24542028b248d4f014c48944c581a2063a1e7c947188a27344a689f1137e1b6c38d86d50e3a1b643a78743137a26e407983cf13de32d44f584c513da18f62898e78898b15ec26243cf8d3227ac0d887410f8e179c4f688db0c46272c31e89f507e60f3c4f186a713d227942288e50929b26fc36c87430c0a141c4e2894d0362402c3be89ee93970b4c2d28e68938b141c4f889bf0db21d3c4de89b913da14fc73c89ef0ade3b524dfc9bd137209b4079827d03621b3c4f549bd939a1736151826f059a173465e411d9a120474663494d8a6a27aa2f0c2d3129a340a26ac56f09a9125624a85e1202a159a4d1c1bb037e15e476f49959e063c324c8c1470cb205cc1d3813708e926260a781788ba31744322495b8c4e118c2d7865a929b0bdc17a87ad0cb924ce0298cf506591be605f80390df23b9a188c311067524be028804d0291247e2b88cd0917b17bc70944d39f32134a457c57303f60862456c2d31cc5227e2cc865c90fb) (ReplayFast.packedGroup 6 0x7462d484a30c56008428384a7099e334c0e885b884e315f4251850703a60f6c2668eb307c106e622c83ee81cb1c6c0da80e50b5206e42be852d0a521c6c4f841b98b52141c251871b01ca14b42948adf121a2c7c20980f90c1a06e2072c71b01ca06d212dc6350ef21c5436b85eb04f906e631a87790e2a133c18b83d281df262c1fc899281cb1554077862f01ca0abc0c588e51dba3e3a072c71b0aaa16a425180ef0a0e0394267857d10d20c947df8433031606e43c740e58e360cac2aa85a90946181c31780e50612265a072c02100aa09c431585070e6e03941e7825b01d611c21e7c62b19a50396072849086572d7c46343258bae149c4b840ef8e3603bc0da42fb8816267a16ac0af013a098a0dcc2d51ae60bea0dac1b50c5e17a44c08517162506d629685270a2a26a2077c5a90946008428381b90afa06d426780ef094e16e2077c5a90a0e128c0dc857d099e0c8c317841f1622141c2d481b909461f0c0db81b50c56181c010803504e21cdc1fd89d901d603bc3d18cbd055d06e631784250b52128c31580210a0e06e40e98e8519a6074475985b907c1074e251862b0042141c6eb832b064a0f3a0dcc71b0c5e16a4251862b0a0e15544348e851f7e334c0e881b900aa1e040e98485016204443d78f8f055d1ebe3178485084a211c7c788d88bcb181c01085e48aab16a428385548baf25942948a9683a73a140e945b989460cac2eb41d3894618ac669833b03a616e2230c461091d11c6211884682e705cc23847a388d6211c2578dca8e930cac51047278a0e21ca38dcacf0b510f3e66981d10bad0b9e31482e7079d16a62d486e1927e1ed449f86e112f516a62d489b90a0e3e3c65e82cd04de18ac43982dd19491b062908523128d177e04e8e228baf18241e1873685bb15b42cb85d685b70b6c16e80b48a03190c2ef43db8c56334c28083c1060a0f6a14dc26f05351afe10a89d1042d1a262bb85d68bcb09041ef426990d609a22d7d03d074e1b322d4c62f03590bde16682f685370a6c15c42c384de328415c422f874e1c820d5c5b10b5e02d20d1c1ad03560b0c11781a3034e009c140c3f31cbd068e12a82810e9206ac161822f034618243be41a38ef21a240d189e30bca16a443346898846397a2f2c60d11b6278c68a89e68b530c5c72442bf858212520d5c2810586183415f81ab0c1219142b984b9962e1264108cc9b130106ae0d58727057e18243228573042106ae11784b9035608442a282ab084a3732108c2bf0c1208bc14082c303161914197854512fe0aac2f282110dfd12e615f86090502095429d88230d120eec1558dd2857f095414087490ef20b0c11782bf15be1e8c56f81c30e7e219c18b83830afe02441ae84b9162606ac58b900b1eb206bc5c744b9969a2b340d788af162d0afe12a82810e921dfc3368779058608bc25c8b11045e0a0416182550e921de43bf866d0972151421382ab1b9906ae15f81aa897340140c5832f09723ae41238cc90b0e124c1f986bf035616a456e46bf95b616a6671886689730b0435f8de487cb088c06583e4858706b416141ab8ae607ec055818303550b0e140822f04aa1d2458587771c1a1dfc336860d13d60b0c58485851152172c16082471d722bfc3f08ae8858720fc2b981fb03060b0c58382c5815606ae2d385a903e206ac05a42c38eee383465c84490f5e1e5441c8af6850309545878b1f14ce184c45689f519c63f2a117ca910ff208bc5488909149e184c54b8813139a12e416282c305021b0454a42819d821dfc33687790e7e16145558cb505021c6a360c5731da108be5488909149e08bc3fc86c08f470fe457746c1826e184c760877903862a5c4e684b90582082c15d835d03de07ec7ac8a9489733b043bb8e0d1c2231744548581152602ac54a422f8ff2184c76087790e522a5c5468a89076e09b411786c1139a0c5c25c87a31cf5249636f8d9e9213095454d48ad8362261244fc915089a11645734839889a2bfa3d1c0f308691d263198ec10c26299a2fbc5a70b5202d2282c5051e8d064e2cc856d113e3bfc2fd85f703260ae2372c9030c1227ea370c517160d1696370865c8a3b1cf43a48d52896b189c28c447b82c60452236c12f04ad10260c381811c4e000c2d2425584aa1824709899513d50f3e232865e876b17f430089bc862b11941da89231255095612a846d0629095618a82d304aa2f8c2328d5b115a18844928eb90e4202d40dd80cf079e1e3a12ac31505a6095456c8ae108121b9456d851d12e91026024825508122b621dac25d0969095618a83b505a61b9412a868704b2069c2a0847a8d0f0b4c6ad82f919ce1a1c0c0810312561972343c2d31ab60be4673818112561a1c6ff85f7077a20e212ac2d31ab6062c17c825504f112d640a892b09691a1e1698d071a050ed618a83b508db0b4c48086870bea17bc15b82e31a0619740018187011239fc499814a876b01241da8409932a15140d6842318790ed618a80a9161a2ba457b86111a2a2422054c45f01510c5654483b5062a27fa1dac9a7062a2a642048577151e24042fa8a8b05c60ed423689cd12fa294a001c0030f4501de001807693b3000c4ec451980061462120c0030481134e00184d29097000c4254a2780063e2a511c0031cb51676001859c8e2f000c38b478980061e22178c00305e1))) (q (q (ReplayFast.packedGroup 6 0x1ab43d485fd010916860fd8f7b13a63eb40f842bf83f60afa267cf73129a1cf2204c56d0f2608ec26741d58c8a075424785f508ba2842002c1e300090e961d3840884af026412b41b5846206d211bc0c90749015e11b8056810b021435486e2800b0e2c0024569800631fa2b3c2ab0e99058624087b905a607cc7bf816114161684571455f902a176a199c573066622bc48d8075011a11b40f889d30bfe0fd40998f828aaf3ae442f86fe89db3b4416684ed1f1d11b60fd87a9057625e41d0846c8aab06544a885291469142e4a8850b12a50466317811885eb0aac17a454d85560fba1fec7290e2a379450383fd144914b65f881df1801147612282f88a2f20540f882f485370b7c14d45158c52195a1efc62905be1d7463f40fd8bfa03f41ef45139a423e3a1eac755091d0a5e1ea8ee1052d12a610084a886e706141b9400d817e0032288cfe51bd514164488ed885d7348417582b689ff027469f44ed840e3ae2267c5990c4e12ac28244cd8a3a402a261c5ad0b5602d2053c579014d12ee2b68fee85b30b644a444b3a066153431e44b1929e16da0dcc1b904a911a61d0865a82cb059432f413188d204c2253c03d0d25127624b84de888b0e9c27f43e188be144c4dd855f16a10f1675188a702df05bc15c416b856e05ac17440a5927624f42c2894080f312cc1fa80a500f20f821b8c137078a0dc42224441816624a21ddc09f014216ea052c3bb07ea15842ab80a50881126e49e89390e7224da238c5710709110625883e11c6616ea20bc79b08810fbe2a281ad07dd06e629d81b887df109c1f7441580620cb2132c26511a6105446542658836105c4d0411f9ad2047c663410d821a0992203c4bb0d2202e462a43f99ac60d2c6b343f18f0a159a1f0c5670ad201ec1fa43db87b6077c0f18d3c87b735740f38d3687a7353c1a58d4c8773014c1964373831a24aa019c4cb00650d4e1a68840868f35ec1a58d80864f13b418842cb913e24542258b04850f40d480541b383661a5a13ec3f306a60d346cd81e71a9106e60dc827c80c7018c41e8d3484fb37241a58dbc84cb36c41a38db884b739b476680f307b507a624c8b3908e2402a07fc9250eed03de24f858d0a21029e0538a0f06e602d207ac3271eed005600a80f511b1005600a841b080e279407ac01507f200543048daf13d20f840d1401581fe296407f88fb01fe276c07f801511122b0200ac0ff03d22b2c412896f01ca184c31887770e3a1b7c3bc87150dae1cfc13687410362252c2f3849b093a1cd418b84c301e603dc07a8aa3002a0f7c7bb86e70c022acc1328aad05120a1c1f883b9045a057c16541e981fe07a45678ac083d303fc07286130c6225bc3bc86d704da06c413e80f912062a8a07fc0ff11d607a407f89b683d303fc07284cf094e29542be86370ef21c5431789e914a203e4438825b07a606bc18b84cd03d2360a267c0ff01ca129c5678a54894f257424c81b10ecd09ee44481a680472144011821881ff1b3c07f80e50c2618c43bc873f04f6129c03081a2894f23e465a88fc84f7184c31887790e7e133c0e184a712d903fe567827a81fb03fc07e8a208a1b181c48044a1884e373213dc0e50c2618c43bc873f099e128413d89031541128630986310ef21cfc26781c309321282267c9d712d2402a266ca5714b6335c2c189c50efe07bc336902f042909ee07286130c621de40e187150dae23e413680f904fa09ec0d784c3062e179c1c144a794f2126423888d68943402c81f8471835e0c5c1c1432ba0120caa0d1c62f03450166811805888c31b8428643ff819627520bdc0c902f50a4e12a8b0e821f0a4c08743c1878231a20f4c79703d10e7611283fe80bb02fc02e40c7818e0e7221ac1530f9d001e0ac800688270d6440744119ab622fa0bdc15302f509ce2b782728817356c50f4403804e275a1c1c21909420e0a1fdc7a70bc62afa1fcc3f90826103c47943f991ea106c54443e188360f821dac5f907690fbe5888dcc87c3100c47b43db862e10d21e7c41111510e6e2c287e08657117c4ad90470b62289a191c8b11eda226a0d2c6010bf606944df413982720c8c221860106c90c8e09c8444862b121c22143098cb20c520eac18508c106d61cd81d481cb039418481b483a3096434340e581ca0c8c0e88609004218bc6d7888b03450c96155843283a30c2429385210a5a039428389a5094607420dcc359069e36da072c0e509460c24191832b064a039425183090646141c19587c3035e00841e7852912be184c0dc88c6879f128c3e181af14c6184c0dc890c865714b4293898b0a0e1f0c0d7802112c6184c0dc88d0864b2b7c294897486470c241918e4113e10c8e184852d0a4e255a13dc27b0cdd0c2656780e58c5e06b407287271371039636080e513d50b9620d840f122d09c60c581a681cb14b4290895081bf037c770402181ca0b7c38d80210369095e12b8922804316a413882e50946181c01085070af623a41918e1b0e6d0b962d480e50a0e06dc02a878112923dd463f42a1809a01440a542718e3615540da42438c52169432e82430541074e17285a30e0d074619388e8837303e4209825a81cb1c6c0da85a90e3603940e8857d0c56074c1388e85099a21a41f985e507660efc0dc85290a5a27c20dcc1b90a4e251a0dcc9811366264c4cc834f0371) (ReplayFast.packedGroup 6 0x18240998ce7030e08140a58491070906660cc82f9040a0e020ccc64314160e020b5c2d5192d03fe15a814681ef03fc58e86cf01ee068a07fc6cf13ee2c2a07bc0f71616095458f89f10ae6008430686330eee383410882bf136903de12a8b1f0c1a12e4585401f93ca007c4448ae881570054644843880b309bc28882c2803f007c25b825515e62bac24b805915da25dc0d8850f097e1cf438880f714ba09bc0b54059951625dc0d8805915de12dc41b89e50ada07ec12c84810d7e068413a85a080b312dc12a8af3003e2bac2df83cd033214fc0e3880914b9007e3678ae913ee1b3c00f83cd15dd007e367825515e62ba400f85810b2e2bb402c8af10c1a03941cb8e110c660b043bc81c31aa607bc2c74059951614dc43989e4803f007c05589e4803f25dc576801f01fe2ba412a849903622bcc0d28af10a6e03fc5748aed093206c412a8af3034a016457841a581ca313a02cc05910122a2a07fc0590c56007c25187bd0a662b4427e8af3035e07142ee8539048e2bc407286c480b3007c2ba801f15d20e5c5788537151617644f2401f95162bbc576801f01fe091c125824913ca069452e826d00b22ba412a8499036232d4579873d0e86161430c8e0d0ed6192c14383b3085611247cf8ae480b30a8c57880590e662bca02cc6470b0a384418c82c110a211240db8eb900b20b2a151c57d0946188c657853507321da427e877301663d420d2ca8b106a09fc3668af30b0a069457486d915e23b0470883190efe057c33683d10b9106960d88b73099903fe00f8a8b15da2bbc07f86cd15e616141e985cb15e21d8c36c873f196a2ba207fc01f15162bb457780ff0e662bcc2c283d30b962bc43b186230e7e32d457484a31d7d03fe52e801f15de071411d81a515e60954313878b0cba2bc416080ff0f4906961368aed0b0a0f4c1e785cb15e20b043b187650e7e1b0c15b8cb503da17fc57489e5035e0e6200fca8b15de2bb441b850701ca147c5788ae90c0a4084151862309461e2c6578a5d09fa2bcc13681c504760f3c16082bb056e13cc0d280b306763d44444801f1d0a134a1e7c619079e0a121e9c0e51bf90f3612a8af315e225dc57485230b7e068c2a2827f1d821dfc33683cd0b02161c2c28aeb15da12ac31584fb1c5e3d1c2b989e4879b14a441a8e11063217241f285ca878b0f4c1ab87cc80d3030403443c3962a2c842c68b18877325a44eb43998a6a1f0a1cbc02700290db616982f486ab143c24b84e0865b03943194329812e1544260432189d23f4204bc3890ec1004634e86f707d60e5c008809685d300fc03288010182343216ec0b31dd10ab626280af04cd0a9e00d841484cf0344133429d8c4a190214dcf111fa2196a14bc62905ae0a5c81e40958bf2025213cc0211c21097e2588b3a84bb1edc35b8e6883e33f943db82b6832f17f444683c2832b1e7c7378e6c81fb1d2407e41938e560f7a0b9c585099905ae2c684cf1f4a133208cc5091ee6161c1cc81990e7a1cfc1168e0d0ec632e42e485cb08aa0d52083c7d1082d02562fe86010539008e13782df1ef5004e314829a801f009c00a8023001e02444e780291b5d003e0118027002a12dc00785070a460b74285400f8046009c00a85710c5e12dc007900d054e06ec32285f50be2025446e8013078a05ac5e6823b17f2041c60882830d56250a083c44105d20d9451340138ae219142f888dd1da2403413c400f804e18bc00a8023002615c425b82a7020e15043c98597032e113c007811906520972007c4dd06d2165c22787930402065c11d8013003215c40c981730e2e238c2138b9d0bc2014c0ca8ea3001e034403b41938b2e152c7de85da820f12dc0dd862f004e0a9c00a8023002600640f88d45109e041c0b983cd094105ce2b88329055a102a083cdc90882152c0b98fbd1ba2177423e866b1a35004e2b884bb1e363e440c985f11e6e004c08382b504bd0ab62b8832106da0df212ec019143a12a40b54195865a0ee43924023804e005425b8195004615c45ee854f06da3b44396408f811e31e20cac027096e065431781bb055a09842a28d451b26079c34f41f98bee1c0a0fac4450ac9008e0488571004608644288f81028e07d40fc80e104ce0e04828838483e309742fe81f0861315c470d825c804f039401342e38ae23e4428c4027804e18244ca4281909611a2117c57f1fee07567c88e130bea0b4c17184671a0608bc32e402783aa0a0401382ef2062214470982b5033a24bc7a5402783aa009c31784b7055621141f742f588da273a140c1d50c5e009c2a68091028e09647bf82b5206107560ea8027034d0756317802703aa153212ec36f0ee907c61b7891f0f5604e423941d58ae218bc726863f03aa06040c382ab0b3a221428b41d58ae2393431f81d505a207c4050856683e30b4431f857103e2167444241d5912a17d417a82b904ba04bc2b88e4d0c7e16744428a22804f075431784b7004e15141848e12804f0a0401381d50c5e12dc3be854506130aac60e41d5a00a062c2bb8493091e0fcc1fe83090c6e07543bc4309926a118c184855e87fb02447bf899115c50756013818b09260fcc2bb8e4d091e2374224818b0c5e0aac2ab843304ba0b040ea83fc8a9b12dc2a645b1830607c22d5c4c312f1102e4718201081516a60f980b48b471604055408586de)) (q (ReplayFast.packedGroup 6 0xec6b68c7d07b2022c019412b9ace005c6b1838b068e02dc33a867f0dda0eb437b80bb002e0334078807d1ac234240678d571ace358c1c583470b7e17146b7812b1abe3a6c26b8ee706ee3592095c2c1018e0bcc409407d819a34240678d571ace358c1c58347016e028404f803f00fa345c03284d70cea19fc33c86ef0dda04ac2df85c51ade3a6c2db8d5f0a8e0544189848b1aaa158c6b2412b9ace033468480cf1aae0e2c1a380b717f210641d88d6508ee192467e806f029a031c09586d51abe35bc1138d5481e30b54684407d819a033c6ab8d67068e028404e80991ada0e542e380f70e9a259200bc0bb068e359c0508bf91e7e35840de8d6d002e314406783951aae3d242e3867d01e21d446b2830d09ae14bc2988021001d005e5fc80a1017606f46b68f3f068e359c05b823f1aae034400b817d1ade01f418683431aca194c20c85bf08dd05f61c781f080fb01f405d8bf909e208d41bf40179a121c3c38686790d06005c0be423588e208d211fc0bb1ace2fe405081bd1ada0d1c12385c71e220c4407b84f50bb906f61938f108177359c050809d013e2fe46b5838d017611f46848a0b01a231446ab81bd1ac608dc1908341076a139211bc3471ace02dc6b683690b8e3eea0decd6b013a027c0508d6708fa34245058c51007203446ab838d068e02dc7dc86850d161bec33c86ed06d2010c19a83ad0b7e092435c8453097a0ce46b084d7099614fa05dcd6b01760c24628415382ea0d1c04e8679059102ee05d8d631ad60d1c6b380cf019a355c684823f1aca01cc0a98d6f044a171411b41539aca0c0c0668d09019e355c6b38d6b068e16040de81531ac106f61c6803f012e1644387870d072607ac0f386f30e0a087c18f84cd0915054e6b28073019a34240a980cf1aae359c1a380a1013e06f46aa821f0cd208dc26b85bf077616dc7878254837b013c6b280cd1a12033c6ab8d67013e0a7c19a82091eea06f42658272866b12b42538d30853f0c0c0398d67071a0d1c05b80a1013a027c5fc86750cfe1bdc06386ed1dce0cd46af83b109ae0fac2df83bb0b6e331c32a8561001508fe11f867f0dda0a7a11fcd67071a0d1c05b823f07550a7e1a38d67071a0eca11fc0cd1a12359c1c68347016e1c2c14f80cf1aae087c6aa82251ade08fc6b340bb9ace35ac1c68353017635941cc8c51019e355c112821f079a35bc6aa870f0cf208fe0458377047e358425686a0873335ac184cd6705070e347dc868b0dda0f3200bc347013a005c2ca40bb9ace0e341a3809d079a1c3c38686790e0a1a0c1848d57019e03446288d0901760a0c2ca4017802e0472184cd670446087c6af8d5506120e646b04309898210b4184439981423d421b4c6f500850d4e6b38d6b071a0d4c62880cd079a34246b3838d068e02dc385829f86d20a7c1cc811c879b0d1c6b383b3816e0eaa1b4c70f0e1619e421a800100c90d4e6b38d6b071a0d1c05b806d06d2331c0ae835286d3359c6b5838d016e0da41d4c29f07331f4467e4369868e359c05b878286bb38bc6b243538d1a1e0a1a3c3f901420d1c7a88d60868f0d446b342278ac60ac411a822720ad0c667828cfc86130ad467e42f99a12027416342d5823a048406f8c7c85931654163c11d024209d2161cc51057f00e4151c0b701010a66347868301050a0e08e8275802e31f2128ccfd0fa2331a0bec0bb18f9030e35780c308fe05f2116cbc70c89084e0488854842304dc2924201804237920edc309034d075e36585d1011e25ca02ccac9147e0164439874f00b328fc02c81f304a240c202cc1d7174628fc58a8211016204bc15c8201057617ec5c481fb075216dc32e8a3f03ae04bc15d81fb00b2076c1008b89057218045408ba50ad636146ef828319ee05c47cf8e03089a2dda108c1d7147e084c1088ba10ae63dec0fd85ff07e108461098211045a2e940eb8ba3171222645bb8c99026e180420b422d83ae0164192421383ae28fc4558721014216ac45e85a4842328fc107c35d0a9d075e0eb8b970c0e222c51f41d785a60b3c51f81d70ae607ec72683f083af2e8c1698ba500b22a0430c82c1174222a43c6873f196a26aa02cc16b059a3e3c02c85ef03ae191475c8207041d075e0b580590bde075c4e38ba283af01645b28b890c522e940b58ba1197a049c1cd878d0e5220cc7678b7680b33e3c51f81f703e609bc166805903ae0a6202cc2cd00b1083e367802b172d080675c820104b228fa100ca3f1d72062c0a3820f04263a044d58b970cca14f40d88bf10c8907fe307885d135d07e61a9834683eb20c403a899083e317041d641a182d6069a0ccc3a7091d05ae7c7819902d607fc13788b5197a0b3409783691446061c05a419982d609bc45a8cbd059a04bc0cc859b0b3a2054673419982d615b4726856482d727b40cc802102d620442e6853d037606845f8877c834320440dd85cd02d614f43be819900423e3c100826f02d607c4166827f1842300411681a10dd21af4296879c834300841668c210be215c47c781ff04fe0b1c164815f02a2191c61f8be503ea061c425419982d620442e6877d0c0e199429e81bb036e2fc20b5cf8f03fe204465e82cd03421df43218f4702d6169c0cc41a19f1e07fc13788b5102232f416681a102d607e405a41b792b228da0d0cf8f0aba3e3c65e82cd0c8a) (ReplayFast.packedGroup 6 0x10b41944053800e01165fc87ea8063001c0088d090062050c63e4031808a35840088d090236331c0b180330fa600c43e88cfd17f2045404a83511c5e3c4c19f801f1aca0e8c6df8d6b088e09542168afd08a20ca2022c007002f2fe47724007802e358400380b11ea2017466380111a12001c0b38d6b1ac60fe41f5801e800f017408f80171ac2011402e8cc718a200446848bf9023631f4029805700d2131409e848919fa35ac06e80071aca0c1c50c406997f20044684804500ae10cc02280111a1201746638bf9002e358408d8c7d00ae357c0ad8c51017e04f43228cfd01ba01a46b5838d000e22946b28d550aba081c0d34069817e01b40008f3f1ac60e2c4528d55000635bc118829880bb0044684896b0fa20522022c0111a1201146b4811f024625ac63e4045802e35840088d0917f20114663816300ba0d641fc8d6d060a00cc19f8115012a139202ecc510072355c02e8d31095a01fc769825280bb314400b8d610072355c05f805d1e5a0da202ec055099606ec45c9030808b314400b8d61007202fc0088d09023631f409e8cfd02aa01146b6839506b23cb4129404587b2314401c805d1ac60fe4022838b0b7e010a02ecd5700da12343b78d6f095a093a022cc511ac60fe402286a70a7e0c1c26b86f91ac9011626584c7095a086c4a34043817e20b4040401786a231440088d0917f2010c00b80571ab5005e0088d09002e02fc5fc8057008a3cf434586ed0ec20eb423b85bf055a00446848f3d0d02357c00b8bf90302017411482070c8901766af80bf00da1a340ad8157198e33f40738116808b00446848bf900ae357c00b80bf00da000479e86810d161bb41d685bf04c60874119868d02b6055c6638cfd0b1e3a8a021cc51008a1bcc6288043008b1a147dc40439aae011403680111a121bec33c804306d23d2425681e700ba31f40348d6312d6331c04c839d064235ba04cc105003d01a663e80111a120bfc1c58337097a0c7c30d849712d63d6c09e8cc70e9633f40aa839d093901760088d0917f2046c663805d1ac600cc3e9803101d6139419f405d85fe0c7c25b86cb0fa501463e98cc6802f0e3c1c68d6f0f5a35aa008c01102ea047400b816f02ea0b1a00bc1750fa20472008c175024231f408e826f02250006000801118a1000600b8d6b000234246b3847d050500060008685013a027c0508a0b058500060288c7d013a027c0508a0b18a200041a386790b2a046c0198cc680a3027404f80a11416314401c80d1002e35ac00085fb0c020d1c6b3809917f2038c09e8cfd02b2014402e819f04820bf40348395037e12dc2658d611e7a136418f40698002027404f80a114163144036803901a2355c6b380171ad60e341a384070446087c6af82b11aa9017604e809f0142282c628803901a20d1c05b84ad03910146068809d013e02845058c51068e359c0288053095a35840218ed31e7900ce07487d28023359c00b8d6b071a000405b809d019e03346ab8d09002200cc6af822302f60ea4357403381d21f7a008cd67002e35ac0668d0908fa033c6ab8347016e0284663811d13121ac435786b50cf2004437682e90066358c1ff8d61067a13a46b7401780020d1c00b8d0900fa01a46b0805d007e05da03ec151029e357c0878cc680d3005c6848069198e053c02e80011ace02dc79f8d63071601f4067804f1aae02f433c86d51aaa06a405d807300de359467e80ed0f1102ee00080171a123cfc6b1807d019e355c0348cc7029e359c1c580b700ba013c05e86790daa355405d82b11abd02f60008d67066a00cc0cf8fb28177005c6848f3f1ac601f40678d571ace0e2c0348cc7029e01741a380c70cea1abc19a803306b6132c23b82550bbd01a600080e91dc1017617c8017800217fc2fd809d17f2005c6b0805d0016331c08f811b09123b2c63e405d8142027c04e8a0b0256314200bc0a1013e02745058c511ace1f9c00b8cfd013a027c0508a0b18a2359c0368099142e355c00085ff0bf60d1c5fc800b198e047c0aa839d1ade13e46af82231ace0d1c036839d1ade00042fd809d0bfe2fe40058cc700723ee402e89610d0a358c6b28679061a13a41b44017813a027c0508a0b18a2359c00083471f721f5c34080170dde122427f8649085201a200bc017023d01a62608d6480670d1c2ca806918a2033c1ca401784de3a8a000c0331ad202f462880cd1a1204946b3847f019e355c1a380b7002e358c1c580bb1ade08942e283ff10521c2c000803b0d1a31f40a6814119f902ee6b380171ac60e2c05e8c51006635a40668d09019e355c05d8347037a139c00080c302fa357a061c12502a2031c06141bd9ace02f462880331ad20334684812508fe02ec05b867b0d6605f43058d5e82fb028432c84930e11054e33f86ed012e0d72095c3470fad02f61a380bd0fad03c61c48d64817b00cc6b4809d023e048c13a4033806631446b380171ac60e2c05d83470142027c04c807d1a12285c6ab8237025602f40788d60817b06bc04c80a1013e342450b8d571ace0e2c11b850700720d1c05b82ff057e1a1434586fb0de61bb425e8615063e02f41d6861b093a3dac3e3412b9aae34c419a8ed300fd03c62658255100501f6628803902a61a141514033802e358c05d83471ace02dc06780cd1aae03c403e8d61009e04ac19a80650c3e)))) (q (q (ReplayFast.packedGroup 6 0xf1c2fc8437056a40c422f80a91676005a023c0a92012011c16e881c808f034422f865f0cc217e411c843f0742011a022c45f0f6603d422f80451676319a022cacf0c0e0e840228558808f402422f80770cd62d4421b40459112117c4a785ad015200544ef4043926e06c44694013855e004a017c86f09a1006e2bb801b026e261a00dc577005e0dbc00d80430c8a17d45c881fd090e0d943394043887a121a017c5770c8a17cc3ba401b8aee011400d81390c8a00a4017821b042a022c00185da805f006c2bb8645159e01140178209070100be01485f50c7215dc10b82b7011620c42ed401b808a15dc21e8367003619142fa802906ca0ae415e8a130116010a00dc04506d60d9c21e807b0aee00bc00d827708220d9415e8a13141e022c10d8acf0d9501168118085090e15dc36d40438aee085c10d8b9d03ee0bc2020c57f042500fe0c6818505b2256c05a403981fe085a01ac62f0d3100ce0f982cf057500c60b58026804b0edc12d40178772005c0dd8545055e351200bc55513bd0046501800788be0f1c122865e8003359c0228d6500023584180803118fa00ec00380c506a2200401c8cc30cea19dc23b84b70dde01a412a84c1089635aa000c001060a004419d83a31ad6359c665826b002e34240228d65000e2fe401280330fa211ec04a8cfd09ca111c2168d6d06b22412012c001074635ac6b380c51ade0e1c26b803118fa00ec0228d6500e6001c663815d006a00946ab85c5044a06d47448d5f072a12b415a84cb00aa370a01ac15d018a35bc0228d6500e63554815822b20aa1a3c3988705090611641b140259ade00041d18d6b198e057406284d7006231f401d80171a1201146b28073004a357c11881b50b7e08142d98c50804b02cc177826720922d242204011806a359c0008025091a0c1419d801f07460d5c6b48425167610840228f95002100d60298000804b359c6b68359003d000600b8d09004a058c0228d65006231f4003803b007e1f4c028804301d6045467e8001091235ac6b383f902b210b4062809a8003005c6848001006a063a01fcd69002e3424012816300622fe408a8095053a0f740244035852e105c0084025998e358c0228d65006231f4003803b006a0fe4012805e806b331c6b183eb07ce35ac6b483f9002e34242448167006231f401d80451aca358c1818391000e359c06280650cea19fc37b86ef0dda16d40ee8361075a160c2148e011add009637e87011c6a19fc04987e4802f01046288025002e3582012c0251ace11f40228d65000e00e2012c0251ad201146b2803118fa001c6b38041019211fc628803b00720d5c2738d610cfe1bb401f40259ad6015c1fc8007006231f46b5803b0182019433f86ed0cea1a9402b8d631ace01046288025198e053c02e816d063100966b580470082314402780751ace007c02b8d63008a35941c88303000e00c463e803b0182019433a86f7066e186c33f86ed07e601cc0008bf902e201740a6807d02a233f46af80e71d4620c414a8d6f0616136c01a81910cc6036406d87710049017603a80451aca0e4418186f7066e01cc000868d043a02d41d38d6f0b160eb2023c0c1000e00c463e8d61008e01146b280571ac60e44181808100ba19dc03240819ac201146b2800708ee00e46b3405d8de21c140188c7d008e01146b2805d06bd01a637887050982017618f8429096e0954235405787460cec01883c100d10116717804518a200c463e80571ac2011c003805c80a300c463e80d301aa014202ed02d0ebd015e1bb804118a1010e07387d2808300c463e805d0086001c0188c7d0082359c6b483570ebd010e04080431ace02fc0188c7d0082001c041875f0d0a0fe41ac869b060a35b407d83cb00a61dbc19d841f00ae21ec69540819ace001c3f38d6080d3014c210405d81aa035c128404380ba35a42df8d67006231f402080691aca0e241ab804280d338bc02e8d690b7e359c0188c7d0082358c1a4838b008501760188c7d0082001c3af8d67000e1f9c6b085bf017e0fe41ac8e2f060a35b448c80830d161bb41d7847704d614dc2124057800e12b422b40539ace014c182833b070e00c463e803b08ee2fe402b800d1dca314202bc0531ace0c146658d6f067602cc0008bf90b7e17146ab8ee50b262122029cd6108ee015c6b3403990021e1c04b4031806211dc003803918a2050c0a08d0919fa05340298d611ace03240bc86b10cf22002029c039002e314201fc37701e20eaa01cc03100ba358401c8d091ace00fc2478f3f07f100e609e8cfd007225ac663403980a600e405c8c5e80bb001c3f38d6680a71a94094403f8192001c7974031806210846b484050063001c6b380311ad20d5c483803f1ac6014c1828d67006235a423c8f091ad5014e6b380311ad200fc6b18d611146014c02bc00702a6200201fc0311ad2359c1a4803f003d014e23f84791a1235ac1d18e26807f0f8c1f38d6b01be331a018cd6707b235841a883cb000e00fc40086770de211d418e8d6306020d72008c00708d612bc6b540079ace00c400380111a1200040a18c7d07f2046c663816300a6063c02b8d6b00ae058c08a8111052e04d4165405782c63b842ad80eb052e041c2354053800e2fe4322805306f63582029c0070022342409f8cfd028631f40918d69091235ac23b80531aca) (q (ReplayFast.packedGroup 6 0x24400d877903861ca4016806f00e602747b6803110fe3d5c5c18856813b01bc03988771eae2e0c4294091805a226c018832280e32b3c44487ee80d71de403c802d013a009c050807100d622243cc889705a607ec496406b8ef20284038802d004e1ddc706806b0146201c44b88a10c2607ec05482c101220bd2054c64d18ba160438f820c814722240504071805a009c0e1807300e2154c6be8f93041a160439988891141028601680270d9e1fa204ec779038601e404e8f6d0e5201bc03980a302d620cc05040a3805a00c43f6409d8ef2028c04e87790146181c3cc8644813b070c394802d00d601bc0398071087202747c9820d0b021b343f9826f1f1e0b340fb8dbf032e216c7ab85cf110d028e0e1816b112e02747c98723114101e603c87e2813b00b40398071184e013a03cc0a3013a209c016807300e202a43bc877703863834055882f0aa620944da82c104f2317403c40ab81521de40e1872901460274413802d00d601bc039826f004631fc4e08825015607dc40d8f6d041a3d5c4108817032e36fa054c02d0146008431986111031028e3f180a30d9e2082051c02d0fee184c00a809d104e01bc039851b0c661de4394821110363d5c0568816813b00b45678821001e01ac04e856d0fc6208c7ce85f100520ef44e78f7b010e0b6a04ec0a3159e208423b802d00de01cc4128f6d0fc61d5c3ad89030ef61cbc40b804f1eae0272051c0a90d9e028c41040a9805a02a441280e5016209ec41040b1a016210c7b640a9903e00b43678821001e1f8c137851504223dec417881b0582113410040a383621f2a050c87f1eae02b442b40798b460832016c02d014220aa026c28b1cd100b6050806b009a1fc401688b3104617c44e980398ae607ec2d8402d8fe20134160802d031601cc03882d3059a230440686190f2222ec2bc82590072021c24781f50bb50136016818b00e2013446087f11efe222445d87d9113a147c0d8806d02e622ca036c8230bea3dea026c06b0eda07543f8402d81421efc016804d0142220c03c806d10b101e607c840d1ce901b605080ad0fe10136016888f10ea218404983f300de173403688050c42340c224804c80db224c2e6880510c2024c1f9806f08b2013646f87b0805b028402688b300f223040378073034e04dc419803306ea203430c802d117636bc18a85f517be0d941cf80a2805b04dc460806f00e601b403885bf0b0a1e44160809104160aec0168c4c809b01ac1b881370fe207ec1998f83068a013450e407985a610ec09b877502063e7c09882bb0cba000c03c856312a90286302876d0c89027640d882f000e207a04dcbc5177e17145e440998aee176a04bc0931c89025612c85448127397c4ff408b878a077c0fc408583de272a004c1c704da187424b81b10e821cf43a386df0e221b1c36e82850512137c1aa81ed0e6a056c11885890496046c0044083885e02b41eb408188ca059449a407d89d23c2459d407b9386009c4e440658e220d52022c07b121e01144858065009200c4479407b808a1004485404591e61b3c03d807d01ee017c30282550092244424c851f196a06c42c2873d0e8e0a1c70686dd0b9a23b413686190e6a378c326866701e610ac1608045120901f6622807b921e019412a8049122212640d281b100bd019644488da80bf1b3c46688c500be015c03288d304ca00c41cb85210c6e233c7c7877907f607bc0e188c91aa61b942c086cd11a9019636789f71199017e461887b00ae230c46286cf119a234c01883970a4213b4464831b081e244a012c05f004a1824480402592e201944d8805f13160bec03d8963004218dc3bc87150e52017c41981a1004a266203dc065136209fc01386cf134901e60c583a480eb12ac03c4069813a095a02fc97100d2017c4c58075055601de0c58833059a3e3c0b584ed1d7234840fe816907aa098a03ac0691362017c4c5818b05ee009c62c89a480d3397c20e898b00bf017c4d880658c0a384c4ab405f8796264c13480ef0c6a255c3bc871500be222431689ad01ca2d844d2405f80be26c401889ed1349017e1fb895680bb2654028405780a61814709894680a7260c4b2894700a6015c12a8049130a009c3068ec10ef21cfc0e181e902d625fa02bc889128d014e010802711120122028c6cf0091013e0108ec0809327ac0298049152215e414980e51d823b4456c80510bea015c224804f0f2a2bfa02bc7771c1a0a4c73e8b7d0582326457b404980be015c52f829301ee007c30b805d161a008431987771c1a01940248afe80cb0a4c22d839b1be2160458486a3160d017e57b805d161a0a4c30680f700ae297c01086330eee3834548801f03c205ac584405d80ae297c2e68a90809f013c149405784fe068c029cb0d0c0a014670989ea809f114400f4049852603dc0108a9102d62c240c5832e8003071c42281d90001011e38a872900490116322820b06f22eba008c2890dbe1cf2003c32b1242402422f8045031204f421b84430bf2001c1408010808b117c4cd8045008e0114804845f1401011e281845f078e17e4243843e808b011c22f865f0bf210fc1868be3008a02a415481b8808f0114023845f0092027c05080cd009e0f8412f404f809e0f1c7c8857f0152005a027c0a90b6e273c00b4049a012117c024866b07421eca024c045008e) (ReplayFast.packedGroup 6 0x151420f85bf0052174c23b81bb186a2fb4009838f007a003200cc0030c0a18241a580188027000c3218013176a0d2c4248bb28027190c009801b1c5e007e3ea837c8037000c3028609185e00661a68423186d004e00186050c120d2c1a883570026108c61840138c0a18243ed40099872000c43c8e9106a230aa001c0030c0a0172001c0030012004c2b685730ade068c0b589cc8027000c00f801300e61ddc70687790e7e006c01686470012000c00c81fb0d9e012400989b5005e0b044578495035e008425f40138d9e004c001402f810e02344da826f05b63e0c4e9813307e9006e004801b139900b600f86cf1211007e004801b800600c402840098012000c028839700e61de439f84b704aa039458d802f201500260018051072e01cc3bc81c30e7e03940048499207e402c18b81af070600aa004c0030c1a01441cb8a9513de20cc57c80ad15ba345402240039532006c07b80030d9e09540248b2100122c640d381ad0081002636782551642012400d80f700062c0c426816b14ca27cc0fd83330ae6060c0d7807900b2002401640038006299400f82d316421864160801b01ee21344f9888900ae01240d6833103621fd402c8b19007212ac4e9401f88660aac001c18b0086006c07b884d04de05ac7c782cd197a000c58c8eb9026601dc5908585040a052c080801d0a26012c4448095040e06640d68c410c89006e00f8a99197a006c3e8803280372a6400f82cd00362bec58181a10dca2c440e88f7f15c22c840ba8dd5032900ce00f8a991f1e07bc0b58b1900ae0b341378acf0006029402487fb03620f0c23084cc803f2b3c024805703622a64532826d13e615e412a8b210c32006c57d8ed115c20edc41d805910fa2c6424c86670e7a2774805401b93e62a642bc898f0036180409b877500660dd4425812c8037007c426844906ca006c07b8035000e11744448b210096012430b82c10c9e1e3439f8057196a00e458c403580360d9409b8e391f0600d420b404b856e01a42d44035806a15f470d403596422c6407b85850892007c30b864b0f1a06b4024802f13e61cfc30085fd20162c644e98f83026e0702017c1b100a5004e0078048802315bc252862f006a150c017400180220004009808300e218bc28680168027004c008c04b0a2a0042025c01100e218bc01186cf002d004600081a7000201c4295801100e218bc15781928023222403880a900e2000403987791382191c023805f155e2ad481c8ab080030044000804b01070214058882300e20fb4444862f0105021605883ed111219c2041c53b0ff9012e025800f009602c44f6807113ad012e00380730ef21c54394899b191e112409386470096017c4fc8a091902016e3678a1a80971b2421840018026016c0e982e70002012c56780a71b5e18e40148a03016a0a8404389a2802718bc00980b080b72b3c03880830a2a100a009c5990d121024048401180e218bc0094001815e004404e800700b602cc31086290162189c02c86cf015615242fd8001117a2852000c0b100021d6438c87130ea62d2c4778a87010a35f202dc0b30d9e027431386210aee403402d865306e6123a059c5ef1c26188431489df016301c400a40118c4202c40088a048163222404e80070c4218a4313801100b215245368b4110762632008c62900e20042057c5ef0ef902ae24b849f173502762f7890080db01b40d94071845e02740d380710c5e0aac171409d85a618bc1928071800640f403881810d9a061c2b4407183421b3481e82d70b5e3ff4038872102da04b2038c2390a390196065838d02be1bac04e40118d9e003c550400984da142430e81c7001206c40388e8f00221cf41f480648153259c544806111e900be0178eda814b12144398fe5090a13ac57140a385220432016c02d02310286016839c813b00b434a40918a822b3c2a1406d8c76018a02fc05f04aa181c02e405f95fa3bc44ce40118f8e071c0084043815e0b44097820280070b9c36682d7207a16bc7c7816b000601a40b440018002182470988e68003239c107804303de239c48e80011276017c44489371eb206c43ab873b1892243a021c06d00862224473406d91ce22244738001127624dc47f805f1f1e23c4155806d127a147c259828700b212d4052406d8af2120412c8cbf0d7e085c09f8e3c800300043678936800300044a088ff0f82239c169836d03f61e844bc8087057605b42614001800215cc47340018c8e12dc00088ff0f82239c0fd8333030606bc03c849b058201b203cc1fb05890006473805f11fe21f40b5805911e20aac00040718a1e2aea037c571111240c410c802903ad01ae1bd8147029603844f0404f83ee065a016c02d00d60284072806f005a01c407280a3012201ac03c80270162013c04e88b680e301e40168031005a028403888070c2602442b6806b1da2214c43180e50f91028e050802d00f2028c01388070c2601ac19640a3814601c204ec59f013901c6016806b009e008404880a100f201c445040a3835e06c4016806b009e024403c87dd02c21f12050cacf01230244035802d0f76382c4364091805a01ac050802d0c22184c04887fe8143401c319852700ad02764d7820c812300b403580738042020c31b40718b3e020c822820c80df01bc308886280df18cc016406b80f21de40e1806b00e2))) (q (q (ReplayFast.packedGroup 5 0x90a01dc00d0126251201cc00d1a3e06ec264801a806f05fc001400b8c4239a427184eb00161fea01ac621010200d44ad81ab016a0b847344035800614fc14d81b2806709f41ed4005800a1df2005c005001500c60028994805f0014188402d800a2252014c0050c05009e002890080431b3c007c00f003f00844eb80ad0042000c00080151542275c20782110052007c02387788043000c0068021004e0b9403880290ef21c5447089fd0eb22832010c027001a01c431780030042007c51c807b11c2106c70387770e3a17b45064021801a00840ed40299cee0422012c0050c8a062c0354021800a19141df8775031604dc752401f800a384c4ca805a803b00bc457401b800a191200cc2cd034e10cc75c827104de3e3c65e82eb040a04cc03b87448027001478d400d800a384a004c00504de18a463f804f0c050016009800500060d341ab8c2e800b001400686430bb6140419080030c0a182421181cc800b006400686070c0a002426b801f004200940028c0517ee21946998e950cea006c2ea80288037003430386091e76019c5f4803700761b2c0808bbe800b008400f800909ae006400686070c86006c0dd86bf032221940028bff0442072c35e86d10499001600688650c86181c0dd86bf03220074365802509ae18242e3802d0062019c01d8101177a08b404d800509d22f0a018c6750cfa3a5436981cb049a087c5fa402d8c0e18142a284128043006401686070c0a0082016c00d0c0e00643028bf703ca00a62a28c0e804307ac0f18020803f007c76e819d1e9601543218384803f00343038605003622040d68c0e8037181400c801b004a181c00f8bff0b8e00862a28c00803f0024302801900360094014803d09ae181c40586bb1d2a1a0c33a810b0baa00842a28c39003e1a843ea8c2a8053135c00c8be717de00142e385c517da2fc42748bf28037006c0f381e317cd006e0068be903be2fda004c019001a181c302853d0cca303c61c8c0103c600942e280091881006600686070c0a190c0e2801b0a7a19947f28c0f187200645f8821503ce06dc4ab895312a217140ff4019801a181c321819b0031008630386050a8a21e200dc6050c0e006c01085450059006e014802109de13dc61c8c410b8a00940f38c1d17e2104c74c801b18422f540ad80a0805b21e40014029801a008460784ef001a3034605834b000500860068021181a0d6400140218042170c2e38c3b09ee30bc1a78002804307ac012401f97e20034607807f176d006e00686070c86066c148823b00331afc0dd400d801a004e7178643003e2122006c0030c0e18143048019185e0d641ab8c331862) (ReplayFast.packedGroup 4 0x18ac70a802880031b3c0098001001e003400c4001800200c4563860d0026005403987771c1a1dfc336827f006203940128ac115860f4c6e388a919de0924032400180e200c40048001005e240c4eb402f80020024038862f015a005a004c0b1000201c4317826f05be24c415c813301fa002415786508047008c010402580621b3c0068950803718bc00d40078126000c0c58025000d006e01680168017003451b4007891e1074003806d1c5e3c241d1830f0eea33d411e8144800f001c04f800b083a3c1c00d802f0af615dc01a402f8036002c001837d1c5e01b200dc00b005e1224035801a800f002c20e8f07005e12242318465000e02d4019806b1da900ce044837f029639fc67a85711c5900be006802f006600c44eb403380161074017848f1e0e2cec310865f06e600fc176813a805f18846818621133600bc15984c71da900be0058b3b000600bc31d832100c500be4cd86211a060aca005c0970016347c017826b060a01f2017c03b05be347c173803909260624017808b000500be7348e6309d600ca005ce2501260a9468f8621001600bc14d400b806e00ec006809304c2389415282e70072002c00140378c42398414d8036805f256c274804d005d00ce12e81cf2099002e7128093054a347c01980a3051e0a34005853f09aa)) (q (ReplayFast.packedGroup 2 0x18bc0118021002e004463f400f80120004367800f124e004c2b981fb003a16f4365806f07e2023c03a401380021b3c007816b0035002601886cf003e09bc000862b001212ac01486cf002a004c2b884ab0b2e1a8c227809902d60f2428282a7173900565c1801380020024367862f02d6005a004c0010956) (ReplayFast.packedGroup 1 0x680050006000446c4005928a00060138007000a0034000400380c2000a000c00100561b3c00540018002003c01680710012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24723 : (runProg 6 (evenMask 217) (s24723,get4 s24723 0) p24723).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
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
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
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
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4479 := (m.poolC true [35, 42] [4] 0 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h4 h26 h28 h30 h64 h76 h78 h84 h90 h93 h100 h102 h104 h107 h128
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u3 := (R u7 (R u4 (R u1 Z89 1) 4) 7)
  have u32 := (R u62 (R u30 (R u26 Z1513 26) 30) 62)
  have u22 := (R u62 (R u30 (R u26 Z1518 26) 30) 62)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s24723 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4338,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1067 93),(R Z5273 u22 22),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2249,Z6442,Z2249,Z2249⟩,⟨(R u121 Z2963 121),(R Z7844 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z4638,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1353,Z5501,Z1353,Z1353⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7102 u104 104),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3372⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4839 u76 76) u100 100),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u1 Z1666 1),(R Z5689 u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2663,(R Z7360 u28 28),Z2663,Z2663⟩,Z3651⟩,⟨⟨(R u78 Z787 78),(R (R Z5135 u84 84) u100 100),(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z5836,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2825,(R Z7623 u104 104),Z2825,Z2825⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4447 u32 32),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z1135 7),(R Z5289 u22 22),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u107 107),Z6594,(R (R (R Z2290 u76 76) u100 100) u107 107),(R (R (R Z2290 u76 76) u100 100) u107 107)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u71 Z322 71),Z4691,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1393,(R Z5611 u32 32),Z1393,Z1393⟩,⟨(R u57 Z2525 57),Z7156,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3427⟩,⟨⟨(R u4 Z557 4),(R (R Z4869 u76 76) u107 107),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u102 Z1743 102),(R Z5707 u100 100),(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2680,(R Z7469 u104 104),Z2680,Z2680⟩,Z3719⟩,⟨⟨(R u65 Z847 65),(R Z5176 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u71 Z2019 71),Z5864,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2859,Z7715,Z2859,Z2859⟩,(R (R Z3978 u76 76) u84 84)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4494 u100 100),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1172 71),(R Z5306 u22 22),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6710,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 (R u4 Z339 4) 7),Z4731,(R u7 (R u4 Z339 4) 7),(R u7 (R u4 Z339 4) 7)⟩,⟨Z1553,(R Z5639 u32 32),Z1553,Z1553⟩,⟨(R Z2584 u58 58),Z7212,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3505⟩,⟨⟨(R u78 Z683 78),(R Z4903 u76 76),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5777,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R (R Z2716 u84 84) u100 100),(R (R Z7526 u28 28) u104 104),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,Z3778⟩,⟨⟨(R Z915 u90 90),(R Z5215 u22 22),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u121 Z2117 121),(R Z6130 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z2884,(R Z7755 u28 28),Z2884,Z2884⟩,(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u4 Z161 4),(R Z4595 u107 107),(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R Z1230 u84 84),(R Z5450 u100 100),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨Z2431,(R Z7029 u104 104),Z2431,Z2431⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u65 Z418 65),(R (R Z4778 u22 22) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u93 Z1594 93),(R Z5670 u100 100),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2637,Z7258,Z2637,Z2637⟩,Z3574⟩,⟨⟨(R u71 Z733 71),(R Z5098 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1894 u38 38),(R Z5801 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2758,(R Z7589 u28 28),Z2758,Z2758⟩,Z3824⟩,⟨⟨Z974,(R (R Z5246 u22 22) u32 32),Z974,Z974⟩,⟨(R Z2188 u110 110),(R Z6310 u28 28),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u57 Z2939 57),(R Z7798 u104 104),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4202 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4358,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1108,(R (R Z5277 u22 22) u107 107),Z1108,Z1108⟩,⟨Z2253,Z6490,Z2253,Z2253⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z4654,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨(R Z1365 u28 28),(R (R Z5588 u32 32) u100 100),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2487,(R Z7130 u28 28),Z2487,Z2487⟩,Z3378⟩,⟨⟨(R Z514 u3 3),(R (R Z4843 u76 76) u100 100),(R Z514 u3 3),(R Z514 u3 3)⟩,⟨(R u65 Z1694 65),(R Z5694 u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2667,(R Z7413 u28 28),Z2667,Z2667⟩,Z3670⟩,⟨⟨(R u78 Z799 78),(R Z5150 u84 84),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨(R u7 Z1981 7),Z5845,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2831,(R Z7648 u28 28),Z2831,Z2831⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4462 u32 32),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1143 7),(R Z5293 u22 22),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2295,Z6614,Z2295,Z2295⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z327 71),Z4703,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5616 u32 32),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u121 Z2542 121),(R Z7165 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3446⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4879 u76 76),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R u102 Z1756 102),(R Z5757 u107 107),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2684,(R Z7479 u104 104),Z2684,Z2684⟩,Z3735⟩,⟨⟨(R u65 Z854 65),(R Z5184 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z2047,Z5870,Z2047,Z2047⟩,⟨Z2864,(R Z7734 u28 28),Z2864,Z2864⟩,(R (R Z4002 u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4504 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1189,(R Z5310 u22 22),Z1189,Z1189⟩,⟨Z2401,(R Z6912 u104 104),Z2401,Z2401⟩,Z3231⟩,⟨⟨(R u7 Z343 7),(R (R Z4758 u76 76) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R Z1575 u29 29) u32 32),(R Z5645 u32 32),(R (R Z1575 u29 29) u32 32),(R (R Z1575 u29 29) u32 32)⟩,⟨Z2599,Z7220,Z2599,Z2599⟩,Z3519⟩,⟨⟨(R (R (R u78 Z703 78) u94 94) u110 110),(R (R Z5063 u22 22) u84 84),(R (R (R u78 Z703 78) u94 94) u110 110),(R (R (R u78 Z703 78) u94 94) u110 110)⟩,⟨Z1823,Z5785,Z1823,Z1823⟩,⟨Z2731,Z7539,Z2731,Z2731⟩,Z3784⟩,⟨⟨(R Z938 u3 3),(R Z5220 u22 22),(R Z938 u3 3),(R Z938 u3 3)⟩,⟨(R Z2131 u107 107),Z6166,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R Z2899 u54 54) u64 64),(R (R Z7761 u28 28) u104 104),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4138 u32 32) u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z166 u3 3) 4),(R Z4606 u107 107),(R u4 (R Z166 u3 3) 4),(R u4 (R Z166 u3 3) 4)⟩,⟨(R Z1234 u84 84),Z5469,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2443,(R Z7048 u104 104),Z2443,Z2443⟩,Z3326⟩,⟨⟨(R u65 Z427 65),(R (R Z4783 u22 22) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1604,(R (R Z5674 u100 100) u107 107),Z1604,Z1604⟩,⟨Z2645,(R Z7273 u104 104),Z2645,Z2645⟩,Z3609⟩,⟨⟨(R u71 Z742 71),(R (R Z5119 u32 32) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u102 Z1900 102),(R Z5815 u107 107),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2769 u125 125),(R Z7593 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z3830⟩,⟨⟨(R u4 Z986 4),(R (R Z5251 u22 22) u100 100),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2204,Z6358,Z2204,Z2204⟩,⟨(R u57 Z2946 57),(R Z7808 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4231 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4422 u32 32) u100 100),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1115,(R (R Z5281 u22 22) u107 107),Z1115,Z1115⟩,⟨Z2257,(R Z6534 u28 28),Z2257,Z2257⟩,(R u57 Z3021 57)⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z4670,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1375,(R (R Z5592 u32 32) u100 100),Z1375,Z1375⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7140 u104 104),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3385⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4848 u76 76) u100 100),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R u65 Z1701 65),(R Z5698 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2671,Z7420,Z2671,Z2671⟩,Z3696⟩,⟨⟨Z811,(R (R Z5158 u84 84) u107 107),Z811,Z811⟩,⟨(R u7 Z1990 7),Z5850,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2848,(R Z7693 u28 28),Z2848,Z2848⟩,Z3884⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4474 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1149 7),(R Z5297 u22 22),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6638,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u71 Z331 71),Z4711,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u93 Z1484 93),(R Z5626 u32 32),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u121 Z2550 121),(R Z7192 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3471⟩,⟨⟨(R u78 Z629 78),(R Z4887 u76 76),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1771,Z5765,Z1771,Z1771⟩,⟨Z2691,(R Z7491 u28 28),Z2691,Z2691⟩,Z3756⟩,⟨⟨(R u26 Z879 26),(R Z5190 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z2055,(R Z6062 u28 28),Z2055,Z2055⟩,⟨Z2869,(R Z7744 u28 28),Z2869,Z2869⟩,(R Z4023 u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4554 u107 107),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1210,(R Z5433 u32 32),Z1210,Z1210⟩,⟨Z2407,(R Z6961 u28 28),Z2407,Z2407⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u71 Z368 71),(R (R Z4765 u76 76) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u93 Z1582 93),(R Z5651 u32 32),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2608,Z7225,Z2608,Z2608⟩,Z3547⟩,⟨⟨(R u7 Z713 7),(R (R Z5067 u22 22) u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u4 Z1831 4),(R Z5790 u107 107),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7559 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3799⟩,⟨⟨Z958,(R (R (R Z5238 u22 22) u32 32) u107 107),Z958,Z958⟩,⟨(R (R Z2161 u46 46) u58 58),Z6206,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z2908,(R Z7766 u28 28),Z2908,Z2908⟩,(R (R Z4154 u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4614 u107 107),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u121 Z1276 121),(R Z5474 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2451,(R Z7072 u28 28),Z2451,Z2451⟩,Z3339⟩,⟨⟨Z436,(R Z4811 u76 76),Z436,Z436⟩,⟨Z1649,(R (R Z5678 u100 100) u107 107),Z1649,Z1649⟩,⟨Z2651,(R Z7283 u104 104),Z2651,Z2651⟩,Z3633⟩,⟨⟨(R u71 Z749 71),(R (R Z5124 u32 32) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1914,Z5820,Z1914,Z1914⟩,⟨(R u126 (R u102 Z2806 102) 126),Z7598,(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩,Z3839⟩,⟨⟨(R (R Z1044 u22 22) u29 29),(R (R Z5255 u22 22) u100 100),(R (R Z1044 u22 22) u29 29),(R (R Z1044 u22 22) u29 29)⟩,⟨Z2212,Z6394,Z2212,Z2212⟩,⟨(R u121 Z2951 121),Z7819,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4247 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4435 u32 32) u107 107),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1127 u94 94),(R Z5285 u22 22),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2261,(R Z6554 u28 28),Z2261,Z2261⟩,(R u57 Z3031 57)⟩,⟨⟨(R u71 Z318 71),Z4682,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1389,(R (R Z5596 u32 32) u100 100),Z1389,Z1389⟩,⟨(R u57 Z2512 57),Z7152,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3413⟩,⟨⟨Z547,(R Z4864 u76 76),Z547,Z547⟩,⟨Z1720,(R Z5703 u100 100),Z1720,Z1720⟩,⟨Z2676,(R Z7449 u28 28),Z2676,Z2676⟩,Z3712⟩,⟨⟨(R u1 Z827 1),(R Z5169 u84 84),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u7 Z1996 7),Z5857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2853,(R Z7707 u104 104),Z2853,Z2853⟩,Z3915⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4482 u100 100),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u71 Z1165 71),(R Z5302 u22 22),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2332,(R Z6682 u104 104),Z2332,Z2332⟩,Z3107⟩,⟨⟨(R u7 (R u4 Z335 4) 7),Z4722,(R u7 (R u4 Z335 4) 7),(R u7 (R u4 Z335 4) 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5631 u32 32),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2570,Z7202,Z2570,Z2570⟩,Z3498⟩,⟨⟨(R u93 Z641 93),(R Z4896 u76 76),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1790 u3 3),Z5770,(R Z1790 u3 3),(R Z1790 u3 3)⟩,⟨Z2703,(R Z7512 u28 28),Z2703,Z2703⟩,Z3762⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5210 u22 22) u100 100),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u57 Z2095 57),Z6110,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2875,(R Z7750 u28 28),Z2875,Z2875⟩,(R Z4038 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4583,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1223,(R Z5439 u32 32),Z1223,Z1223⟩,⟨Z2413,Z7009,Z2413,Z2413⟩,Z3257⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4771 u22 22) u32 32) u76 76),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1588,(R Z5666 u100 100),Z1588,Z1588⟩,⟨Z2623,(R (R Z7252 u28 28) u104 104),Z2623,Z2623⟩,Z3568⟩,⟨⟨(R u7 Z720 7),(R (R Z5071 u22 22) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u4 Z1837 4),(R Z5795 u107 107),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2748,Z7581,Z2748,Z2748⟩,Z3806⟩,⟨⟨(R Z968 u84 84),(R (R Z5242 u22 22) u32 32),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2177,Z6246,Z2177,Z2177⟩,⟨(R Z2926 u128 128),Z7778,(R Z2926 u128 128),(R Z2926 u128 128)⟩,(R Z4183 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4630,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u30 (R u26 Z1293 26) 30),Z5484,(R u30 (R u26 Z1293 26) 30),(R u30 (R u26 Z1293 26) 30)⟩,⟨Z2459,Z7088,Z2459,Z2459⟩,Z3353⟩,⟨⟨(R u26 Z456 26),(R (R Z4832 u32 32) u76 76),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5683 u100 100),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2659,Z7287,Z2659,Z2659⟩,Z3644⟩,⟨⟨(R Z780 u14 14),(R (R Z5130 u84 84) u100 100),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u102 Z1960 102),Z5832,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u126 Z2813 126),(R Z7613 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z3859⟩,⟨⟨Z1056,(R Z5269 u22 22),Z1056,Z1056⟩,⟨Z2245,(R Z6410 u28 28),Z2245,Z2245⟩,⟨(R u121 Z2956 121),Z7827,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R Z4322 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4342,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1072,(R Z5274 u22 22),Z1072,Z1072⟩,⟨Z2250,Z6446,Z2250,Z2250⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7847 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4643,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1358,Z5504,Z1358,Z1358⟩,⟨(R (R Z2477 u46 46) u64 64),Z7103,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3373⟩,⟨⟨Z497,(R (R (R Z4840 u76 76) u100 100) u107 107),Z497,Z497⟩,⟨(R u1 Z1672 1),(R Z5691 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2664,(R Z7378 u104 104),Z2664,Z2664⟩,Z3661⟩,⟨⟨(R u78 Z788 78),(R (R Z5136 u84 84) u100 100),(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R (R u102 Z1975 102) u110 110),Z5837,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨Z2826,(R Z7625 u104 104),Z2826,Z2826⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4451 u32 32),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z1137 7),(R Z5290 u22 22),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2292 u76 76) u100 100) u107 107),Z6598,(R (R (R Z2292 u76 76) u100 100) u107 107),(R (R (R Z2292 u76 76) u100 100) u107 107)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z324 71),Z4695,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1427,(R Z5613 u32 32),Z1427,Z1427⟩,⟨(R u121 Z2535 121),Z7157,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3428⟩,⟨⟨(R u4 Z561 4),(R (R Z4874 u76 76) u107 107),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u102 Z1744 102),(R Z5753 u107 107),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2681,Z7470,Z2681,Z2681⟩,Z3722⟩,⟨⟨(R u65 Z849 65),(R Z5178 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u71 Z2021 71),Z5866,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2860,Z7716,Z2860,Z2860⟩,(R (R Z3982 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4495 u100 100),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1174 71),(R Z5307 u22 22),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6894,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u7 (R u4 Z340 4) 7),(R (R (R Z4751 u22 22) u76 76) u84 84),(R u7 (R u4 Z340 4) 7),(R u7 (R u4 Z340 4) 7)⟩,⟨Z1571,(R Z5640 u32 32),Z1571,Z1571⟩,⟨(R (R Z2585 u54 54) u58 58),Z7213,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3510⟩,⟨⟨(R u78 Z689 78),(R (R Z5058 u22 22) u84 84),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R Z1817 u107 107),Z5780,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z7528 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,Z3780⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5216 u22 22),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u121 Z2119 121),Z6142,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2885,(R Z7758 u28 28),Z2885,Z2885⟩,(R Z4046 u76 76)⟩⟩,⟨⟨⟨(R u4 (R Z162 u3 3) 4),(R Z4599 u107 107),(R u4 (R Z162 u3 3) 4),(R u4 (R Z162 u3 3) 4)⟩,⟨(R Z1231 u84 84),(R Z5451 u100 100),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2435,Z7040,Z2435,Z2435⟩,Z3317⟩,⟨⟨(R u65 Z421 65),(R (R Z4780 u22 22) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u93 Z1595 93),(R Z5671 u100 100),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2640,Z7265,Z2640,Z2640⟩,Z3575⟩,⟨⟨(R u71 Z736 71),(R Z5099 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R Z1895 u38 38),(R Z5808 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2761,(R Z7590 u28 28),Z2761,Z2761⟩,Z3827⟩,⟨⟨(R u4 Z976 4),(R (R Z5248 u22 22) u100 100),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z2194,Z6322,Z2194,Z2194⟩,⟨(R u57 Z2940 57),Z7799,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4203 u22 22) u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4362,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1109,(R (R Z5278 u22 22) u107 107),Z1109,Z1109⟩,⟨Z2254,Z6506,Z2254,Z2254⟩,Z3018⟩,⟨⟨(R u102 Z289 102),Z4655,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1368,(R (R (R Z5589 u32 32) u100 100) u107 107),Z1368,Z1368⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R Z7132 u28 28) u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3380⟩,⟨⟨(R Z515 u3 3),(R (R Z4845 u76 76) u100 100),(R Z515 u3 3),(R Z515 u3 3)⟩,⟨(R u65 Z1695 65),(R Z5695 u100 100),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2668,Z7416,Z2668,Z2668⟩,Z3689⟩,⟨⟨(R u78 Z800 78),(R Z5154 u84 84),(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R u7 Z1984 7),Z5846,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2832,Z7660,Z2832,Z2832⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4463 u32 32),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1145 7),(R Z5294 u22 22),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2306,Z6622,Z2306,Z2306⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z328 71),Z4704,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R Z5617 u32 32) u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2544 121),(R Z7166 u104 104),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3447⟩,⟨⟨(R Z625 u29 29),(R Z4882 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1758,(R Z5758 u107 107),Z1758,Z1758⟩,⟨Z2685,(R Z7481 u104 104),Z2685,Z2685⟩,Z3737⟩,⟨⟨(R u65 Z856 65),(R Z5185 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z2052 u38 38),Z5871,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨Z2865,(R Z7737 u28 28),Z2865,Z2865⟩,(R (R Z4014 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4506 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1201,(R Z5311 u22 22),Z1201,Z1201⟩,⟨Z2402,Z6920,Z2402,Z2402⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u7 Z344 7),(R (R Z4761 u76 76) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1577 u29 29) u32 32),(R Z5647 u32 32),(R (R Z1577 u29 29) u32 32),(R (R Z1577 u29 29) u32 32)⟩,⟨Z2602,(R Z7222 u104 104),Z2602,Z2602⟩,Z3524⟩,⟨⟨(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R Z5064 u22 22) u84 84) u107 107),(R (R (R u78 Z704 78) u94 94) u110 110),(R (R (R u78 Z704 78) u94 94) u110 110)⟩,⟨(R u4 Z1825 4),Z5786,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2735,(R Z7547 u104 104),Z2735,Z2735⟩,Z3786⟩,⟨⟨(R Z940 u3 3),(R Z5221 u22 22),(R Z940 u3 3),(R Z940 u3 3)⟩,⟨Z2136,Z6182,Z2136,Z2136⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7763 u28 28),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4139 u32 32) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z4610 u107 107),Z194,Z194⟩,⟨Z1235,Z5470,Z1235,Z1235⟩,⟨(R Z2448 u107 107),Z7049,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3328⟩,⟨⟨(R u65 Z428 65),(R (R Z4800 u32 32) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1637,(R (R Z5675 u100 100) u107 107),Z1637,Z1637⟩,⟨Z2646,Z7274,Z2646,Z2646⟩,Z3611⟩,⟨⟨(R u71 Z745 71),(R (R Z5120 u32 32) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u102 Z1902 102),(R Z5816 u107 107),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R Z2770 u125 125),(R Z7594 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z3833⟩,⟨⟨(R u4 Z989 4),(R (R Z5252 u22 22) u100 100),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2207,(R Z6362 u28 28),Z2207,Z2207⟩,⟨(R u57 Z2947 57),(R Z7809 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4235 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4423 u32 32) u100 100),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R (R Z5282 u22 22) u107 107),Z1118,Z1118⟩,⟨Z2258,(R Z6538 u28 28),Z2258,Z2258⟩,(R u57 Z3022 57)⟩,⟨⟨(R u7 Z304 7),Z4671,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1379,(R (R Z5593 u32 32) u100 100),Z1379,Z1379⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z7141,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3386⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4859 u76 76) u107 107),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u65 Z1703 65),(R Z5699 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2673,Z7437,Z2673,Z2673⟩,Z3707⟩,⟨⟨(R u1 Z814 1),(R (R Z5162 u84 84) u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u7 Z1992 7),Z5851,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2850,(R Z7695 u28 28),Z2850,Z2850⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4478 u100 100) u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z1158 71),(R Z5299 u22 22),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6646,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z332 71),Z4715,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1485 93),(R Z5628 u32 32),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u121 Z2551 121),Z7195,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3472⟩,⟨⟨(R u93 (R u78 Z631 78) 93),(R Z4888 u76 76),(R u93 (R u78 Z631 78) 93),(R u93 (R u78 Z631 78) 93)⟩,⟨Z1773,Z5766,Z1773,Z1773⟩,⟨Z2693,Z7494,Z2693,Z2693⟩,Z3758⟩,⟨⟨(R Z887 u22 22),(R Z5191 u84 84),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2083,Z6074,Z2083,Z2083⟩,⟨Z2872,(R Z7746 u28 28),Z2872,Z2872⟩,(R Z4026 u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4567,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1212,(R (R Z5434 u32 32) u107 107),Z1212,Z1212⟩,⟨Z2408,Z6964,Z2408,Z2408⟩,Z3254⟩,⟨⟨Z387,(R (R Z4766 u76 76) u84 84),Z387,Z387⟩,⟨(R u93 Z1583 93),(R Z5652 u32 32),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2610,Z7241,Z2610,Z2610⟩,Z3550⟩,⟨⟨(R u7 Z714 7),(R (R Z5068 u22 22) u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u4 Z1833 4),(R Z5792 u107 107),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7561,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3801⟩,⟨⟨Z961,(R (R Z5239 u22 22) u32 32),Z961,Z961⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6214 u104 104),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z2911,(R Z7768 u28 28),Z2911,Z2911⟩,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4618 u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u121 Z1277 121),(R Z5475 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2452 u107 107),Z7075,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3341⟩,⟨⟨Z440,(R (R (R Z4826 u32 32) u76 76) u100 100),Z440,Z440⟩,⟨(R Z1653 u94 94),(R (R Z5679 u100 100) u107 107),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2655,(R Z7284 u104 104),Z2655,Z2655⟩,Z3635⟩,⟨⟨(R u71 Z751 71),(R (R Z5126 u32 32) u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1923,Z5821,Z1923,Z1923⟩,⟨(R u126 Z2807 126),Z7605,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z3840⟩,⟨⟨(R u93 Z1051 93),(R (R Z5256 u22 22) u100 100),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2242,Z6398,Z2242,Z2242⟩,⟨(R u121 Z2952 121),(R Z7823 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4251 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4439 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1128 u94 94),(R Z5286 u22 22),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2262,(R Z6558 u28 28),Z2262,Z2262⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z319 71),Z4683,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1390,(R (R Z5597 u32 32) u100 100),Z1390,Z1390⟩,⟨(R u57 Z2515 57),(R Z7153 u104 104),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3415⟩,⟨⟨(R u4 Z548 4),(R Z4865 u76 76),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1726,(R Z5704 u100 100),Z1726,Z1726⟩,⟨Z2677,(R Z7451 u28 28),Z2677,Z2677⟩,Z3713⟩,⟨⟨(R u65 Z840 65),(R Z5170 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u7 Z1997 7),Z5858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2854,Z7708,Z2854,Z2854⟩,(R Z3939 u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4486 u100 100),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u71 Z1167 71),(R Z5303 u22 22),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2334,(R Z6686 u104 104),Z2334,Z2334⟩,Z3117⟩,⟨⟨(R u7 Z336 7),Z4723,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5634 u32 32),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2576,Z7208,Z2576,Z2576⟩,Z3500⟩,⟨⟨(R u93 Z644 93),(R Z4899 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5771,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨(R Z2713 u100 100),Z7515,(R Z2713 u100 100),(R Z2713 u100 100)⟩,Z3763⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5212 u22 22),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u57 Z2097 57),Z6114,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2876,(R Z7751 u28 28),Z2876,Z2876⟩,(R Z4039 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4587,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1224,(R Z5440 u32 32),Z1224,Z1224⟩,⟨Z2415,(R Z7017 u104 104),Z2415,Z2415⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4772 u22 22) u76 76) u100 100),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u93 Z1590 93),(R Z5667 u100 100),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2625,(R Z7253 u28 28),Z2625,Z2625⟩,Z3569⟩,⟨⟨(R u7 Z722 7),(R (R Z5072 u22 22) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u4 Z1838 4),(R Z5796 u107 107),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2749,(R Z7583 u104 104),Z2749,Z2749⟩,Z3808⟩,⟨⟨Z969,(R (R Z5243 u22 22) u32 32),Z969,Z969⟩,⟨(R Z2183 u110 110),(R Z6254 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R (R Z2928 u104 104) u128 128),Z7780,(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4184 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4631,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u30 (R u26 Z1305 26) 30),Z5493,(R u30 (R u26 Z1305 26) 30),(R u30 (R u26 Z1305 26) 30)⟩,⟨Z2461,(R Z7090 u104 104),Z2461,Z2461⟩,Z3355⟩,⟨⟨(R Z462 u14 14),(R (R Z4834 u32 32) u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5685 u100 100),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2660,Z7290,Z2660,Z2660⟩,Z3645⟩,⟨⟨(R (R Z782 u14 14) u32 32),(R (R Z5132 u84 84) u100 100),(R (R Z782 u14 14) u32 32),(R (R Z782 u14 14) u32 32)⟩,⟨(R u102 Z1969 102),Z5833,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7614,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩,Z3860⟩,⟨⟨(R u93 Z1058 93),(R Z5270 u22 22),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2246,Z6418,Z2246,Z2246⟩,⟨(R u121 Z2957 121),Z7828,(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4343,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1105,(R Z5275 u22 22),Z1105,Z1105⟩,⟨Z2251,Z6450,Z2251,Z2251⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u102 Z286 102),Z4646,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R Z1363 u28 28),Z5505,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2479 u64 64),Z7121,(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3375⟩,⟨⟨Z500,(R (R Z4841 u76 76) u100 100),Z500,Z500⟩,⟨(R u65 Z1689 65),(R Z5692 u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2665,Z7404,Z2665,Z2665⟩,Z3663⟩,⟨⟨Z794,(R (R Z5137 u84 84) u100 100),Z794,Z794⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z5841,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨Z2827,(R Z7626 u104 104),Z2827,Z2827⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4455 u32 32),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z1139 7),(R Z5291 u22 22),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u107 107),Z6602,(R (R (R Z2293 u76 76) u100 100) u107 107),(R (R (R Z2293 u76 76) u100 100) u107 107)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u71 Z325 71),Z4698,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5614 u32 32),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2538 121),(R Z7163 u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3441⟩,⟨⟨(R u4 Z564 4),(R (R Z4875 u76 76) u107 107),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1746,(R Z5754 u107 107),Z1746,Z1746⟩,⟨Z2682,Z7471,Z2682,Z2682⟩,Z3724⟩,⟨⟨(R u65 Z851 65),(R Z5180 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u71 Z2022 71),Z5868,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2862,(R Z7723 u104 104),Z2862,Z2862⟩,(R Z3990 u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4498 u100 100),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1175 71),(R Z5308 u22 22),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z6896 u104 104),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u7 (R u4 Z341 4) 7),(R (R (R Z4755 u32 32) u76 76) u84 84),(R u7 (R u4 Z341 4) 7),(R u7 (R u4 Z341 4) 7)⟩,⟨Z1572,(R Z5641 u32 32),Z1572,Z1572⟩,⟨(R (R Z2586 u54 54) u58 58),Z7216,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,Z3512⟩,⟨⟨(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R Z5060 u22 22) u32 32) u84 84),(R (R (R u78 Z701 78) u94 94) u110 110),(R (R (R u78 Z701 78) u94 94) u110 110)⟩,⟨Z1819,Z5783,Z1819,Z1819⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z7529 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,Z3782⟩,⟨⟨Z917,(R Z5218 u22 22),Z917,Z917⟩,⟨(R u121 Z2126 121),(R Z6150 u104 104),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2888,(R (R Z7759 u28 28) u104 104),Z2888,Z2888⟩,(R (R Z4123 u22 22) u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z163 u3 3) 4),(R Z4602 u107 107),(R u4 (R Z163 u3 3) 4),(R u4 (R Z163 u3 3) 4)⟩,⟨Z1232,(R Z5452 u100 100),Z1232,Z1232⟩,⟨Z2437,(R Z7043 u28 28),Z2437,Z2437⟩,Z3318⟩,⟨⟨(R u65 Z422 65),(R (R Z4781 u22 22) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1597,(R (R Z5672 u100 100) u107 107),Z1597,Z1597⟩,⟨Z2642,(R Z7267 u104 104),Z2642,Z2642⟩,Z3579⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5115 u32 32) u84 84) u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u102 Z1898 102),(R Z5809 u107 107),(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R Z2766 u125 125),(R Z7591 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3828⟩,⟨⟨(R u4 Z980 4),(R (R (R Z5249 u22 22) u100 100) u107 107),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z2196,Z6342,Z2196,Z2196⟩,⟨(R u57 Z2941 57),Z7800,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4206 u22 22) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4363,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1112,(R (R Z5279 u22 22) u107 107),Z1112,Z1112⟩,⟨Z2255,(R Z6514 u104 104),Z2255,Z2255⟩,(R u57 Z3019 57)⟩,⟨⟨(R u78 Z290 78),Z4666,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1369,(R (R Z5590 u32 32) u100 100),Z1369,Z1369⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7133 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3382⟩,⟨⟨(R Z518 u3 3),(R (R Z4846 u76 76) u100 100),(R Z518 u3 3),(R Z518 u3 3)⟩,⟨(R u65 Z1698 65),(R Z5696 u100 100),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2669,(R Z7418 u104 104),Z2669,Z2669⟩,Z3690⟩,⟨⟨Z804,(R Z5155 u84 84),Z804,Z804⟩,⟨(R u7 Z1986 7),Z5848,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2836,(R Z7690 u28 28),Z2836,Z2836⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4464 u32 32),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u7 Z1146 7),(R Z5295 u22 22),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2310,Z6626,Z2310,Z2310⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z329 71),Z4707,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5621 u32 32) u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u121 Z2547 121),Z7167,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3449⟩,⟨⟨(R u78 Z626 78),(R Z4883 u76 76),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R Z1762 u100 100),(R Z5759 u107 107),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2686,Z7483,Z2686,Z2686⟩,Z3738⟩,⟨⟨Z859,(R Z5187 u84 84),Z859,Z859⟩,⟨(R Z2053 u38 38),Z5872,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨Z2866,(R Z7741 u28 28),Z2866,Z2866⟩,(R Z4018 u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4508 u100 100),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1203 u22 22) u32 32),(R Z5312 u22 22),(R (R Z1203 u22 22) u32 32),(R (R Z1203 u22 22) u32 32)⟩,⟨Z2404,Z6931,Z2404,Z2404⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u71 Z362 71),(R (R Z4762 u76 76) u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1580 93),(R Z5648 u32 32),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2605,Z7223,Z2605,Z2605⟩,Z3545⟩,⟨⟨(R u7 Z707 7),(R (R Z5065 u22 22) u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u4 Z1827 4),Z5787,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2738,Z7548,Z2738,Z2738⟩,Z3787⟩,⟨⟨(R Z943 u3 3),(R (R (R Z5235 u22 22) u32 32) u100 100),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6194 u28 28),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z2901 u54 54),(R Z7764 u28 28),(R Z2901 u54 54),(R Z2901 u54 54)⟩,(R (R Z4142 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4611 u107 107),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z5471,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2449 u107 107),Z7050,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3335⟩,⟨⟨(R u65 Z430 65),(R (R Z4801 u76 76) u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1638,(R (R Z5676 u100 100) u107 107),Z1638,Z1638⟩,⟨Z2647,Z7275,Z2647,Z2647⟩,Z3613⟩,⟨⟨(R u71 Z746 71),(R (R Z5121 u32 32) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u102 Z1903 102),Z5817,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R u126 Z2800 126),(R Z7595 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩,Z3835⟩,⟨⟨(R Z992 u28 28),(R (R Z5253 u22 22) u100 100),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2209,Z6374,Z2209,Z2209⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7810 u104 104),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4239 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u3 3),(R (R Z4424 u32 32) u100 100),(R (R u1 Z18 1) u3 3),(R (R u1 Z18 1) u3 3)⟩,⟨(R Z1124 u94 94),(R (R Z5283 u22 22) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2259,(R Z6542 u28 28),Z2259,Z2259⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z314 7),Z4675,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1386,(R (R Z5594 u32 32) u100 100),Z1386,Z1386⟩,⟨Z2507,Z7145,Z2507,Z2507⟩,Z3388⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R Z4861 u76 76),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u65 Z1704 65),(R Z5700 u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,(R Z7446 u28 28),Z2674,Z2674⟩,Z3708⟩,⟨⟨(R u1 Z823 1),(R Z5165 u84 84),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u7 Z1993 7),Z5854,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2851,Z7698,Z2851,Z2851⟩,(R Z3895 u76 76)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4479 u100 100) u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z1161 71),(R Z5300 u22 22),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6650,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z333 71),Z4718,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1487 93),(R Z5629 u32 32),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2556,(R Z7197 u104 104),Z2556,Z2556⟩,Z3475⟩,⟨⟨(R u78 Z632 78),(R Z4891 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1787 u3 3),Z5767,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨Z2694,(R Z7496 u104 104),Z2694,Z2694⟩,Z3759⟩,⟨⟨Z897,(R Z5192 u84 84),Z897,Z897⟩,⟨(R u57 Z2086 57),(R Z6082 u104 104),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2873,(R Z7748 u28 28),Z2873,Z2873⟩,(R Z4030 u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4571,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1217,(R Z5437 u32 32),Z1217,Z1217⟩,⟨Z2411,(R (R Z6996 u28 28) u104 104),Z2411,Z2411⟩,Z3255⟩,⟨⟨(R u1 Z389 1),(R (R Z4767 u76 76) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1584,(R (R Z5663 u100 100) u107 107),Z1584,Z1584⟩,⟨Z2611,(R Z7243 u104 104),Z2611,Z2611⟩,Z3563⟩,⟨⟨(R u7 Z716 7),(R (R Z5069 u22 22) u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u4 Z1834 4),(R Z5793 u107 107),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7568 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3803⟩,⟨⟨(R Z964 u84 84),(R (R Z5240 u22 22) u32 32),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2164,Z6226,Z2164,Z2164⟩,⟨Z2917,Z7769,Z2917,Z2917⟩,(R Z4180 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4623,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5478 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2453 u107 107),(R Z7077 u104 104),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3351⟩,⟨⟨(R u26 Z443 26),(R (R Z4828 u32 32) u76 76),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨(R (R Z1654 u94 94) u128 128),(R Z5680 u100 100),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2656,(R Z7285 u104 104),Z2656,Z2656⟩,Z3641⟩,⟨⟨Z758,(R (R Z5128 u84 84) u100 100),Z758,Z758⟩,⟨(R u102 Z1956 102),Z5822,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u126 Z2809 126),(R Z7607 u104 104),(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z3854⟩,⟨⟨Z1053,(R (R Z5257 u22 22) u100 100),Z1053,Z1053⟩,⟨Z2243,Z6402,Z2243,Z2243⟩,⟨(R u121 Z2953 121),(R Z7824 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4318 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4442 u32 32),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,(R Z5287 u22 22),Z1129,Z1129⟩,⟨Z2280,(R Z6562 u28 28),Z2280,Z2280⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z320 71),Z4687,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1391,(R Z5609 u32 32),Z1391,Z1391⟩,⟨(R u57 Z2516 57),Z7154,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3422⟩,⟨⟨(R u4 Z551 4),(R Z4866 u76 76),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R Z1734 u38 38),(R Z5705 u100 100),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2678,Z7461,Z2678,Z2678⟩,Z3716⟩,⟨⟨(R u65 Z843 65),(R Z5171 u84 84),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u71 Z2016 71),Z5859,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2855,(R Z7713 u104 104),Z2855,Z2855⟩,Z3947⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4490 u100 100),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u71 Z1169 71),(R Z5304 u22 22),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2336,Z6694,Z2336,Z2336⟩,(R Z3118 u128 128)⟩,⟨⟨(R u7 Z337 7),Z4724,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5636 u32 32),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2581 u54 54) u58 58),(R Z7210 u104 104),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,Z3501⟩,⟨⟨(R u78 Z679 78),(R Z4901 u76 76),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R Z1814 u100 100),Z5772,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2714 u84 84),Z7518,(R Z2714 u84 84),(R Z2714 u84 84)⟩,Z3775⟩,⟨⟨(R Z913 u84 84),(R (R Z5213 u22 22) u107 107),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u57 Z2099 57),Z6118,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z2877,(R Z7752 u28 28),Z2877,Z2877⟩,(R Z4042 u76 76)⟩⟩,⟨⟨⟨(R u4 Z159 4),(R Z4590 u107 107),(R u4 Z159 4),(R u4 Z159 4)⟩,⟨Z1228,(R (R Z5445 u100 100) u107 107),Z1228,Z1228⟩,⟨Z2429,Z7018,Z2429,Z2429⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R (R Z4775 u22 22) u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u93 Z1591 93),(R Z5668 u100 100),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2632,(R Z7254 u28 28),Z2632,Z2632⟩,Z3570⟩,⟨⟨(R u7 Z723 7),(R (R Z5089 u32 32) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R Z5799 u107 107),Z1871,Z1871⟩,⟨Z2755,Z7584,Z2755,Z2755⟩,Z3818⟩,⟨⟨Z971,(R (R Z5244 u22 22) u32 32),Z971,Z971⟩,⟨(R Z2185 u110 110),Z6258,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R (R Z2929 u104 104) u128 128),(R Z7787 u104 104),(R (R Z2929 u104 104) u128 128),(R (R Z2929 u104 104) u128 128)⟩,(R Z4187 u84 84)⟩⟩,⟨⟨⟨Z247,Z4634,Z247,Z247⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z5498,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2463,(R Z7097 u28 28),Z2463,Z2463⟩,Z3357⟩,⟨⟨(R u78 Z473 78),(R (R Z4835 u32 32) u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1659,(R Z5686 u100 100),Z1659,Z1659⟩,⟨Z2661,(R Z7322 u28 28),Z2661,Z2661⟩,Z3647⟩,⟨⟨(R Z783 u32 32),(R (R Z5133 u84 84) u100 100),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z5834,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R u126 Z2816 126),Z7615,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z3861⟩,⟨⟨(R u93 Z1060 93),(R Z5271 u22 22),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2247,Z6422,Z2247,Z2247⟩,⟨(R u121 Z2961 121),Z7830,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4334 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4347,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1106,(R Z5276 u22 22),Z1106,Z1106⟩,⟨Z2252,(R Z6454 u28 28),Z2252,Z2252⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u78 Z287 78),Z4647,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R Z1364 u28 28),Z5506,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7123 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3376⟩,⟨⟨Z503,(R (R Z4842 u76 76) u100 100),Z503,Z503⟩,⟨(R u65 Z1692 65),(R Z5693 u100 100),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2666,Z7407,Z2666,Z2666⟩,Z3668⟩,⟨⟨(R u78 Z798 78),(R Z5149 u84 84),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨Z1977,Z5844,Z1977,Z1977⟩,⟨Z2830,Z7627,Z2830,Z2830⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4459 u32 32),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z1141 7),(R Z5292 u22 22),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6610 u104 104),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u71 Z326 71),Z4699,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R Z5615 u32 32),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R u121 Z2541 121),(R Z7164 u104 104),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3443⟩,⟨⟨Z599,(R Z4876 u76 76),Z599,Z599⟩,⟨(R u102 Z1755 102),(R Z5755 u107 107),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2683,Z7472,Z2683,Z2683⟩,Z3733⟩,⟨⟨(R u65 Z853 65),(R Z5181 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u71 Z2023 71),Z5869,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2863,Z7727,Z2863,Z2863⟩,(R (R Z3998 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4502 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1182,(R Z5309 u22 22),Z1182,Z1182⟩,⟨(R Z2347 u125 125),Z6910,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3211⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4756 u76 76) u84 84) u100 100),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1574 u29 29) u32 32),(R Z5642 u32 32),(R (R Z1574 u29 29) u32 32),(R (R Z1574 u29 29) u32 32)⟩,⟨Z2598,(R Z7217 u28 28),Z2598,Z2598⟩,Z3515⟩,⟨⟨(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R Z5061 u22 22) u84 84) u100 100),(R (R (R u78 Z702 78) u94 94) u110 110),(R (R (R u78 Z702 78) u94 94) u110 110)⟩,⟨(R u4 Z1822 4),Z5784,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2719,Z7532,Z2719,Z2719⟩,Z3783⟩,⟨⟨Z926,(R Z5219 u22 22),Z926,Z926⟩,⟨(R u121 Z2128 121),Z6162,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2897,(R (R Z7760 u28 28) u104 104),Z2897,Z2897⟩,(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u4 (R Z164 u3 3) 4),(R Z4603 u107 107),(R u4 (R Z164 u3 3) 4),(R u4 (R Z164 u3 3) 4)⟩,⟨(R Z1233 u84 84),(R Z5453 u100 100),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2441,Z7046,Z2441,Z2441⟩,Z3319⟩,⟨⟨(R u65 Z424 65),(R (R Z4782 u22 22) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1598,(R (R Z5673 u100 100) u107 107),Z1598,Z1598⟩,⟨Z2644,Z7272,Z2644,Z2644⟩,Z3608⟩,⟨⟨(R u71 Z740 71),(R (R Z5117 u32 32) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u102 Z1899 102),(R Z5812 u107 107),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2767 u125 125),(R (R Z7592 u28 28) u104 104),(R Z2767 u125 125),(R Z2767 u125 125)⟩,Z3829⟩,⟨⟨(R u4 Z982 4),(R (R Z5250 u22 22) u100 100),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2198,Z6350,Z2198,Z2198⟩,⟨(R u57 Z2945 57),Z7801,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4218 u22 22) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4366,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1114,(R (R Z5280 u22 22) u107 107),Z1114,Z1114⟩,⟨Z2256,Z6526,Z2256,Z2256⟩,(R u57 Z3020 57)⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z4667,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1372,(R (R Z5591 u32 32) u100 100),Z1372,Z1372⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z7138,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3384⟩,⟨⟨(R Z540 u76 76),(R (R Z4847 u76 76) u100 100),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u65 Z1700 65),(R Z5697 u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2670,Z7419,Z2670,Z2670⟩,Z3691⟩,⟨⟨(R Z809 u76 76),(R Z5156 u84 84),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u7 Z1987 7),Z5849,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2839,(R (R Z7692 u28 28) u104 104),Z2839,Z2839⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4467 u32 32),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1148 7),(R Z5296 u22 22),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6634 u104 104),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3071⟩,⟨⟨(R u71 Z330 71),Z4710,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5625 u32 32),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u121 Z2548 121),Z7181,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3469⟩,⟨⟨(R u93 (R u78 Z628 78) 93),(R Z4885 u76 76),(R u93 (R u78 Z628 78) 93),(R u93 (R u78 Z628 78) 93)⟩,⟨Z1770,Z5764,Z1770,Z1770⟩,⟨Z2689,Z7486,Z2689,Z2689⟩,Z3739⟩,⟨⟨Z864,(R Z5189 u84 84),Z864,Z864⟩,⟨(R Z2054 u38 38),Z6038,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z2868,(R (R Z7743 u28 28) u104 104),Z2868,Z2868⟩,(R Z4022 u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4510 u100 100),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1205 u22 22),(R (R Z5431 u32 32) u100 100),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2406,Z6939,Z2406,Z2406⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u71 Z363 71),(R (R Z4764 u76 76) u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1581 93),(R Z5649 u32 32),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2607,Z7224,Z2607,Z2607⟩,Z3546⟩,⟨⟨(R u7 Z710 7),(R (R Z5066 u22 22) u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u4 Z1828 4),Z5788,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7557 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3789⟩,⟨⟨Z954,(R (R Z5237 u22 22) u32 32),Z954,Z954⟩,⟨(R (R Z2159 u46 46) u58 58),Z6202,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z2905,(R Z7765 u28 28),Z2905,Z2905⟩,(R (R Z4144 u84 84) u100 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4612 u107 107),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5473 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R Z2450 u107 107),Z7051,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3337⟩,⟨⟨(R u65 Z431 65),(R Z4809 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1640,(R (R Z5677 u100 100) u107 107),Z1640,Z1640⟩,⟨Z2649,Z7276,Z2649,Z2649⟩,Z3620⟩,⟨⟨(R u71 Z748 71),(R (R Z5123 u32 32) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u102 Z1905 102),Z5819,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u126 Z2803 126),(R Z7596 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,Z3837⟩,⟨⟨Z1023,(R (R Z5254 u22 22) u100 100),Z1023,Z1023⟩,⟨Z2210,(R Z6382 u104 104),Z2210,Z2210⟩,⟨(R u121 Z2949 121),(R Z7811 u104 104),(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4243 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4431 u32 32),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1126 u94 94),(R (R Z5284 u22 22) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2260,(R (R Z6550 u28 28) u104 104),Z2260,Z2260⟩,(R u57 Z3030 57)⟩,⟨⟨(R u7 (R Z317 u3 3) 7),Z4679,(R u7 (R Z317 u3 3) 7),(R u7 (R Z317 u3 3) 7)⟩,⟨Z1388,(R (R Z5595 u32 32) u100 100),Z1388,Z1388⟩,⟨(R u57 Z2509 57),(R Z7147 u104 104),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3390⟩,⟨⟨(R Z545 u107 107),(R Z4862 u76 76),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1712,(R Z5702 u100 100),Z1712,Z1712⟩,⟨Z2675,(R (R Z7448 u28 28) u104 104),Z2675,Z2675⟩,Z3710⟩,⟨⟨(R u1 Z825 1),(R Z5168 u84 84),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u7 Z1995 7),Z5855,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2852,Z7705,Z2852,Z2852⟩,(R Z3903 u84 84)⟩⟩,⟨⟨⟨Z35,(R (R Z4480 u100 100) u107 107),Z35,Z35⟩,⟨(R u71 Z1163 71),(R Z5301 u22 22),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2321 u61 61),(R Z6674 u104 104),(R Z2321 u61 61),(R Z2321 u61 61)⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨Z334,Z4719,Z334,Z334⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5630 u32 32),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2560,Z7198,Z2560,Z2560⟩,Z3489⟩,⟨⟨(R u93 (R u78 Z635 78) 93),(R Z4892 u76 76),(R u93 (R u78 Z635 78) 93),(R u93 (R u78 Z635 78) 93)⟩,⟨(R Z1788 u3 3),Z5768,(R Z1788 u3 3),(R Z1788 u3 3)⟩,⟨Z2697,Z7497,Z2697,Z2697⟩,Z3760⟩,⟨⟨Z909,(R (R Z5209 u22 22) u32 32),Z909,Z909⟩,⟨(R u57 Z2089 57),Z6094,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2874,(R (R Z7749 u28 28) u104 104),Z2874,Z2874⟩,(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4575,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1222,(R Z5438 u32 32),Z1222,Z1222⟩,⟨Z2412,(R Z6997 u28 28),Z2412,Z2412⟩,Z3256⟩,⟨⟨(R u1 Z392 1),(R (R Z4769 u22 22) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1586,(R Z5665 u100 100),Z1586,Z1586⟩,⟨Z2613,(R Z7250 u28 28),Z2613,Z2613⟩,Z3564⟩,⟨⟨(R u7 Z719 7),(R (R Z5070 u22 22) u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u4 Z1836 4),(R Z5794 u107 107),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2746,(R Z7578 u28 28),Z2746,Z2746⟩,Z3805⟩,⟨⟨(R Z966 u84 84),(R (R Z5241 u22 22) u32 32),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2166,Z6230,Z2166,Z2166⟩,⟨(R (R Z2925 u104 104) u128 128),(R Z7777 u104 104),(R (R Z2925 u104 104) u128 128),(R (R Z2925 u104 104) u128 128)⟩,(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4627,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5479 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2454,Z7078,Z2454,Z2454⟩,Z3352⟩,⟨⟨(R u26 Z454 26),(R (R (R Z4829 u32 32) u76 76) u107 107),(R u26 Z454 26),(R u26 Z454 26)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5681 u100 100),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2658,(R Z7286 u104 104),Z2658,Z2658⟩,Z3642⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z5129 u84 84) u100 100) u107 107),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u102 Z1957 102),Z5830,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7612,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩,Z3858⟩,⟨⟨(R u93 Z1054 93),(R (R Z5268 u22 22) u107 107),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2244,Z6406,Z2244,Z2244⟩,⟨(R u121 Z2955 121),(R Z7825 u104 104),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4319 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4443 u32 32),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R Z5288 u22 22),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R Z2289 u100 100) u107 107),(R Z6566 u28 28),(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z321 71),Z4688,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1392,(R Z5610 u32 32),Z1392,Z1392⟩,⟨(R u57 Z2518 57),Z7155,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3425⟩,⟨⟨(R u4 Z555 4),(R (R Z4868 u76 76) u107 107),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R Z1735 u38 38),(R Z5706 u100 100),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2679,(R Z7463 u104 104),Z2679,Z2679⟩,Z3718⟩,⟨⟨(R u65 Z845 65),(R Z5175 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u71 Z2018 71),Z5860,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2856,Z7714,Z2856,Z2856⟩,Z3955⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4492 u100 100),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u71 Z1171 71),(R Z5305 u22 22),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6702,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,(R Z3119 u128 128)⟩,⟨⟨(R u7 Z338 7),Z4730,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5637 u32 32),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2582 u54 54) u58 58),Z7211,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,Z3503⟩,⟨⟨(R u78 Z680 78),(R Z4902 u76 76),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R (R Z1815 u100 100) u107 107),Z5773,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z7524 u28 28),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,Z3776⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5214 u22 22),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u121 Z2115 121),Z6126,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,(R (R Z7754 u28 28) u104 104),Z2878,Z2878⟩,(R Z4043 u76 76)⟩⟩,⟨⟨⟨(R u4 Z160 4),(R Z4594 u107 107),(R u4 Z160 4),(R u4 Z160 4)⟩,⟨(R Z1229 u84 84),(R Z5448 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2430,(R Z7027 u104 104),Z2430,Z2430⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z4777 u22 22) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u93 Z1592 93),(R Z5669 u100 100),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2635,(R Z7255 u28 28),Z2635,Z2635⟩,Z3572⟩,⟨⟨(R u7 Z725 7),(R (R Z5090 u84 84) u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1893 u38 38),(R Z5800 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2757,(R Z7588 u28 28),Z2757,Z2757⟩,Z3823⟩,⟨⟨(R u4 Z973 4),(R (R Z5245 u22 22) u32 32),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z2187 u110 110),Z6270,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R (R Z2930 u104 104) u128 128),(R Z7790 u104 104),(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩,(R Z4194 u22 22)⟩⟩,⟨⟨⟨(R (R Z268 u14 14) u22 22),Z4635,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1341,Z5500,Z1341,Z1341⟩,⟨Z2472,Z7100,Z2472,Z2472⟩,Z3359⟩,⟨⟨(R u78 Z484 78),(R (R Z4836 u32 32) u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R u1 Z1663 1),(R Z5687 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2662,(R Z7358 u28 28),Z2662,Z2662⟩,Z3649⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5134 u84 84) u100 100),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5835,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7616,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩,Z3862⟩,⟨⟨(R u93 Z1064 93),(R Z5272 u22 22),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2248,(R Z6430 u104 104),Z2248,Z2248⟩,⟨(R u121 Z2962 121),(R Z7843 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4335 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24723 ok24723)
