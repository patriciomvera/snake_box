import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def s27692 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1035947767908483083) (lf 90117) (lf 90117)) (node (lf 125355399856260) (lf 1144008871808516140) (lf 125355399856260) (lf 125355399856260)) (node (lf 12396644407632502292496) (lf 1103503963624030216) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 3260681)) (node (node (lf 81000833945388945089052676) (lf 1035913683047710748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449485359) (lf 6443155508) (lf 7449485359) (lf 7449485359)) (node (lf 17047478430) (lf 1103512761596231716) (lf 17047478430) (lf 17047478430)) (lf 3195211)) (node (node (lf 1220629) (lf 1080958476085461032) (lf 1220629) (lf 1220629)) (node (lf 12013887643) (lf 1035933474257272896) (lf 12013887643) (lf 12013887643)) (node (lf 1621357445350457384) (lf 8191020978444014092300) (lf 1621357445350457384) (lf 1621357445350457384)) (lf 3449251)) (node (node (lf 121506840682637) (lf 1144039658134208552) (lf 121506840682637) (lf 121506840682637)) (node (lf 126457193447558) (lf 8053850198) (lf 126457193447558) (lf 126457193447558)) (lf 132507057660081) (lf 112159246352436))) (node (node (node (lf 1335431) (lf 1080989262411497483) (lf 1335431) (lf 1335431)) (node (lf 1035927981531652230) (lf 9371972904725949218860) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 46734814781461) (lf 1103512759985618956) (lf 46734814781461) (lf 46734814781461)) (lf 3277077)) (node (node (lf 385041) (lf 8633941003393546321948) (lf 385041) (lf 385041)) (node (lf 62126769446959) (lf 131948912312372) (lf 62126769446959) (lf 62126769446959)) (node (lf 15369789635) (lf 1103489672657010736) (lf 15369789635) (lf 15369789635)) (lf 3424597)) (node (node (lf 819742003734659206) (lf 918834384642424872) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499311) (lf 105561170116672) (lf 1499311) (lf 1499311)) (node (lf 1071986469458690218) (lf 828747003898052630) (lf 1071986469458690218) (lf 1071986469458690218)) (lf 85765396856843)) (node (node (lf 1319071) (lf 1026915279751774252) (lf 1319071) (lf 1319071)) (node (lf 99740291233317385788735498) (lf 9371972930014716657754) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 2023635) (lf 8053489675))) (node (node (node (lf 4630814725) (lf 819740897712603164) (lf 4630814725) (lf 4630814725)) (node (lf 11745468587) (lf 100063611633716) (lf 11745468587) (lf 11745468587)) (node (lf 122610379350219) (lf 1103478675795738646) (lf 122610379350219) (lf 122610379350219)) (lf 3309861)) (node (node (lf 5435957261) (lf 85769960734748) (lf 5435957261) (lf 5435957261)) (node (lf 8855301943827497320592) (lf 139646433427508) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1099008066820014244) (lf 1103503967784779846) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3408225)) (node (node (lf 1269787) (lf 1144019866924613672) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 8855464088253328293964) (lf 5033746499) (lf 5033746499)) (node (lf 69826572574827) (lf 6494001601647080685604) (lf 69826572574827) (lf 69826572574827)) (lf 9060122664)) (node (node (lf 12953329823) (lf 8043645201829859950636) (lf 12953329823) (lf 12953329823)) (node (lf 1495239061920104460) (lf 131949449314400) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 7986798647) (lf 1026926274868150283))) (node (node (node (lf 1368199) (lf 774704903586414620) (lf 1368199) (lf 1368199)) (node (lf 3288702989) (lf 1026932871938015284) (lf 3288702989) (lf 3288702989)) (node (lf 121510666272924) (lf 1103475377931894816) (lf 121510666272924) (lf 121510666272924)) (lf 3326257)) (node (node (lf 14027202705) (lf 8855491083462813499420) (lf 14027202705) (lf 14027202705)) (node (lf 11437512780695877238806) (lf 1035927977907241014) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1108016365720846534) (lf 8191102041038283653128) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3539307)) (node (node (lf 1286173) (lf 131948912230440) (lf 1286173) (lf 1286173)) (node (lf 55531042021381) (lf 131948912312404) (lf 55531042021381) (lf 55531042021381)) (node (lf 140203773485287) (lf 909828291207708714) (lf 140203773485287) (lf 140203773485287)) (lf 918828891043889196)) (node (node (lf 15235080355) (lf 9371864818334892130348) (lf 15235080355) (lf 15235080355)) (node (lf 8707800064226900869260) (lf 9372026982006338224234) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 17114783983) (lf 126450682986507)))) (node (node (node (node (lf 155659) (lf 1144034160575987723) (lf 155659) (lf 155659)) (node (lf 30239724216359) (lf 8634058105779951190060) (lf 30239724216359) (lf 30239724216359)) (node (lf 14027432081) (lf 1103466580496564236) (lf 14027432081) (lf 14027432081)) (lf 3195149)) (node (node (lf 112709673787525) (lf 1144000075715215388) (lf 112709673787525) (lf 112709673787525)) (node (lf 11879702699) (lf 131948912230452) (lf 11879702699) (lf 11879702699)) (node (lf 193520556818464) (lf 1103490771497566246) (lf 193520556818464) (lf 193520556818464)) (lf 3391821)) (node (node (lf 10182836931262867980292) (lf 105557411659816) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 532509) (lf 1144019866924777536) (lf 532509) (lf 532509)) (node (lf 61030076801099) (lf 6272586616372495335436) (lf 61030076801099) (lf 61030076801099)) (lf 3416479)) (node (node (lf 990879889489084556) (lf 1080992560946429992) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1712327) (lf 1144039658134208598) (lf 1712327) (lf 1712327)) (lf 132507124760752) (lf 9060401204))) (node (node (node (lf 1597603) (lf 1080990361923141643) (lf 1597603) (lf 1597603)) (node (lf 2751782949) (lf 9371999926323713490988) (lf 2751782949) (lf 2751782949)) (node (lf 186922681532436) (lf 1103473178103300116) (lf 186922681532436) (lf 186922681532436)) (lf 3277079)) (node (node (lf 81605370723245044590002182) (lf 8633995046589074866204) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 91882494582086001678942224) (lf 1053967664244621364) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 15772442819) (lf 1103503966308384816) (lf 15772442819) (lf 15772442819)) (lf 3408215)) (node (node (lf 12416376969) (lf 1035927976698888232) (lf 12416376969) (lf 12416376969)) (node (lf 2089119) (lf 1026926276210622528) (lf 2089119) (lf 2089119)) (node (lf 16175177963) (lf 8191246163922941165590) (lf 16175177963) (lf 16175177963)) (lf 85770967351324)) (node (node (lf 14966579355) (lf 94566053478444) (lf 14966579355) (lf 14966579355)) (node (lf 129207314768067) (lf 8855491117547673960538) (lf 129207314768067) (lf 129207314768067)) (lf 1728691) (lf 100064618528822))) (node (node (node (lf 11074117765) (lf 981870486713860124) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 105558888153140) (lf 15772000427) (lf 15772000427)) (node (lf 122610245066955) (lf 1103469879971020826) (lf 122610245066955) (lf 122610245066955)) (lf 3260711)) (node (node (lf 3288604689) (lf 1026906483659112476) (lf 3288604689) (lf 3288604689)) (node (lf 3691421747) (lf 981884780365398070) (lf 3691421747) (lf 3691421747)) (node (lf 7449927719) (lf 1103512764146368586) (lf 7449927719) (lf 7449927719)) (lf 3514795)) (node (node (lf 10404368998033136959498) (lf 1080976068271767592) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 14161584323) (lf 1080976068808933452) (lf 14161584323) (lf 14161584323)) (node (lf 69826438324327) (lf 936849888569327652) (lf 69826438324327) (lf 69826438324327)) (lf 9060384808)) (node (node (lf 864779649745649808) (lf 8633941012189639344172) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 130306155323595) (lf 9371981942711529554020) (lf 130306155323595) (lf 130306155323595)) (lf 16577781943) (lf 1080969472745799744))) (node (node (node (lf 1188959098322862084) (lf 8633850931400998748188) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 97318390292621) (lf 112158239719476) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332690034719) (lf 1103490771094913056) (lf 53332690034719) (lf 53332690034719)) (lf 3408183)) (node (node (lf 1812111379) (lf 9372026939125384740892) (lf 1812111379) (lf 1812111379)) (node (lf 16577405111) (lf 1080963974181027894) (lf 16577405111) (lf 16577405111)) (node (lf 1108016365720617126) (lf 5534689831825006821388) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3309935)) (node (node (lf 15944730714125) (lf 1035947767908483112) (lf 15944730714125) (lf 15944730714125)) (node (lf 15369609413) (lf 1080990361923141716) (lf 15369609413) (lf 15369609413)) (node (lf 1144046262788374702) (lf 999910180299456586) (lf 1144046262788374702) (lf 1144046262788374702)) (lf 981879282806915083)) (node (node (lf 1351717) (lf 1035922479140995116) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 1103463281693196296) (lf 5436465227) (lf 5436465227)) (lf 3162371) (lf 8053751819)))) (node (node (node (node (lf 548883) (lf 126450683084811) (lf 548883) (lf 548883)) (node (lf 88859811084653856798556166) (lf 1026915279752134700) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 1103475376589717516) (lf 1728595) (lf 1728595)) (lf 3162383)) (node (node (lf 95118293049477) (lf 819740902141902876) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 1026940568519524404) (lf 11745452199) (lf 11745452199)) (node (lf 6913040483) (lf 1103478677137915946) (lf 6913040483) (lf 6913040483)) (lf 3178833)) (node (node (lf 47832446984211) (lf 119852807651368) (lf 47832446984211) (lf 47832446984211)) (node (lf 1581239) (lf 1080969471202082880) (lf 1581239) (lf 1581239)) (node (lf 1630363545428901930) (lf 7674638245168773726220) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3441023)) (node (node (lf 2214846491) (lf 139646433427496) (lf 2214846491) (lf 2214846491)) (node (lf 14027366537) (lf 131949449314390) (lf 14027366537) (lf 14027366537)) (lf 811091) (lf 125353386082356))) (node (node (node (lf 1409359877) (lf 1080992560946429963) (lf 1409359877) (lf 1409359877)) (node (lf 26940786647049) (lf 864791188308672564) (lf 26940786647049) (lf 26940786647049)) (node (lf 12618104422856248672326) (lf 1103490770289606676) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3195163)) (node (node (lf 1302663) (lf 85768350105628) (lf 1302663) (lf 1302663)) (node (lf 132504104607919) (lf 1053968763756265524) (lf 132504104607919) (lf 132504104607919)) (node (lf 6778560549) (lf 134703731900490) (lf 6778560549) (lf 6778560549)) (lf 3440987)) (node (node (lf 12416360585) (lf 105558753935400) (lf 12416360585) (lf 12416360585)) (node (lf 1581121) (lf 1053947873974894656) (lf 1581121) (lf 1581121)) (node (lf 16175177957) (lf 7674611231267590848538) (lf 16175177957) (lf 16175177957)) (lf 1035913683047514123)) (node (node (lf 1318945) (lf 8043600165833586163756) (lf 1318945) (lf 1318945)) (node (lf 1053962173263995074) (lf 1144034160576233562) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 8523817079) (lf 100063611633675))) (node (node (node (lf 13221798021) (lf 1080949679992406044) (lf 13221798021) (lf 13221798021)) (node (lf 1053937981860438178) (lf 1035933474257109044) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 999920078253867210) (lf 134702523695130) (lf 999920078253867210) (lf 999920078253867210)) (lf 3195179)) (node (node (lf 10805715085) (lf 8486529180390187106332) (lf 10805715085) (lf 10805715085)) (node (lf 12282388643) (lf 1144014369366655030) (lf 12282388643) (lf 12282388643)) (node (lf 61029808136231) (lf 828744803935240200) (lf 61029808136231) (lf 61029808136231)) (lf 3506533)) (node (node (lf 10537361555) (lf 125351037141032) (lf 10537361555) (lf 10537361555)) (node (lf 15235342531) (lf 125351037157460) (lf 15235342531) (lf 15235342531)) (node (lf 110621361578709332299202606) (lf 882806693175001126) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 126450682626059)) (node (node (lf 2886000675) (lf 918828887621337132) (lf 2886000675) (lf 2886000675)) (node (lf 121509793849485) (lf 9372026978707803340900) (lf 121509793849485) (lf 121509793849485)) (lf 1941725) (lf 981896874993221643))) (node (node (node (lf 1187977) (lf 819740897712701468) (lf 1187977) (lf 1187977)) (node (lf 130303739076749) (lf 6443139124) (lf 130303739076749) (lf 130303739076749)) (node (lf 69825364451359) (lf 1103475378200330276) (lf 69825364451359) (lf 69825364451359)) (lf 3227973)) (node (node (lf 12013707411) (lf 864785690750451752) (lf 12013707411) (lf 12013707411)) (node (lf 16577388695) (lf 8043699256020504772672) (lf 16577388695) (lf 16577388695)) (node (lf 6913040425) (lf 6124985642184786214924) (lf 6913040425) (lf 6913040425)) (lf 3359091)) (node (node (lf 2214830093) (lf 125351037239336) (lf 2214830093) (lf 2214830093)) (node (lf 1630279) (lf 119853210615894) (lf 1630279) (lf 1630279)) (lf 7584211025) (lf 1053936877918584843)) (node (node (lf 55528894341157) (lf 1144008871808499756) (lf 55528894341157) (lf 55528894341157)) (node (lf 5302214727) (lf 1103472077786349576) (lf 5302214727) (lf 5302214727)) (lf 3260675) (lf 125353386082390)))) (node (node (node (node (lf 1204357) (lf 8053850123) (lf 1204357) (lf 1204357)) (node (lf 127005875364007) (lf 1144008871808598060) (lf 127005875364007) (lf 127005875364007)) (node (lf 5839151123) (lf 1103490769752735756) (lf 5839151123) (lf 5839151123)) (lf 3293455)) (node (node (lf 918820095555379332) (lf 8043645193033766928412) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 16040452263) (lf 1144034160575987764) (lf 16040452263) (lf 16040452263)) (node (lf 7181459523) (lf 1103492970789290026) (lf 7181459523) (lf 7181459523)) (lf 3293521)) (node (node (lf 10256777044239291965446) (lf 128649974415400) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953510063) (lf 8855419045659984740416) (lf 12953510063) (lf 12953510063)) (node (lf 131407411962027) (lf 828753600833699860) (lf 131407411962027) (lf 131407411962027)) (lf 85770966990876)) (node (node (lf 6375596059) (lf 94563637559340) (lf 6375596059) (lf 6375596059)) (node (lf 1663051) (lf 119854821277786) (lf 1663051) (lf 1663051)) (lf 2007267) (lf 128651921014836))) (node (node (node (lf 2483134469) (lf 139647037456504) (lf 2483134469) (lf 2483134469)) (node (lf 1400875) (lf 981884780365135924) (lf 1400875) (lf 1400875)) (node (lf 1558297154224275530) (lf 1103469879702585366) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3244321)) (node (node (lf 1187857) (lf 1144000075715477532) (lf 1187857) (lf 1187857)) (node (lf 132504104607889) (lf 128650914381876) (lf 132504104607889) (lf 132504104607889)) (node (lf 1099008066820260036) (lf 1103496271069052996) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3277151)) (node (node (lf 1319049) (lf 1026926274868150312) (lf 1319049) (lf 1319049)) (node (lf 106115221553312) (lf 1080976068271833164) (lf 106115221553312) (lf 106115221553312)) (node (lf 15906676909) (lf 7305658338692754096160) (lf 15906676909) (lf 15906676909)) (lf 85769960259595)) (node (node (lf 10625756950164884652048) (lf 9371765739143089799212) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 44535388921869) (lf 1144039658134208608) (lf 44535388921869) (lf 44535388921869)) (lf 8523800679) (lf 105562176667712))) (node (node (node (lf 319495) (lf 6715389547731715719196) (lf 319495) (lf 319495)) (node (lf 3020251173) (lf 1144019866924613684) (lf 3020251173) (lf 3020251173)) (node (lf 999919527894007962) (lf 1103496268250480666) (lf 999919527894007962) (lf 999919527894007962)) (lf 3178801)) (node (node (lf 11879456905) (lf 9371972895929856196636) (lf 11879456905) (lf 11879456905)) (node (lf 3557072917) (lf 100063611977782) (lf 3557072917) (lf 3557072917)) (node (lf 135805726941383) (lf 828752500516749320) (lf 135805726941383) (lf 135805726941383)) (lf 3391851)) (node (node (lf 120407194820755) (lf 139646433132584) (lf 120407194820755) (lf 120407194820755)) (node (lf 46734412128323) (lf 119853210615892) (lf 46734412128323) (lf 46734412128323)) (node (lf 132507192090799) (lf 999900283486847014) (lf 132507192090799) (lf 132507192090799)) (lf 94567060111404)) (node (node (lf 12013838499) (lf 8486421102795223040044) (lf 12013838499) (lf 12013838499)) (node (lf 130306155323533) (lf 1080990362460094566) (lf 130306155323533) (lf 130306155323533)) (lf 210015244697710) (lf 1080976068271767563))) (node (node (node (lf 614411) (lf 85767678754844) (lf 614411) (lf 614411)) (node (lf 1062946280693858444) (lf 131948912214068) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 140202699612319) (lf 1103490771363348516) (lf 140202699612319) (lf 140202699612319)) (lf 3260743)) (node (node (lf 14161207443) (lf 981879282806915112) (lf 14161207443) (lf 14161207443)) (node (lf 12886417590) (lf 105558888316992) (lf 12886417590) (lf 12886417590)) (node (lf 8121098341) (lf 7231790286609372577804) (lf 8121098341) (lf 8121098341)) (lf 3252619)) (node (node (lf 86322065875085) (lf 139646433230888) (lf 86322065875085) (lf 86322065875085)) (node (lf 12027736550504384708614) (lf 119854821228630) (lf 12027736550504384708614) (lf 12027736550504384708614)) (lf 1657386792661942320) (lf 1144008871808172039)) (node (node (lf 125905692565637) (lf 1035922479141011500) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449731143) (lf 134702523547656) (lf 7449731143) (lf 7449731143)) (lf 3383707) (lf 128649974693899))))) (node (node (node (node (node (lf 155653) (lf 1053962166686400523) (lf 155653) (lf 155653)) (node (lf 1026915284114751620) (lf 981879283209945132) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 12396716465226540220432) (lf 1103512759717183496) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 3293449)) (node (node (lf 81000834017446539126980612) (lf 1053928081825628188) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3154468903) (lf 125351037157428) (lf 3154468903) (lf 3154468903)) (node (lf 139652943790238) (lf 1103478676869480486) (lf 139652943790238) (lf 139652943790238)) (lf 3244363)) (node (node (lf 46732801122323) (lf 94566053412904) (lf 46732801122323) (lf 46732801122323)) (node (lf 11946770586) (lf 1053947873035190336) (lf 11946770586) (lf 11946770586)) (node (lf 1621361844068073512) (lf 8781316788803793485836) (lf 1621361844068073512) (lf 1621361844068073512)) (lf 3506553)) (node (node (lf 121506572181645) (lf 1080990361923141672) (lf 121506572181645) (lf 121506572181645)) (node (lf 14027382981) (lf 1035953265466703958) (lf 14027382981) (lf 14027382981)) (lf 132507124990160) (lf 112155286732811))) (node (node (node (lf 1597575) (lf 1144039658134208523) (lf 1597575) (lf 1597575)) (node (lf 8486322024707295297670) (lf 1035922480349102124) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 186922681647172) (lf 1103466581033435156) (lf 186922681647172) (lf 186922681647172)) (lf 3162391)) (node (node (lf 647185) (lf 8855301932278463594524) (lf 647185) (lf 647185)) (node (lf 62125695672361) (lf 8053850164) (lf 62125695672361) (lf 62125695672361)) (node (lf 15369789603) (lf 1103490772168654896) (lf 15369789603) (lf 15369789603)) (lf 3473749)) (node (node (lf 1237141) (lf 100061195714600) (lf 1237141) (lf 1237141)) (node (lf 1499295) (lf 1144019866924875840) (lf 1499295) (lf 1499295)) (node (lf 1071986469458493610) (lf 828753600967917590) (lf 1071986469458493610) (lf 1071986469458493610)) (lf 864776899422322716)) (node (node (lf 14966595743) (lf 1035922479140732972) (lf 14966595743) (lf 14966595743)) (node (lf 120410282221763) (lf 8855473103149164445786) (lf 120410282221763) (lf 120410282221763)) (lf 2023603) (lf 139646432870407))) (node (node (node (lf 9463472261) (lf 864776894657396764) (lf 9463472261) (lf 9463472261)) (node (lf 129204361732267) (lf 1144014369366392884) (lf 129204361732267) (lf 129204361732267)) (node (lf 122610379350171) (lf 134702523662358) (lf 122610379350171) (lf 122610379350171)) (lf 3162407)) (node (node (lf 2214731785) (lf 8412697168098940895260) (lf 2214731785) (lf 2214731785)) (node (lf 1080969475564880016) (lf 864791189785149494) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1892455) (lf 1103512763877933126) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 10404098780955983101962) (lf 112155958018088) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 6644359235) (lf 1026932873280389196) (lf 6644359235) (lf 6644359235)) (node (lf 69826572574823) (lf 828753601907441700) (lf 69826572574823) (lf 69826572574823)) (lf 3489988619)) (node (node (lf 10805813393) (lf 864785692898099244) (lf 10805813393) (lf 10805813393)) (node (lf 1495237412451287052) (lf 139646433427552) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 7986667575) (lf 1035933476472012864))) (node (node (node (lf 1630343) (lf 8043555121041219354652) (lf 1630343) (lf 1630343)) (node (lf 3020201997) (lf 1035940071326974004) (lf 3020201997) (lf 3020201997)) (node (lf 1826911) (lf 1103478676466827296) (lf 1826911) (lf 1826911)) (lf 3375413)) (node (node (lf 7674638256168252833928) (lf 1053928082765594652) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639155) (lf 9371981917422762115126) (lf 12416639155) (lf 12416639155)) (node (lf 1108016365720846502) (lf 828759097586614280) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3162479)) (node (node (lf 18143888236565) (lf 8053768232) (lf 18143888236565) (lf 18143888236565)) (node (lf 11953940561512599404548) (lf 8053850196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 131407411994799) (lf 909834889216999492) (lf 131407411994799) (lf 131407411994799)) (lf 918828887084204043)) (node (node (lf 12013887651) (lf 94563772039212) (lf 12013887651) (lf 12013887651)) (node (lf 8707854109071898132620) (lf 1144042956669255786) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 17114783967) (lf 128649974677515)))) (node (node (node (node (lf 286731) (lf 125353386082400) (lf 286731) (lf 286731)) (node (lf 56628540153895) (lf 8855419034664868462636) (lf 56628540153895) (lf 56628540153895)) (node (lf 132505178579089) (lf 1103469879031496716) (lf 132505178579089) (lf 132505178579089)) (lf 3244301)) (node (node (lf 95118293082253) (lf 7084369465202851627036) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 8053768244) (lf 11879702695) (lf 11879702695)) (node (lf 1585320401457250336) (lf 1103496269055787046) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440973)) (node (node (lf 10537312403) (lf 112155286732840) (lf 10537312403) (lf 10537312403)) (node (lf 434221) (lf 981890277923536960) (lf 434221) (lf 434221)) (node (lf 61030076604459) (lf 7305604284502109274124) (lf 61030076604459) (lf 61030076604459)) (lf 3359103)) (node (node (lf 990878240020267148) (lf 128650914381864) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14027382921) (lf 1080990361923141718) (lf 14027382921) (lf 14027382921)) (lf 132506990543024) (lf 119855827861556))) (node (node (node (lf 873787397950718084) (lf 126452897874022) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 26940786663433) (lf 1080958476622889004) (lf 26940786663433) (lf 26940786663433)) (node (lf 47834326425623) (lf 1103478675661520916) (lf 47834326425623) (lf 47834326425623)) (lf 3293463)) (node (node (lf 1187975) (lf 918820093944234012) (lf 1187975) (lf 1187975)) (node (lf 91882494649641645491159056) (lf 1080989262411497524) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 15772442787) (lf 1103512762401538096) (lf 15772442787) (lf 15772442787)) (lf 3490135)) (node (node (lf 1237129) (lf 1080963973643681832) (lf 1237129) (lf 1237129)) (node (lf 17114259631) (lf 9371972915721065496640) (lf 17114259631) (lf 17114259631)) (node (lf 15906726117) (lf 828752501724708890) (lf 15906726117) (lf 15906726117)) (lf 85767544340491)) (node (node (lf 1302679) (lf 1144008871808237612) (lf 1302679) (lf 1302679)) (node (lf 119860459299010) (lf 1053962167626055770) (lf 119860459299010) (lf 119860459299010)) (lf 1108019663920054450) (lf 100061329932299))) (node (node (node (lf 13221601413) (lf 85768349745180) (lf 13221601413) (lf 13221601413)) (node (lf 11745452195) (lf 981890277923356724) (lf 11745452195) (lf 11745452195)) (node (lf 122610245066907) (lf 1103472078994309146) (lf 122610245066907) (lf 122610245066907)) (lf 3309863)) (node (node (lf 5436088337) (lf 1053928081825988636) (lf 5436088337) (lf 5436088337)) (node (lf 3691405347) (lf 1035927976699150390) (lf 3691405347) (lf 3691405347)) (node (lf 6912794663) (lf 1103512764549021776) (lf 6912794663) (lf 6912794663)) (lf 3375461)) (node (node (lf 87421711769747) (lf 112158239719464) (lf 87421711769747) (lf 87421711769747)) (node (lf 15235326147) (lf 1144026463994839116) (lf 15235326147) (lf 15235326147)) (node (lf 110621361578709332567834670) (lf 999900283352629284) (lf 110621361578709332567834670) (lf 110621361578709332567834670)) (lf 9060483112)) (node (node (lf 1335331) (lf 8855301941074556616748) (lf 1335331) (lf 1335331)) (node (lf 114912724082829) (lf 8855491123045232099428) (lf 114912724082829) (lf 114912724082829)) (lf 25233924214) (lf 105562176946240))) (node (node (node (lf 9740061023700435124228) (lf 8855211860285916020764) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 95119232770189) (lf 1144026463994478644) (lf 95119232770189) (lf 95119232770189)) (node (lf 69825498701911) (lf 1103496268653133856) (lf 69825498701911) (lf 69825498701911)) (lf 3350935)) (node (node (lf 1812127763) (lf 1144000075715772444) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 1144014369366933558) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076870067985174806694) (lf 5682263784414951669772) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3342703)) (node (node (lf 1946378261) (lf 1080983764853276712) (lf 1946378261) (lf 1946378261)) (node (lf 15369543813) (lf 1080992560946430036) (lf 15369543813) (lf 15369543813)) (lf 1144046262788341934) (lf 94564442800139)) (node (node (lf 29140078370853) (lf 1053936877918912556) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436465223) (lf 1103464381204840456) (lf 5436465223) (lf 5436465223)) (lf 3187075) (lf 139647037456468)))) (node (node (node (node (lf 548899) (lf 128649974775819) (lf 548899) (lf 548899)) (node (lf 88859811120682653817520134) (lf 1053936877919010860) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5839167571) (lf 1103478675124649996) (lf 5839167571) (lf 5839167571)) (lf 3211535)) (node (node (lf 112711552835717) (lf 7527136358968959959068) (lf 112711552835717) (lf 112711552835717)) (node (lf 1433771) (lf 1053962166686400564) (lf 1433771) (lf 1433771)) (node (lf 7181475939) (lf 134702523826218) (lf 7181475939) (lf 7181475939)) (lf 3211601)) (node (node (lf 47832447049751) (lf 6442876968) (lf 47832447049751) (lf 47832447049751)) (node (lf 1581231) (lf 105561170034752) (lf 1581231) (lf 1581231)) (node (lf 1630361895557480490) (lf 936849886958714892) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3473791)) (node (node (lf 2214846487) (lf 819749693805723692) (lf 2214846487) (lf 2214846487)) (node (lf 1613961) (lf 139646433427542) (lf 1613961) (lf 1613961)) (lf 679987) (lf 125351036878859))) (node (node (node (lf 2483101701) (lf 128650914381835) (lf 2483101701) (lf 2483101701)) (node (lf 3288670245) (lf 918834384642424884) (lf 3288670245) (lf 3288670245)) (node (lf 12618104422856248672278) (lf 1103492969312894996) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3244315)) (node (node (lf 1433735) (lf 1053928081825890332) (lf 1433735) (lf 1433735)) (node (lf 106114751766673) (lf 1080990361923141684) (lf 106114751766673) (lf 106114751766673)) (node (lf 1603336999258325028) (lf 134704134553680) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3473755)) (node (node (lf 1220745) (lf 105558888153128) (lf 1220745) (lf 1220745)) (node (lf 12953526449) (lf 1080969471739166784) (lf 12953526449) (lf 12953526449)) (node (lf 16175177933) (lf 882806692369694746) (lf 16175177933) (lf 16175177933)) (lf 1053928081825431563)) (node (node (lf 53330676293661) (lf 819749696624312364) (lf 53330676293661) (lf 53330676293661)) (node (lf 128657491845314) (lf 1035953265466703968) (lf 128657491845314) (lf 128657491845314)) (lf 8121147495) (lf 1144014369970962486))) (node (node (node (lf 1105927) (lf 85769960357916) (lf 1105927) (lf 1105927)) (node (lf 1417261) (lf 1053947873035026484) (lf 1417261) (lf 1417261)) (node (lf 999920078253867162) (lf 1103489671180615706) (lf 999920078253867162) (lf 999920078253867162)) (lf 3244331)) (node (node (lf 11879456909) (lf 8634103132980131954716) (lf 11879456909) (lf 11879456909)) (node (lf 12282388627) (lf 8412697182392592056374) (lf 12282388627) (lf 12282388627)) (node (lf 131407143526599) (lf 8191029983444245594120) (lf 131407143526599) (lf 131407143526599)) (lf 3309929)) (node (node (lf 120407060603027) (lf 126450682986536) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161633475) (lf 126450683002964) (lf 14161633475) (lf 14161633475)) (node (lf 110621361574202983892762670) (lf 891813892429758502) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 9060679720)) (node (node (lf 6644097059) (lf 918828887755554860) (lf 6644097059) (lf 6644097059)) (node (lf 130305886871693) (lf 1144039658134372452) (lf 130305886871693) (lf 130305886871693)) (lf 16376496348) (lf 1026932871938015243))) (node (node (node (lf 106507) (lf 864776894657495068) (lf 106507) (lf 106507)) (node (lf 1062946280693907620) (lf 125351037141044) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 105784551419033653416149022) (lf 1103478676735262756) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3162439)) (node (node (lf 14161191059) (lf 918828887084204072) (lf 14161191059) (lf 14161191059)) (node (lf 135801968320663) (lf 918839883542921280) (lf 135801968320663) (lf 135801968320663)) (node (lf 8121098343) (lf 6272559594774731063308) (lf 8121098343) (lf 8121098343)) (lf 3391859)) (node (node (lf 1946329101) (lf 126450683084840) (lf 1946329101) (lf 1946329101)) (node (lf 56630687883331) (lf 1026940568519524438) (lf 56630687883331) (lf 56630687883331)) (lf 7584210993) (lf 1080958476085461003)) (node (node (lf 88253503491431971867082756) (lf 981879282807259180) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 6375989323) (lf 1103473177297993736) (lf 6375989323) (lf 6375989323)) (lf 3285391) (lf 126452897726550)))) (node (node (node (node (lf 1335429) (lf 139647037456480) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 8486529189186280128556) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14698569923) (lf 1103492968776024076) (lf 14698569923) (lf 14698569923)) (lf 3326223)) (node (node (lf 918828891648401540) (lf 864776896805077020) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1958063) (lf 125351037239348) (lf 1958063) (lf 1958063)) (node (lf 7181459491) (lf 1103496269324222506) (lf 7181459491) (lf 7181459491)) (lf 3342673)) (node (node (lf 10671546515) (lf 131948911951912) (lf 10671546515) (lf 10671546515)) (node (lf 12953510047) (lf 981890279936835648) (lf 12953510047) (lf 12953510047)) (node (lf 131407411765419) (lf 7305658332095684329492) (lf 131407411765419) (lf 131407411765419)) (lf 774704906874748956)) (node (node (lf 6375596055) (lf 94563771777068) (lf 6375596055) (lf 6375596055)) (node (lf 58829979623499) (lf 8486529214475047567450) (lf 58829979623499) (lf 58829979623499)) (lf 2007251) (lf 128649974415371))) (node (node (node (lf 4630618117) (lf 139646433427467) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 100062001020980) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1558297154224275482) (lf 1103472078725873686) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3277089)) (node (node (lf 1140957193) (lf 1026906483659030556) (lf 1140957193) (lf 1140957193)) (node (lf 864788446912544912) (lf 1144042956669141044) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1099008066820260004) (lf 1103503967650562116) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3318163)) (node (node (lf 1515681) (lf 1035933474257109032) (lf 1515681) (lf 1515681)) (node (lf 1597507) (lf 112158239785036) (lf 1597507) (lf 1597507)) (node (lf 15906480301) (lf 7674593220167616217120) (lf 15906480301) (lf 15906480301)) (lf 1144000076319801372)) (node (node (lf 10625756967207516225552) (lf 7527136367765052981292) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 42336231399437) (lf 1080990361923141728) (lf 42336231399437) (lf 42336231399437)) (lf 8523800663) (lf 981890280943468608))) (node (node (node (lf 581639) (lf 7084324429206577840156) (lf 581639) (lf 581639)) (node (lf 24741897609229) (lf 112155823800372) (lf 24741897609229) (lf 24741897609229)) (node (lf 14832853197) (lf 1103503964831989786) (lf 14832853197) (lf 14832853197)) (lf 3211569)) (node (node (lf 14026940553) (lf 8634112140179386712092) (lf 14026940553) (lf 14026940553)) (node (lf 1387137825643986964) (lf 8855464076158700388406) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 135805726941351) (lf 6494001586253917896712) (lf 135805726941351) (lf 135805726941351)) (lf 3441003)) (node (node (lf 14698143899) (lf 119852807929896) (lf 14698143899) (lf 14698143899)) (node (lf 55531042021443) (lf 119854821228628) (lf 55531042021443) (lf 55531042021443)) (node (lf 140203907735783) (lf 1071957877524906022) (lf 140203907735783) (lf 140203907735783)) (lf 94561490010123)) (node (node (lf 15235063971) (lf 8633995055385167888428) (lf 15235063971) (lf 15235063971)) (node (lf 130305886822541) (lf 9372026979807314968678) (lf 130305886822541) (lf 130305886822541)) (lf 210015244697694) (lf 9060401236))) (node (node (node (lf 1155085) (lf 981870486713958428) (lf 1155085) (lf 1155085)) (node (lf 1433647) (lf 8053751860) (lf 1433647) (lf 1433647)) (node (lf 17047478490) (lf 1103492970386636836) (lf 17047478490) (lf 17047478490)) (lf 3293511)) (node (node (lf 12013756563) (lf 94564442800168) (lf 12013756563) (lf 12013756563)) (node (lf 1466539) (lf 981890277923520576) (lf 1466539) (lf 1466539)) (node (lf 7584129065) (lf 7305577262904345001996) (lf 7584129065) (lf 7584129065)) (lf 3375481)) (node (node (lf 121506572230805) (lf 1035953265466703912) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027736550504854511622) (lf 1144034160575987798) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 132507192107217) (lf 1144008871808172043)) (node (node (lf 94569074278532) (lf 1053936877918928940) (lf 94569074278532) (lf 94569074278532)) (node (lf 7449862223) (lf 1103489669972656136) (lf 7449862223) (lf 7449862223)) (lf 3178761) (lf 9060679766))))) (node (node (node (node (node (lf 286725) (lf 119854821228555) (lf 286725) (lf 286725)) (node (lf 125355869642884) (lf 8412697176895033917484) (lf 125355869642884) (lf 125355869642884)) (node (lf 12396716473473078771728) (lf 1103463281961631756) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 3326217)) (node (node (lf 81000834017453136398098442) (lf 1080949679992504348) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 7449468971) (lf 126450683002932) (lf 7449468971) (lf 7449468971)) (node (lf 53332689952801) (lf 134702523793446) (lf 53332689952801) (lf 53332689952801)) (lf 3342667)) (node (node (lf 46732801187861) (lf 1144008871808172072) (lf 46732801187861) (lf 46732801187861)) (node (lf 532533) (lf 1080969471202066496) (lf 532533) (lf 532533)) (node (lf 1621361844068057128) (lf 828744804203675660) (lf 1621361844068057128) (lf 1621361844068057128)) (lf 3187075)) (node (node (lf 720662262378037388) (lf 126451891093544) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1630405) (lf 1080989262411497558) (lf 1630405) (lf 1630405)) (lf 132507124990128) (lf 9060384820))) (node (node (node (lf 1335443) (lf 1053968765702455398) (lf 1335443) (lf 1335443)) (node (lf 26940786663461) (lf 8855491092258906521644) (lf 26940786663461) (lf 26940786663461)) (node (lf 186922681647124) (lf 1103469879568367636) (lf 186922681647124) (lf 186922681647124)) (lf 3211543)) (node (node (lf 647199) (lf 864776898415689756) (lf 647199) (lf 647199)) (node (lf 62126769446953) (lf 139646433230900) (lf 62126769446953) (lf 62126769446953)) (node (lf 15772475619) (lf 1103492971191943216) (lf 15772475619) (lf 15772475619)) (lf 3490133)) (node (node (lf 12416458903) (lf 100061329932328) (lf 12416458903) (lf 12416458903)) (node (lf 2089143) (lf 8486529200181396406336) (lf 2089143) (lf 2089143)) (node (lf 1062978719843958954) (lf 7305658333195195957270) (lf 1062978719843958954) (lf 1062978719843958954)) (lf 864776894657298443)) (node (node (lf 10671579287) (lf 1053936877918650412) (lf 10671579287) (lf 10671579287)) (node (lf 129206375243971) (lf 1035947769116541018) (lf 129206375243971) (lf 129206375243971)) (lf 1859795) (lf 139647037456436))) (node (node (node (lf 11074084997) (lf 85767544438812) (lf 11074084997) (lf 11074084997)) (node (lf 11611234467) (lf 918839882200645684) (lf 11611234467) (lf 11611234467)) (node (lf 121510733439179) (lf 1103490770423824406) (lf 121510733439179) (lf 121510733439179)) (lf 3211559)) (node (node (lf 3288473609) (lf 8855419025868775440412) (lf 3288473609) (lf 3288473609)) (node (lf 1080969475564863632) (lf 918834387595395126) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 6913024071) (lf 1103496271471706186) (lf 6913024071) (lf 6913024071)) (lf 3473761)) (node (node (lf 85232590831888008332066826) (lf 1026932871938015272) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13356277955) (lf 1035940072535146572) (lf 13356277955) (lf 13356277955)) (node (lf 62129856897071) (lf 828759099465662500) (lf 62129856897071) (lf 62129856897071)) (lf 105562176487464)) (node (node (lf 12953329821) (lf 8412580083304722071596) (lf 12953329821) (lf 12953329821)) (node (lf 114912724082885) (lf 8855473108646722584676) (lf 114912724082885) (lf 114912724082885)) (lf 17114783975) (lf 1035933474257109003))) (node (node (node (lf 1122313) (lf 8412490002516081475612) (lf 1122313) (lf 1122313)) (node (lf 11068262641749675245580) (lf 1053954470104891444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 53332690034775) (lf 134702523744288) (lf 53332690034775) (lf 53332690034775)) (lf 3391797)) (node (node (lf 1204243) (lf 9371999917527620468764) (lf 1204243) (lf 1204243)) (node (lf 12416639143) (lf 1053942376416755766) (lf 12416639143) (lf 12416639143)) (node (lf 1071983720075411622) (lf 891813890416492552) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3244399)) (node (node (lf 18143888236557) (lf 139646433148968) (lf 18143888236557) (lf 18143888236557)) (node (lf 15369543875) (lf 1080989262411497556) (lf 15369543875) (lf 15369543875)) (node (lf 1144046262788374758) (lf 999906881764573252) (lf 1144046262788374758) (lf 1144046262788374758)) (lf 94567060373548)) (node (node (lf 15235113123) (lf 981879282807242796) (lf 15235113123) (lf 15235113123)) (node (lf 8707854107422429315212) (lf 1144046255204139120) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 17114718431) (lf 131948912214027)))) (node (node (node (node (lf 548875) (lf 125351037239307) (lf 548875) (lf 548875)) (node (lf 56628540203047) (lf 981879284820557868) (lf 56628540203047) (lf 56628540203047)) (node (lf 16174948497) (lf 1103472078054785036) (lf 16174948497) (lf 16174948497)) (lf 3260685)) (node (node (lf 112710479126669) (lf 8412535038512355262492) (lf 112710479126669) (lf 112710479126669)) (node (lf 1450159) (lf 139646433148980) (lf 1450159) (lf 1450159)) (node (lf 193520556703776) (lf 1103503965637296166) (lf 193520556703776) (lf 193520556703776)) (lf 3457357)) (node (node (lf 10537312389) (lf 5637570600) (lf 10537312389) (lf 10537312389)) (node (lf 434205) (lf 1026926274868330560) (lf 434205) (lf 434205)) (node (lf 1630363545429098570) (lf 8781343810401557757964) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3383707)) (node (node (lf 990879889489035404) (lf 131949449314344) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1630345) (lf 126451891093590) (lf 1630345) (lf 1630345)) (lf 974947) (lf 119852807651339))) (node (node (node (lf 1089541) (lf 126451891093515) (lf 1089541) (lf 1089541)) (node (lf 3288670247) (lf 9372026947921477763116) (lf 3288670247) (lf 3288670247)) (node (lf 52232641372183) (lf 134702523645972) (lf 52232641372183) (lf 52232641372183)) (lf 3326231)) (node (node (lf 1302673) (lf 9371864809538799108124) (lf 1302673) (lf 1302673)) (node (lf 106114751783085) (lf 125352379449396) (lf 106114751783085) (lf 106114751783085)) (node (lf 1876069) (lf 134703329247300) (lf 1876069) (lf 1876069)) (lf 3359067)) (node (node (lf 1515671) (lf 100063611633704) (lf 1515671) (lf 1515671)) (node (lf 17114259615) (lf 8855473088855513284672) (lf 17114259615) (lf 17114259615)) (node (lf 15906726093) (lf 828753601236353050) (lf 15906726093) (lf 15906726093)) (lf 85770967367708)) (node (node (lf 14966579351) (lf 7084369473998944649260) (lf 14966579351) (lf 14966579351)) (node (lf 128656552321218) (lf 1080983765390327898) (lf 128656552321218) (lf 128656552321218)) (lf 2007269) (lf 1026920777309929483))) (node (node (node (lf 11074183301) (lf 1026906483658653724) (lf 11074183301) (lf 11074183301)) (node (lf 15772016811) (lf 105559559241780) (lf 15772016811) (lf 15772016811)) (node (lf 122610245001371) (lf 1103473178505953306) (lf 122610245001371) (lf 122610245001371)) (lf 3326247)) (node (node (lf 5436219409) (lf 1080949679992864796) (lf 5436219409) (lf 5436219409)) (node (lf 3691405331) (lf 1080963973643943990) (lf 3691405331) (lf 3691405331)) (node (lf 61029808365639) (lf 5460866824533992112136) (lf 61029808365639) (lf 61029808365639)) (lf 3391845)) (node (node (lf 10671595675) (lf 1144026463994478632) (lf 10671595675) (lf 10671595675)) (node (lf 13624729795) (lf 119852807929940) (lf 13624729795) (lf 13624729795)) (node (lf 110620845065368920025317422) (lf 828755801064947750) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 6442778635)) (node (node (lf 2617548835) (lf 864785694508711980) (lf 2617548835) (lf 2617548835)) (node (lf 121509793849541) (lf 1053967665184194660) (lf 121509793849541) (lf 121509793849541)) (lf 2007277) (lf 105561169854475))) (node (node (node (lf 1188972292462395396) (lf 774704905868115996) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 130303739125901) (lf 5772050484) (lf 130303739125901) (lf 130303739125901)) (node (lf 69825498701855) (lf 1103503965234642976) (lf 69825498701855) (lf 69825498701855)) (lf 3547567)) (node (node (lf 10134659219) (lf 94561490010152) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 918839882737614912) (lf 12282388631) (lf 12282388631)) (node (lf 7584145509) (lf 5903624713299868942348) (lf 7584145509) (lf 7584145509)) (lf 3408241)) (node (node (lf 18143888187405) (lf 119854821228584) (lf 18143888187405) (lf 18143888187405)) (node (lf 125907840311429) (lf 131949449314388) (lf 125907840311429) (lf 125907840311429)) (lf 1144045712696983726) (lf 1026915279751708683)) (node (node (lf 55528357437477) (lf 1080958476085788716) (lf 55528357437477) (lf 55528357437477)) (node (lf 6376005711) (lf 1103466580228128776) (lf 6376005711) (lf 6376005711)) (lf 3195139) (lf 119855827861590)))) (node (node (node (node (lf 77978150488493595035746308) (lf 131950455947360) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553286) (lf 1080958476085887020) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 6107603027) (lf 134702523580428) (lf 6107603027) (lf 6107603027)) (lf 3244303)) (node (node (lf 112711552966797) (lf 864776895999770652) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 1080983764853276724) (lf 16040452267) (lf 16040452267)) (node (lf 7181492323) (lf 1103489672254357546) (lf 7181492323) (lf 7181492323)) (lf 3244369)) (node (node (lf 10256632915856606773254) (lf 125351036878888) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1581215) (lf 1144019866924793920) (lf 1581215) (lf 1581215)) (node (lf 130307900137643) (lf 828750302298767380) (lf 130307900137643) (lf 130307900137643)) (lf 3506559)) (node (node (lf 6375612447) (lf 864785690750517292) (lf 6375612447) (lf 6375612447)) (node (lf 1712265) (lf 1026940568519573594) (lf 1712265) (lf 1712265)) (lf 1666396739890462770) (lf 126452897726516))) (node (node (node (lf 4630585349) (lf 1144042956669141003) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 100061195714612) (lf 2751766537) (lf 2751766537)) (node (lf 1794139) (lf 1103496267847827476) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 1433759) (lf 1080949679992766492) (lf 1433759) (lf 1433759)) (node (lf 132504104607917) (lf 126451891093556) (lf 132504104607917) (lf 132504104607917)) (node (lf 125909316706469) (lf 134705074077790) (lf 125909316706469) (lf 125909316706469)) (lf 3490139)) (node (node (lf 1515669) (lf 981890277923356712) (lf 1515669) (lf 1515669)) (node (lf 12953526433) (lf 1144019866925072448) (lf 12953526433) (lf 12953526433)) (node (lf 16175177901) (lf 828752502127362080) (lf 16175177901) (lf 16175177901)) (lf 1080949679992307723)) (node (node (lf 53330676293649) (lf 8855256905078282829868) (lf 53330676293649) (lf 53330676293649)) (node (lf 1679437) (lf 1080989262411497568) (lf 1679437) (lf 1679437)) (lf 8121147479) (lf 1144014369366392843))) (node (node (node (lf 73735) (lf 1144000075715117084) (lf 73735) (lf 73735)) (node (lf 26941055131685) (lf 1080969471201902644) (lf 26941055131685) (lf 26941055131685)) (node (lf 999920078253801626) (lf 1103490770692259866) (lf 999920078253801626) (lf 999920078253801626)) (lf 3391789)) (node (node (lf 14026940557) (lf 8855464061865049227292) (lf 14026940557) (lf 14026940557)) (node (lf 1466531) (lf 981884782378696758) (lf 1466531) (lf 1466531)) (node (lf 131407143526567) (lf 6125057697579801018376) (lf 131407143526567) (lf 131407143526567)) (lf 3342697)) (node (node (lf 14698127515) (lf 131948912214056) (lf 14698127515) (lf 14698127515)) (node (lf 15235375299) (lf 131948912230484) (lf 15235375299) (lf 15235375299)) (node (lf 132507192090855) (lf 909828290939273254) (lf 132507192090855) (lf 132507192090855)) (lf 139647037456424)) (node (node (lf 11208532131) (lf 918828888426643500) (lf 11208532131) (lf 11208532131)) (node (lf 114912724033677) (lf 8855491124144743727206) (lf 114912724033677) (lf 114912724033677)) (lf 2089087) (lf 1035940071326973963))) (node (node (node (lf 221195) (lf 918820090991247388) (lf 221195) (lf 221195)) (node (lf 1062946280693907596) (lf 126450682986548) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 105785658228184424664121374) (lf 134702523777060) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211591)) (node (node (lf 10403111059) (lf 94563637493800) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 8412634137495366893632) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 7584145449) (lf 6493920523659648335884) (lf 7584145449) (lf 7584145449)) (lf 3424627)) (node (node (lf 88521223397525) (lf 131948912312360) (lf 88521223397525) (lf 88521223397525)) (node (lf 12027664488512300269574) (lf 1035947767908483158) (lf 12027664488512300269574) (lf 12027664488512300269574)) (lf 62129856716849) (lf 94567060668460)) (node (node (lf 88255274378863047984037892) (lf 94564443144236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 7449731147) (lf 1103475376321282056) (lf 7449731147) (lf 7449731147)) (lf 3318163) (lf 126450683002891)))) (node (node (node (node (lf 1597573) (lf 1035953265466703883) (lf 1597573) (lf 1597573)) (node (lf 1035923583015338118) (lf 8855464070661142249516) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14698569875) (lf 1103496267310956556) (lf 14698569875) (lf 14698569875)) (lf 3195157)) (node (node (lf 918828892453707908) (lf 8412580074508629049372) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 1450033) (lf 126450683084852) (lf 1450033) (lf 1450033)) (node (lf 15504023779) (lf 1103512761998884906) (lf 15504023779) (lf 15504023779)) (lf 3375445)) (node (node (lf 12282159251) (lf 8053489704) (lf 12282159251) (lf 12282159251)) (node (lf 17114341551) (lf 9371927879724791709760) (lf 17114341551) (lf 17114341551)) (node (lf 129207851638955) (lf 936849887495585812) (lf 129207851638955) (lf 129207851638955)) (lf 774704900767711243)) (node (node (lf 10805829787) (lf 981879282806980652) (lf 10805829787) (lf 10805829787)) (node (lf 99739700883462732043010058) (lf 8855464095949909688410) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2007219) (lf 131948911951883))) (node (node (node (lf 2483200005) (lf 774704900767809564) (lf 2483200005) (lf 2483200005)) (node (lf 90068884478223274941366282) (lf 1026920777309929524) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1558297154224209946) (lf 1103473178237517846) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3326241)) (node (node (lf 2214731789) (lf 1035913683047989276) (lf 2214731789) (lf 2214731789)) (node (lf 1080969475564880044) (lf 131949449314356) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1099004218327990436) (lf 1103512763743715396) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342687)) (node (node (lf 1515657) (lf 1080969471201902632) (lf 1515657) (lf 1515657)) (node (lf 4765294659) (lf 112158239801420) (lf 4765294659) (lf 4765294659)) (node (lf 1957999) (lf 8191102054232423186464) (lf 1957999) (lf 1957999)) (lf 1144000075715018763)) (node (node (lf 10805829789) (lf 864785692092792876) (lf 10805829789) (lf 10805829789)) (node (lf 44535388872717) (lf 126451891093600) (lf 44535388872717) (lf 44535388872717)) (lf 8523800631) (lf 105559559241739))) (node (node (node (lf 1122439) (lf 7527046286976412385308) (lf 1122439) (lf 1122439)) (node (lf 3020251149) (lf 981896874993221684) (lf 3020251149) (lf 3020251149)) (node (lf 14832853149) (lf 1103472079396962336) (lf 14832853149) (lf 14832853149)) (lf 3244337)) (node (node (lf 11879587985) (lf 8855473069064303984668) (lf 11879587985) (lf 11879587985)) (node (lf 1499191) (lf 1026920778652483638) (lf 1499191) (lf 1499191)) (node (lf 131407143297191) (lf 828753600028393480) (lf 131407143297191) (lf 131407143297191)) (lf 3457387)) (node (node (lf 14698111123) (lf 125351037157416) (lf 14698111123) (lf 14698111123)) (node (lf 55531042086981) (lf 1144034160575987796) (lf 55531042086981) (lf 55531042086981)) (node (lf 132507192058031) (lf 8191246172719034187814) (lf 132507192058031) (lf 132507192058031)) (lf 819749693805658123)) (node (node (lf 11476983971) (lf 8855355984270085161004) (lf 11476983971) (lf 11476983971)) (node (lf 8707854109071898132676) (lf 1144040757646000230) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 210015244632158) (lf 9060483156))) (node (node (node (lf 42334217805837) (lf 85768349843484) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288719403) (lf 139646433132596) (lf 3288719403) (lf 3288719403)) (node (lf 14967062686) (lf 1103496268921569316) (lf 14967062686) (lf 14967062686)) (lf 3342663)) (node (node (lf 14161240211) (lf 1026915279751708712) (lf 14161240211) (lf 14161240211)) (node (lf 1466523) (lf 105559559405632) (lf 1466523) (lf 1466523)) (node (lf 8120999977) (lf 7453151215494289850380) (lf 8120999977) (lf 8120999977)) (lf 3408249)) (node (node (lf 121506572230797) (lf 1080989262411497512) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 125351037239382) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 132507192107185) (lf 105562176487476)) (node (node (lf 125355869642914) (lf 1080958476085805100) (lf 125355869642914) (lf 125355869642914)) (node (lf 1712209) (lf 1103490769484300296) (lf 1712209) (lf 1712209)) (lf 3211529) (lf 139647037456470))))) (node (node (node (node (node (lf 548869) (lf 1144034161180262490) (lf 548869) (lf 548869)) (node (lf 30239321546787) (lf 8486484153190006341676) (lf 30239321546787) (lf 30239321546787)) (node (lf 16174948557) (lf 1103464381473275916) (lf 16174948557) (lf 16174948557)) (lf 3178765)) (node (node (lf 95117487743109) (lf 85769960456220) (lf 95117487743109) (lf 95117487743109)) (node (lf 7449468967) (lf 128649974693940) (lf 7449468967) (lf 7449468967)) (node (lf 193520556818512) (lf 1103489671985922086) (lf 193520556818512) (lf 193520556818512)) (lf 3375437)) (node (node (lf 46732801122309) (lf 100059182432296) (lf 46732801122309) (lf 46732801122309)) (node (lf 532525) (lf 105561170018368) (lf 532525) (lf 532525)) (node (lf 1925227) (lf 6125012663782550487052) (lf 1925227) (lf 1925227)) (lf 3219847)) (node (node (lf 990879889489084564) (lf 1144040757645852712) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 13356277897) (lf 125352379449430) (lf 13356277897) (lf 13356277897)) (lf 1085498367919390896) (lf 5637570571))) (node (node (node (lf 1597587) (lf 1053968763756265483) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1053936878858616876) (lf 22542605918217) (lf 22542605918217)) (node (lf 1531270608053633044) (lf 1103472078591655956) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3227927)) (node (node (lf 647215) (lf 9371810766343270563868) (lf 647215) (lf 647215)) (node (lf 91880723694654925561987088) (lf 1035953265466703924) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 15504007331) (lf 1103496269726875696) (lf 15504007331) (lf 15504007331)) (lf 3359063)) (node (node (lf 1319063) (lf 1026920777309929512) (lf 1319063) (lf 1319063)) (node (lf 2089135) (lf 8855464081656258527296) (lf 2089135) (lf 2089135)) (node (lf 1071985919098699946) (lf 8191102048734865047574) (lf 1071985919098699946) (lf 1071985919098699946)) (lf 918820090991050763)) (node (node (lf 1302683) (lf 1080958476085526572) (lf 1302683) (lf 1302683)) (node (lf 129207314784459) (lf 9371981937213971415130) (lf 129207314784459) (lf 129207314784459)) (lf 1859763) (lf 139646432870411))) (node (node (node (lf 10000375941) (lf 85767678656540) (lf 10000375941) (lf 10000375941)) (node (lf 129204227498147) (lf 105558753935412) (lf 129204227498147) (lf 129204227498147)) (node (lf 121510733373595) (lf 1103503964563554326) (lf 121510733373595) (lf 121510733373595)) (lf 3227943)) (node (node (lf 5435957257) (lf 981870488727535644) (lf 5435957257) (lf 5435957257)) (node (lf 1466419) (lf 1026920777310175286) (lf 1466419) (lf 1466419)) (node (lf 7449927751) (lf 1103503968053215306) (lf 7449927751) (lf 7449927751)) (lf 3490145)) (node (node (lf 10404368998033204142090) (lf 1035940071326973992) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 13624713411) (lf 1053954471044661324) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574767) (lf 909828290805055524) (lf 69826572574767) (lf 69826572574767)) (lf 112155286634507)) (node (node (lf 106113677893777) (lf 8486367059599694495788) (lf 106113677893777) (lf 106113677893777)) (node (lf 121510062301387) (lf 1035953266674679908) (lf 121510062301387) (lf 121510062301387)) (lf 17114783927) (lf 1053947873035026443))) (node (node (node (lf 9740061023700435124228) (lf 8486276978811053899804) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 97318390292645) (lf 1080976068271767604) (lf 97318390292645) (lf 97318390292645)) (node (lf 69825498701915) (lf 1103489671583268896) (lf 69825498701915) (lf 69825498701915)) (lf 3359031)) (node (node (lf 1543675923) (lf 1080949680529866780) (lf 1543675923) (lf 1543675923)) (node (lf 12416639127) (lf 9371999931821271629878) (lf 12416639127) (lf 12416639127)) (node (lf 1108012517094375590) (lf 8191246156226359771144) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3285391)) (node (node (lf 2214830107) (lf 1026940568519524392) (lf 2214830107) (lf 2214830107)) (node (lf 125907840311491) (lf 1144039658134208596) (lf 125907840311491) (lf 125907840311491)) (node (lf 1080995317913796782) (lf 1071965575314260038) (lf 1080995317913796782) (lf 1080995317913796782)) (lf 94563637493771)) (node (node (lf 8338730055520019054755) (lf 94564443127852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 8707854109071898083468) (lf 1103458883646619656) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 140204243271902) (lf 9060679764)))) (node (node (node (node (lf 286739) (lf 126452897726560) (lf 286739) (lf 286739)) (node (lf 88858040197222780681601030) (lf 9371927868729675431980) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 131955422757008) (lf 1103473177566429196) (lf 131955422757008) (lf 131955422757008)) (lf 3326221)) (node (node (lf 112711552868493) (lf 8855256896282189807644) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 119853210615860) (lf 16040468655) (lf 16040468655)) (node (lf 1859683) (lf 1103512761730449446) (lf 1859683) (lf 1859683)) (lf 3490125)) (node (node (lf 85771907383428) (lf 5771788328) (lf 85771907383428) (lf 85771907383428)) (node (lf 368669) (lf 1035933474257289280) (lf 368669) (lf 368669)) (node (lf 1630363545429098538) (lf 828753600296828940) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3408255)) (node (node (lf 1302559) (lf 1144046255204073512) (lf 1302559) (lf 1302559)) (node (lf 1712325) (lf 1144040757645852758) (lf 1712325) (lf 1712325)) (lf 974931) (lf 9060483124))) (node (node (node (lf 872488965) (lf 1144040757645852683) (lf 872488965) (lf 872488965)) (node (lf 2751782921) (lf 1144008871808794668) (lf 2751782921) (lf 2751782921)) (node (lf 65426780905495) (lf 1103489670777962516) (lf 65426780905495) (lf 65426780905495)) (lf 3162395)) (node (node (lf 1433745) (lf 981870486714220572) (lf 1433745) (lf 1433745)) (node (lf 132503030849709) (lf 1144039658134208564) (lf 132503030849709) (lf 132503030849709)) (node (lf 6778806341) (lf 134703463465030) (lf 6778806341) (lf 6778806341)) (lf 3391835)) (node (node (lf 1319061) (lf 918839882200645672) (lf 1319061) (lf 1319061)) (node (lf 1144019870683611294) (lf 1035933475465379904) (lf 1144019870683611294) (lf 1144019870683611294)) (node (lf 15906726061) (lf 8191102050933888303130) (lf 15906726061) (lf 15906726061)) (lf 1026906483658555403)) (node (node (lf 1826975) (lf 7527091331768779194412) (lf 1826975) (lf 1826975)) (node (lf 128657491853515) (lf 9372026973210245202010) (lf 128657491853515) (lf 128657491853515)) (lf 2023543) (lf 100064618807350))) (node (node (node (lf 13221666949) (lf 1035913683047612444) (lf 13221666949) (lf 13221666949)) (node (lf 15771984035) (lf 1026926274868150324) (lf 15771984035) (lf 15771984035)) (node (lf 120410684874907) (lf 1103475377529241626) (lf 120410684874907) (lf 120410684874907)) (lf 3162411)) (node (node (lf 9731940489) (lf 85769960816668) (lf 9731940489) (lf 9731940489)) (node (lf 1499315) (lf 100063611895862) (lf 1499315) (lf 1499315)) (node (lf 56631493189671) (lf 7674476113383164837896) (lf 56631493189671) (lf 56631493189671)) (lf 3424613)) (node (node (lf 120407194837147) (lf 6443139112) (lf 120407194837147) (lf 120407194837147)) (node (lf 14161600707) (lf 6443155540) (lf 14161600707) (lf 14161600707)) (node (lf 110621361578709332567638062) (lf 828759099599880230) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (lf 126452897726504)) (node (node (lf 2885984291) (lf 9371810775139363586092) (lf 2885984291) (lf 2885984291)) (node (lf 112713566560397) (lf 1080989262948466788) (lf 112713566560397) (lf 112713566560397)) (lf 2007261) (lf 1144019867529101376))) (node (node (node (lf 1188972292932182022) (lf 9371720694350722990108) (lf 1188972292932182022) (lf 1188972292932182022)) (node (lf 97318390243469) (lf 119852807913524) (lf 97318390243469) (lf 97318390243469)) (node (lf 69825364451415) (lf 1103473179177041956) (lf 69825364451415) (lf 69825364451415)) (lf 3195205)) (node (node (lf 10403094675) (lf 819749693805658152) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 918839882871832640) (lf 12282290327) (lf 12282290327)) (node (lf 8121016421) (lf 6051198665889813790732) (lf 8121016421) (lf 8121016421)) (lf 3482023)) (node (node (lf 2214830101) (lf 1144034160575987752) (lf 2214830101) (lf 2214830101)) (node (lf 1026932878448541828) (lf 139646433427540) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1974385) (lf 1035922479140667403)) (node (node (lf 55528894308389) (lf 94566053740588) (lf 55528894308389) (lf 55528894308389)) (node (lf 7449747535) (lf 1103469878763061256) (lf 7449747535) (lf 7449747535)) (lf 3252619) (lf 9060483158)))) (node (node (node (node (lf 1106053) (lf 9060679776) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 94566053838892) (lf 127005875298467) (lf 127005875298467)) (node (lf 6107619411) (lf 1103489670241091596) (lf 6107619411) (lf 6107619411)) (lf 3260687)) (node (node (lf 774704907479523460) (lf 864776896133988380) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1433767) (lf 119854821228596) (lf 1433767) (lf 1433767)) (node (lf 6913024035) (lf 1103490771766001706) (lf 6913024035) (lf 6913024035)) (lf 3260753)) (node (node (lf 10256777031044682629126) (lf 126450682724392) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 2089153) (lf 8412697187890150195264) (lf 2089153) (lf 2089153)) (node (lf 131407411962059) (lf 8191075026037589147668) (lf 131407411962059) (lf 131407411962059)) (lf 9060679691)) (node (node (lf 2080595991) (lf 918828887084269612) (lf 2080595991) (lf 2080595991)) (node (lf 114362498449544) (lf 1035947767908532314) (lf 114362498449544) (lf 114362498449544)) (lf 2023669) (lf 126450682724363))) (node (node (node (lf 1409392645) (lf 131949449314315) (lf 1409392645) (lf 1409392645)) (node (lf 3288670217) (lf 100061329932340) (lf 3288670217) (lf 3288670217)) (node (lf 52232909840411) (lf 1103503964429336596) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 95668115996806) (lf 85769960718364) (lf 95668115996806) (lf 95668115996806)) (node (lf 132503030833297) (lf 1080992560946430004) (lf 132503030833297) (lf 132503030833297)) (node (lf 130307497435301) (lf 134706147819630) (lf 130307497435301) (lf 130307497435301)) (lf 3244383)) (node (node (lf 12416458889) (lf 105559559241768) (lf 12416458889) (lf 12416458889)) (node (lf 12953460897) (lf 1035940071327039564) (lf 12953460897) (lf 12953460897)) (node (lf 15906676941) (lf 828753601639006240) (lf 15906676941) (lf 15906676941)) (lf 85770967646236)) (node (node (lf 10625612834976808796176) (lf 819749698234925100) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 44535388921925) (lf 125352379449440) (lf 44535388921925) (lf 44535388921925)) (lf 8121147447) (lf 105562176651328))) (node (node (node (lf 188423) (lf 774704901304713244) (lf 188423) (lf 188423)) (node (lf 26941055131661) (lf 105561169854516) (lf 26941055131661) (lf 26941055131661)) (node (lf 990912328639266970) (lf 1103492969715548186) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522861)) (node (node (lf 10805715081) (lf 1026906485001322524) (lf 10805715081) (lf 10805715081)) (node (lf 1466515) (lf 1026920777310273590) (lf 1466515) (lf 1466515)) (node (lf 127008828350631) (lf 6493992579054663139336) (lf 127008828350631) (lf 127008828350631)) (lf 3359083)) (node (node (lf 10671579283) (lf 8053751848) (lf 10671579283) (lf 10671579283)) (node (lf 1613893) (lf 8053768276) (lf 1613893) (lf 1613893)) (node (lf 140203907735787) (lf 936849888703545382) (lf 140203907735787) (lf 140203907735787)) (lf 94561490010119)) (node (node (lf 11476967587) (lf 8412634126500250615852) (lf 11476967587) (lf 11476967587)) (node (lf 121510062301325) (lf 1053968764695822438) (lf 121510062301325) (lf 121510062301325)) (lf 1720444884563640414) (lf 1053954470104891403))) (node (node (node (lf 352267) (lf 85767544537116) (lf 352267) (lf 352267)) (node (lf 1062944631225090188) (lf 128649974677556) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 105785658223678075989245982) (lf 1103489671851704356) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3227975)) (node (node (lf 12013723795) (lf 94563771711528) (lf 12013723795) (lf 12013723795)) (node (lf 12953526455) (lf 918839885153534016) (lf 12953526455) (lf 12953526455)) (node (lf 8121016361) (lf 828743704692031500) (lf 8121016361) (lf 8121016361)) (lf 3506547)) (node (node (lf 88521223397517) (lf 8053850152) (lf 88521223397517) (lf 88521223397517)) (node (lf 12027736546106338197510) (lf 1080983764853276758) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 7583965233) (lf 94566053412875)) (node (node (lf 125905692565667) (lf 1026915279752052780) (lf 125905692565667) (lf 125905692565667)) (node (lf 6375989319) (lf 1103478674856214536) (lf 6375989319) (lf 6375989319)) (lf 3514795) (lf 128651921014870)))) (node (node (node (node (lf 1204359) (lf 1053967664244621323) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 1026915281094344748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 119860928987282) (lf 1103503963892465676) (lf 119860928987282) (lf 119860928987282)) (lf 3227925)) (node (node (lf 253969) (lf 8486367050803601473564) (lf 253969) (lf 253969)) (node (lf 26941189365801) (lf 128649974775860) (lf 26941189365801) (lf 26941189365801)) (node (lf 15772459235) (lf 134702523875376) (lf 15772459235) (lf 15772459235)) (lf 3391829)) (node (node (lf 12282224791) (lf 139646432870440) (lf 12282224791) (lf 12282224791)) (node (lf 17114341535) (lf 1026926274868412480) (lf 17114341535) (lf 17114341535)) (node (lf 1071986469458690250) (lf 999900282278887444) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 85770967089180)) (node (node (lf 10805829783) (lf 94564442865708) (lf 10805829783) (lf 10805829783)) (node (lf 99740291179273090748661770) (lf 1026940569861783642) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2023651) (lf 9060679732))) (node (node (node (lf 4630683653) (lf 85765396955164) (lf 4630683653) (lf 4630683653)) (node (lf 10994736874783047434250) (lf 1080963973643681844) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1558295504352788506) (lf 1103475377260806166) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3195173)) (node (node (lf 3288473613) (lf 1080949679992782876) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026328720) (lf 1144046255204073524) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 9003074083391570215076) (lf 1103496271203270726) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3375457)) (node (node (lf 828750302433935496) (lf 105561169854504) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 5033730115) (lf 112158239883340) (lf 5033730115) (lf 5033730115)) (node (lf 62129856929895) (lf 999900283084193824) (lf 62129856929895) (lf 62129856929895)) (lf 94560953106443)) (node (node (lf 106113677910173) (lf 864785692227010604) (lf 106113677910173) (lf 106113677910173)) (node (lf 1495239061920104516) (lf 128650914381920) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 7986798679) (lf 1026926277217255488))) (node (node (node (lf 1237127) (lf 774704903452196892) (lf 1237127) (lf 1237127)) (node (lf 26941055082509) (lf 112156629106740) (lf 26941055082509) (lf 26941055082509)) (node (lf 14832738461) (lf 1103473178908606496) (lf 14832738461) (lf 14832738461)) (lf 3309873)) (node (node (lf 14027071633) (lf 1035913684256079900) (lf 14027071633) (lf 14027071633)) (node (lf 1396180759362289702) (lf 8855473083357955145782) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 135805189808295) (lf 7305658325498614562824) (lf 135805189808295) (lf 135805189808295)) (lf 3506539)) (node (node (lf 981871590655615122) (lf 126450683002920) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 46734412128261) (lf 126450683084884) (lf 46734412128261) (lf 46734412128261)) (node (lf 140203907735727) (lf 8781650069469870669862) (lf 140203907735727) (lf 140203907735727)) (lf 864785690750451723)) (node (node (lf 12013854883) (lf 918828890037256236) (lf 12013854883) (lf 12013854883)) (node (lf 8117504253868195217548) (lf 1080992561483350122) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 140204310388959) (lf 125351037141003))) (node (node (node (lf 80999653353768227677749252) (lf 1026906483658752028) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288719399) (lf 119852807929908) (lf 3288719399) (lf 3288719399)) (node (lf 139652943790238) (lf 1103503965503078436) (lf 139652943790238) (lf 139652943790238)) (lf 3162443)) (node (node (lf 7748434236364146507923) (lf 1035922479140667432) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1400987) (lf 1026926274868314176) (lf 1400987) (lf 1400987)) (node (lf 8121098281) (lf 7674512144379207122956) (lf 8121098281) (lf 8121098281)) (lf 3424633)) (node (node (lf 88521223348365) (lf 125352379449384) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503777987) (lf 126450683084886) (lf 15503777987) (lf 15503777987)) (lf 132507191877809) (lf 105557411659787)) (node (node (lf 1026915284114751620) (lf 94566053756972) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 62128917192781) (lf 1103496267042521096) (lf 62128917192781) (lf 62128917192781)) (lf 3227913) (lf 1026940568519524363))))))
set_option maxRecDepth 524288 in
private def p27692 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x392a383c27f1c4917ae02d85ea8e0b064c6fa4701818e1002325c3ed0c951be603c8e288def01cc70a46f58326397a378c0631c991bbe0c98e2a8dd70fac71846e980e638da033c05500cd01b602a806c80d30154034406f80aa01ba0a1c0750285083e02c820e810701cc041423d80ee08f20a2c0750289052603a814886f3016c1bc437780b60dda03fc07300fd0e7e03c839e86eb016c1ba437d80b60df21bdc05b06f5051e03a814684270164109421180b2084210ac0590429045e02b81168233015c08c411580ae04521cec079073902060398080810b01cc04246e787fe0efa11fc077047d0e8603c83a08dc71c0437a46cf8e021b3a344c7090d11195638486548c3f1be430f46c98e0a388a2f4c7050bd119fe38286e28cdb1c1433f46578cda195a363c6c90d8d1ad636486b48d4b1b24352468f8d921a3a36ec6ef0db91a36377868c8be31c342f846d78e1a1b5a335c66b0dd51b5633586d48d7b19ac35e469b8cd61a6a35dc6bb0dd11b4e35d86d28c831aec32046b98dce1ae231dc6e70c7517b638385ec8cdf1c1c337463f8e0e18fa2cac6f70b2917c63788594802b17c400a45ed8bda00522f4c5e9002939ae06180551cd5377602c8ddc9be303ac02b8df09cd306447344e0980c2382225dc5ad097535e60308d788437018410d422380c2088a10fc061043d0876030821c84430184110412180be048225cc5ad097113062d684c0897b16b425e44bf8b5a12fa6b6c0611ad939be14d80b69cdb18e40db4e6b9c2e019a734c07501d2058c0a14e67895200aa732c5370ba50e0603183809cc714bc13a46858cd61a12730c40707b918be382862e9cbf039c08a4e5d89622df272dc02706dd39660d48e4c9caf05bc0dc4e55833e02da729c02906dd39460ea82009c9f047407f4617852a15b2054c6170151393607080b68c431b9c3104e4b8aea100a724c0b701a603740c64e478ce617ea6eec2831bb939160708e409c8719d4340c7070d01390614480b68c230154035c0a90c221c142fd806b000a081271fc2b7016d38f602a8e3c9bf302a46fc81169c7b01a400383749c77018414580b69c7312b40ff4e37805e020a71ac5ff0ca538ce1f4805506820dda718c05506ed389606283f709963892717c691080538b6069858a8c37186c0544e2b80aa045a714c50b074136162428d849c4f17fc34a4e25846e17be02a85ee9c4718440544205840a0842379c7090de61652710c055044e00cc0334dfb8bfe19726f4c055006a01a2325c4850809003e02a8dfb0d76192c107800f000a37a26fdc0550c0618ac6fd4ded802a02a46f685ec9c3f0a3c2b646718df219c270ec1d704e919f6335867c9c3701241358e1983ae07ea309c6130151361605484051b0a184270bcdf7036d18d60ea86349c0301347004e1580aa02ec03f80691c2717fc3054e11882e119421d4e0f88ca2ee26e9c0611ba5383620a8422847701dc11d4e0b8d3619ac30742bb81a609bc15d467781a609bc33b4e098516086a2fbc5f70d49374e1458dd29b3f367c2444e078e1e1abe38486ae9c0b12246cf85ca8dff1c0437f46198c3202a2355c6ab0d921c5234fc7090d3d380e2dd846b0bb51c2e386870b1b8d38060ea81fa8ca308f40548ded0ca1193e382864e9bfb0cc415546478df2191a6fbc6390bff1be42ff46098e0e18226eccdd9055119de02480968c871c1c32845f580b237f22f5c6430c9617ac2fa85fb0cf637da30ac615015117be05486110c2a17ac2f785fb0cee37de6fb806a9bff1be433b4dfd83a208426fdc067000604522f9c5f30151189e37c86269bf3189c37c86148be717cc30b465f8bea197a6fbc00706ed188e38286229beb015c01980c31be7019c6ebc0a91bae17ea31ac29700c20b9410d46298dce18d22f9c5f30c5204526f2cde50c8537c60cb81149bdf1c1432146318e0e18c2339c7050ce537b638386129bd702b415d4de9822a019c6f3c6231bcb1c142fd461d8e0e18726f1c5f50c95378638786d98e121b626efc0cb036d081632580a90bea18620fec1fd003608126eec1d1041d376e1538dd9815219646ebc7050c21375603082971ba7075410d4dd180c20a5c0ea821c9b9f007401481fa9b9b0ff41ee41df83be07842d54da788be369a6e5c6a50b9617de2fb87028bf317e43854dc9811a0f9a6e3c5b10bb5199638486648bf317e437d85ca9b8b16c42e54dc383b600aa6e0c6a1084936fe2de85da8ccf1c343334dbd890e1a7c38486c09b7727146dcc305134136de1fe85829b6b0c344324db3882a10926d8c45b0ba536be164820b05bd1bd637a85948d431c043504dad8d3a1ab638686ac9b571ab438686fa9b53165435887010de91a9e38686a685630ae415880b69b4f071c04681889b4b0a441284da38a5a116c1d383dc9b43121c6cfc6ff0e021b0a6cec4130845366e0ec81d70605366618181d71b2f0a4c1284d95869a0eaa6c9c34d0765364615486430e0a19626c7c6e70c51076e0ec81db0b5536362c1858b1b170a3c05b4d89834611f26c3c4010ce6361638286909b070a3c2b54d81868e0f141d54d7f8a76166c6bec45f0ba51b3638486cc9af70e6c21f4d7989ba35b26bbc5d90df635d6386870a9ae703f40af4d718b4a168427384e10532086a6b7c5b70b9535b60ee8291044535ae23284170871) (q (ReplayFast.packedGroup 6 0xd542d54fa5889a36527d1c04f06dd3e8628b8f9f86aa0eb27cec6dd0d653e6e2ad8f998b8a179a7cac1a11e75163e2338f950b22163c7cbc50d1bc2175a7cac4670b1a3e2a7c9c591084212ca7c8c189030e011c04d4f8f893a12e27c6c68f0da13e2e23384389f1314fc24a850c9f0f14ec04a82749f0b0d941b5802a9cb7006472d4f83809602727c0c66505b53a9e75380669eff0d747bec5950d4a108a7bdc45f07c53de62aa85849eef0fd42a886bb0c313dd61cd84389ee73ae413b4ec787e23b1a7b8c6a50e0635ba7b7c46708753db601780691c261ba27b5c6e30e213da62ab85869ecf0a440ee821c9ec30a2c7b04f658096026a7b1cd6b08ca1abc36084889ec3075410e4f5f890202b42074e4387e20d041be8e4307413d761fa834109a20df27adc0eb1bf13d6603c83f30d913d5e2dc85d89eab03747a9c1a1016d3d4606e8f4f834602da71cc2531c713d3620a843a9e97124c2594eb19d620dd27a4ce0708753d1e06f80d119fd3b0e1f58ec306f53d1601783b901013d0e21b839c9e83065c07581429e7f389c2014f3d9c2601fa2a7c50b0a9d3cee14980b69e730a5c10d4f3781ce03ac67543d987b2026c29a840e9e6b17b42fe4df980ae37e2799c5c90b553cc605785e50ad13cbe159853b1e5b023c13a4f2b84fa073c12a823c9e530fe426383769e4f15d415541a5834a03d4090458d8d6a1c5435986dd0a8214342c685d69e4b0bf474642c581a6026a15ec2c5015e0af2791c45f012a063278fcf1f1e433c8448e84fb15593c8627f84f912293c7e55e891b09fa2aaa78ec3b7090d3c666ba85d69e27104c2124ee588263b92786c46b1e0f380c2448ef58d8e1c52772ce03084a1a84388482f8a821762416c4b906ae108a398c731105920a6149832e904f14a42e9481d81aa103a408c5390ba52006298858a8feb14bc2e9475188ce1222398c7310ea220723f0c35d07851f5620987978d3e108a398c73110211dbe2d685d28e633c4c37e86d90d121f843cb87310faa0d5c413807900e60f0425c848f1e191cc63cb835700f23c4c37e86af00ea1fd43f08ed71002209c38186c708b63b943b78731012a3bd23cbc0791e261bf435780750fc23b5c40088270df635d436c869f0f2e20bc03b84230822164441487d51e323c1a78dc15503153c6622d85b1093e0e9c2288f190a3d3c4629e85d690533c4c37e868900f201cc1e148278f2e20bc03c80770a6e14c429587d51052209c7748f111df53c6629e84630bad3c5e36e85128ea313f43a84f0f84920c0a3fac7f510213bee2a085109b4716742e947f58fc2040477d81011b461f843fa8f0f100201e40398077090e118c78986fd0d121a7c36c84250b220f0428987d5104e3c5622d83a708a13c4e3cb8dc5105d3c4636b86868feb1e5c4178411084a1fd434f846b1e171b042434da39b461f82782c4670879368e1fe810100f201dc78788011e0a1b0434f86d9084a10a42c883571b453c167858f049e1f01d403c8ed71b8310546e086b09b473c343ea8da31e0d3c2e2428797105e16c478585ca9e1b0d5c03c807707fe0d744148513103a14c474888269e171e5c4178f098b621bec6ba85da9e0f144c4134f0589121e5c417846b0fe93c0e37e85ca9e03116c732c5ad1cc93bfe22e8efd82aa114a77dc6c10d861a7c37f84250b1e172a77cc4a3094200aa77bc425084604041ab8ef5831a0f9c0d883fd09193bce03c80770a2138fe1578e3e9de3157c05b4eef8dfe35ba776c2490a411f1615a858a8f2f1e5c18287c48e631cc418687969dd7075c1284ee980f201cc7704ee780f201dc76c4ee586161e5a771c6ff0db51f1618b87c49dc30ffc1e04edf9c223b763588edb8dfe172a76cc4930a253b5e20a843e8cf7016433d8dff1bc6185400582109dab034405b4ed3803207ea768c45b08ad3b3e02580989d9b01341004ecb81be0722688c0c7017603146884ec9846e3b1e1a08ec586ee3b0e723806688970674225847c9d83068c75fc0df016d3af601b8057017a3aec37a86230c0d3aee0b6807e9d7316b41004eb7806a031411b80669d6b129428f4eb3806a0ddc758ce4700d13abe021809887cb14ec1f24ead815e39d425285689d5715c4263854c9d53030401d83bd010539f62958e7c9ccf12ac73344d389a613642d543518afe0b0a1a7c351069e16aa753cde504213a9637186b108713a8e20a84389d4311940dc4e9f839a38846f2820e9d3b0c2c0844e9b87da1b2274cc02f077a01a474bce1301013a5629685249d270ef42014e91893e12e2747c5290aae148a72ac05f1ca93a3619782cf06053a2e18a80b69c9b0a340d78e4c9d1306bc7374e878c760052742c56b0ad212942924e83867a0dd2740c1ab00be39ba73fc27f099215cc2a64e7d893e149273dc5290a4939e62f28e749cef0ef4040418381aa060c1eb80989b2309fc26485731b220842717c6c91c5d39d614d856a9ce7366c0fd4e7182c2043a72fc6bb0a9d1886310801484e30d141c0420384e2174a0edc1db0405392e19e83769c6f101c2c54e318bca0a6c1974e2b8c5e050a714c07f1bea182a1a5c5ff00dd06060c085d286930d2c1a485aa87b7012413883db013538960cc86c89c47019c70acde71be137d62ff80668e1b1b1c24346499bba19246c78df0840b01641024709819a) (ReplayFast.packedGroup 6 0x3b8c6b75057949e295c82ac4f914a905be526887314923b940b78f0ca0a722241848a5886db0db40fc84bea0a3101c1b48396a09f150c7ab504d833a02da825c30d060a226a68fc87d06122932459c30d11653476781869f0db2108c2c885129a2b347468a84851a3d41261c9813ea08f293c822c30910fd2256822830d060a2252822c8770612291a3bec8830612294a391c7230ef9406e14a8584a0331a947895015871213927fbc19d0391232e18688ca8e531ca418687848e470c34182872291430c1418688a09feb0a542b44fe194ae3ece27e89089dc73b8c289477d8e3e0c243be4fab818e3eca764c3f11d913dce2e68f729c7b031c71e4f5580e63eaa793c0cd1e4d3b0e0638ec29d570fe47554d91845a364277ec3ef0e113ba62979014807300e47fa458f8a82163a773c1991f510f6606a83d89cef030473b4ecb851a3d5275dc1a309013a6601b8eba9c6314cc71b4d3181823a62325c0cb0c951be61fa86f88def00bc37b475d88ba1d7241ac3e9203520360d49018900706a480247e5806e3fda3f1c45f1fc11bd60d78e308dd3068c765465780ae1bd2245c0bb0dd1060e0238182887b195c21e848b0a5214bc3a347c7875e0eb41a98efc8ee713442f5476b9dae1d9a3aec15508a91d0e00e83ac8e7f174436bc1550d8b114c2d48302891710f424586568a2b0a5405b448b8616122c36b807900e614543b985310eda3b9c36f868f0f8d145636b807900e614e429a88211dce1b7c34783c306ba1f92245c8310a6a1dc221ec6570dae174403a807900ee1cfc28a84630eba1f8c21e88030ed61a34362830b101a1dc40aa874307fe122c0d8818904da022c04883d91a611fe61ff84868ed71cfc3b586d68fc71cfc36b86b30d1a1dae77487428ebb145432b852f0ed6118c18587e30d0e35d4188875d062e36fc3bd47e38e7e1e6c29786d700f201cc3e3c3c306ba1d9a28ac6570a2a1dae3b5852f0ebf0c14185875e8ed71cfc18287c68a2b195c39f86d70e863ba434586870d4235d435690450ed6145418b90468a2b17440aa845308aa16a418b83030a2a1fe470188348ed7174403a80790a5e1dac3f1835d1dae200c0aa84530822108a823c30b00ea01e43bd8f050ed1411639f880d861a0c2c399852f0e391ef618687bc8fa70c3439947bd86161c723cdc76b0eda14ac3b8476b8a7214bc40f4743902614bc185876a8e7f1b5c39f830b0f3614e43a1807900ee3b9c77d88228e871b5c185873f0f3614e436f868f1dd21d0a3cdc07900ee1dec77d86df0d1e1d36774876a8e7f0c14185873f0a720c5c3af473f860a1b5c03c80770e7e144c36f868f1dd20c5c3de4743901a13ec3a6473f89260c5c3e046e183aa086a36bc6d70a7214dc39f46d78dae1f4c29d830b0ed91b5e36b86e10e8614cc3a3c30b0ee51d0e370873f86161d8a370c5350a761f6236bc30b0dae14ec27d87468daf13ec39f46578dc21e7432b86d70f0614ec3a146d7a08e41143c986e10f3a195c03c807307821a1c36b8ee70f3614bc3a150478cae1b842bb879ca08b1b843ce86570a721d0e3ad82a30e85410e76e8d6a8dc301e403985290a6614c43cd87830f263b9c36f868f07860d743c3465780e601dc820879d0a6a14a4298875b0f361e4c77386e10cae09940f68742a0831d0c27f87a0a07f0a2c110503d804a0064100503b83aa087a81cc3ab1cf940de77185ca9d8b3b1410950358b4e139a819c49f0a5612ea818c0c50bd5379e6f38068a05f0a5428d85668bd73b142f5447f835e179423f502d809a043a815c35d1e9540a6186830f1351409e2df85b50b762f72812c5c9093a1382811c0d90585408618182671b31407e0828ee49c5300bc714501d80ba033c7374eaf819e3aba0ffc1d703fd406e19f83b7073936960ee8da49c5302ec7145019889a11fa80bd0172032215c0f78864a03307ac0f6887ea02f20f442681f1107d0bce27284e105e6048280ac24904e5025e0258096a02701d407581971bd93ed62688fb4a023117c0c6500f82ee0262806c4150f2d402e2fc85d6a01306ec18481b8a00f10d423e5005889a057a3a4c1fb097d1c663a48719020a1d02801c19b200310b408b4fff860e0aa27fec309054d3fee22d83e29ff3018c00b80211d7231e27fbc16d017a02027fac25f01053fce2da85ca9fe317dc2114fef8bf6019a396c30d0e593fb60e882048beb0a0c2fa4e9f844e3a7a7f5c5350ba5002633c8dff1b1e185400481169fd3082c3a94fe78baa1202274c49d09751396274859f09c93f962d885d69fc70e9c28f4fe18a7602541f34fcb8b8a3f2a7efc34107393d6e0cb8f5a9fbb14cc29483ac9d8b004c0028ec49fb706c409f4fd9876a0dba7ebc531097119be01a806906c619bc2fe420d9c4217ec10686c89d670cf47594fd5860a1e126fdcdfb05513f4e3dc83050f113c6678c86be9fa31c342ed4fcf8bae1c3638687149f9b11740aa81869f97018c030855b09d13f263a28fc7860a1d021a8c0b301560d427e2c45d0ba53f0e11582271a893f0603180611f7f12742734fbd804208026d8c53b1b6138f630086791c793eee28d851d09c13ee613f82048bd717ac1084fb7839a3ed614382109f6710046facdf50d293ec605785e50ad93ebe1e78fad868e0eaa7d5c281017e18520efc1df04353ea621b81489f4f))) (q (q (ReplayFast.packedGroup 6 0xc3446b88d90b6214420b9c843056a08e41cc8d1d02e629dc53e8ed90dba1c4c1888a35206f14f42c24a35a13e28d27abc2b504823d5a0b9c899117240dc4418abb14ca2ae41ae85b107323c0c344869f02e540de15a823907323b6436d86df0d9e1a3c81b904786ba40ac1e181e900f609e281bc2b504821e047abc58b081a3a2a68ec8431a3a2ab2746c6dd0e263d5a68ecaaf15520ad411c85b1073214462c2853d206e144230bc6170b09210e45c88431f363474182830d113a227c27788a49a3b22cc823889389de2ea2421c8b9112a347411c889911720e643be8305061a22744498ed90db61b3c81581ef108538be1ae8d9c9a3b0e6444c88b90472225468e8a45149e21cc529835d1db21b6c36f86a10d1e05ce214817307853476459877d20a60c242d8887510fe0d7468e4d7f955213f448c4d1f869a0eb245cc45d11430554831489988b606cc36b86c58d8a228444c83cd219122860d986c50406428c44c83d1078e09d413b82af207a228445c81a70766366c83948b982be3a32450c3291afd22660d986c5040622540d988b90d8a0ca410183991132228268bc41508262dca44cc3051132412a450c6c511720ca40d9820307320c8c68f816f1a2e22cc45083091c5e21c245cc1b311723ef66d1830291731b1485f4899861a22e44528be1113105be0b78a5884070ad4139827507a2080c1d9859d004e3cb618181a702bd1b1622d876f0d8935fe71f8fbd1afd1b160d9845b0d8a3cb40ad87231c7e35fc13a83cb1f7b0a6c2c34f2d88b6174c15a8f2f0b3609cc13a84530126056c1898fbd016d35fe71f8f2d016d06ce6bf909d036535fe6bf81b3836616b483283c70ba5341e03a80730e623d9c2688d06a0cb43041e69065036643261d98355097143060d9906507660d541a390c0a18f02b485f50c588de10e2861c8c91165430625f826b07cd42fe0af8027076542f62358b72a17716c476d4f0b8d5e3c2a85cc30509f22c5a85bc305162d42d61828b18a1670c1459550b1860a2ca2857cbad09f625b2856c2c905b542ae20480b6a1530c5c1828b30a14f0c1457f50a5a06e144a851c023076542861828b1a96d72dac55e509f8b7a176284ec241012a117c1d98023068e1f8c17f818901be426e0de80b6a133090484a4f17955a2b0478b8aa2a12f13f44885095812a117c1d98023068e1f8c20580b7029a06840c4509383860622847c14d0311423622f876e9def105422f907d0d621abc35086c11ded421683e84670d6a1c542eb507f8d4a1b4282bc5c509d53bbe537908514ed37062d990371f112f862d88edd20f92ea6440830914a12286450887a96d7423c55148e986d23e3a470c357097123361ab8f8e91970d1c25c48af8b2610920b5c4150db61b7c35086b502d506ce0d9906507323bbc45748c9861a0c1445248b3910e0c2452b48b196d64172457c23920ae22cc464830d115e22c2464c8cb061a233c46484f91199232e465830d11c223a42c784f911b123a627c88c291c3231c2c788ea91970c34474907f11a922ce45988cb11c20c3447184f911a523865f08ba911c2370483e5057a0ae42345379085a10a29f2846d08d1536424655184f915414236846908f09f22a442c78aae82d73b5c0b58424a11f2a5c2c78ac0a11b2a5455f8aab1e2f3c5c83e505795722aa427c8ab69ddf0c5c44a9057211e0c9418b83991dde179c2d7830d060a222c44b8899113a0b2420984930b2a1ad46b5904a9ddf0ca42f083b3211a0d4c1aa8347011e3bbc2e7840907cd415e18b90570612221444384f910fd423e18b877ca11b0ecc0118f3aa11722e48295089860a2c0a843c5b90a86175a842ca790b1e29c283fc4930a260c3436f907f1189420e07082c291430c24525477d91421df2840c30d21012dae186830511452386470810516d54206182889891730c3418288a6915f22bc45c858f11692d36233846b169941fe35a907d882a3e2a6d6c4151b5a3b5a7b1cd751c0536b66d6842296ff11bc5bf4d17953222247b18a8c9a2b014410041b3a0ca41b41cc83b300460d541a381b3056e099c71f84bf1a2a0ca419188a1060a345a68ac3b3004e0074087802304720e6419483231f2a3452838c30d113906ce83283b3068e0d5425c824520ca0ecc00e820103653bbe17d85aa83670e64832906d0766008c013801d021e09e41e58241011e06cc05b4d179a2e0b24186888a9a2b1df468a907d061221ec443888910e221dc717c4151ade36ac7c54d17a09622541868899114a229c44e84150b62124c6d48f8a9a2b292c4398a4d14b241c4233816702d6345a0d9c279011e3e5411c832906460be468a81b29a7f033471741b39fc241f40d9830920ee221a0d9ca91155e06cc43f4d159a2a22520d9c1b308ce34fa68ac8a1060a412c68a84930a260c3436d88a51dde222a68ac89d020a345283ec30910f93f867f08a4ea0f7227427e8842a0f321fc83bc4fd107d41d617c813e9ec706cc7b15073803a0802838ca471496293c76b8f1789263c5c359506d84820ad41d98023068e41b483883c70b1541c61f3906f88163a2a836c08f1d1541ae6e58428a0d30acc13c4d7f88b605546bf84529e133c242e55067892a17c2832c2ff08b6418e22990618b36174a82fc5f91c054176442830914a9416e77d854120b31b7438985d89dc7) (ReplayFast.packedGroup 6 0x1acc36e87129dc72a6485183991dae05046d38303062a3cea554c35d15521a8c2114a3590e605bc51a4db58616273251ac39911ca28d453083050616270c5f089cc94c30c1418589c0946b27147f089c717c2273e18389a8938f0c1c4cf49c594960c1c4ce48e59132236e182830b139d22664d5830714b121d684c8f8683671b140d98f8690e705bc1d7816f0d8a06cc7c382af212921761828b2090b72a6c421c4fd122505ae421816b11c92166356907c908705840b786c5075d05ae186816a8e87283483e8a168d9b165c2cc84e082d705840b78399075e1b14366849302d61c4e286853d1f4d05ae187816b13391b4616383028d9b05840b783af0d8a0c3c4d0861786aa0eca0b7c6cd02de14cc38986170da214d482946df885a3402368c30d0d9b05bc29a85330e26185c4cc830f10ed185e0b785330a621b447cd87130c2e1d0c18688d311c613bc46d461782de1b4418b86df0c2e0c2c29a86cd060a2732366cf9b0a6a1b3418284ef138d1b362988535060a271230bc3170a663e6c29885350732185c366873f860e295a366c8430d9a0c1c13188731db208e439f4843860e293a36fc16f0da20c3429a8a608da305bc29985350e261b44771853511c91b46421830b108605bc29a85330e2621d442e889910de05bc29a886d02de14d4182885b062221642de835d146a1b7c36886a508511b7e0b785350a621b7a51ac35d14692266186884290bb05bc29a85330e262174421487582de14d42998713108614c46da485d861a2172421c16f0a661c4c298839911321a3c43a835d04c63b6412e82591085098e1ae826290eb14cc187887491430c1c522489982de14d44d4816f0a6a14c444c475988d6175a389c5d10f8d1a3e187887e8c2f26844d184f111d905be347845b0ede1a3c389816f0eb2116c4508317208e3e6c30b4e1f9c3e162a36bc45b02aa1b5c22985a50b52366425f8293079e09440c4906500423e527b1c5a71b311c4e347845b0ede1c4a227c44f0b551c4e38987590d1e05bc22d88a11ec5405e4e6830b14ad3d8e43288869c6f289c42bc30b15711e461828aac8e370c1443f471390ae1c4c3ac868f08b605bc450845b06161c6c3c8885a91070c2c4e24857860a1c4e3ac868f08b61c4c45088828e3f0c1c52947138eb21a3c389845b1142116c38f88730f23174c2cd845302b60ac471b47138eb21a3c0b783990e260c1c4d59017133e1bec7b1899a8e271e4418389ab10ae1b5c4cd82391db21b743898e03133d1e4622d887f0f22055436b8293064641e605b9065811a424a3acc16f0d1e0c3422d830f0e92174c3ac859b08a6056c1588e30a02f35bc4c94fa7880e160a44dcaa50a922a72347c16f0d1e226c7d38317202e411a831c30b10b53e9e80b83171f1b215c18388729b6f0f0c7c684b29553124c34686dd077e22a42864a61862e1d223a1caa9156213bc55c46cd94c613bc530468f8d1e1b5c0b786cd1136414c43b46cd8d1e1b5c0b7889b1f4e36dc0b787430d99411e185830510b51b360b7868f0dae226c7d386cd1f4e2196185886c8d9b0c2c36b885d10ca21bc2d88f030d9a1b7a7d3c74320f2221a36bc45d0dad239618688e49f270d4c7d34355805200741aa48b9892a1524286474986121d22347c16f0d1e3e4c45c904693d70c2c4f548b99172414e185885ea0970c1418589bca08f21dc80bc45d0f8d3e4e186816f0d1e0c3c4cc468f82de1d0c11c8399113622e477188b90d1e347476c86db06161b3c42e86dfa02e40aa347c87510ae21fc1ae8ed904c71b6c36f86cf0d1e40ac13183c29dc7220c6dbc30b10d134761858864913705bc3a19029061a226a472c30f1349226e1878899934213f4476488b861627223bec30713491d2618789948e871d0c1d6802906ab0d541a3874882e7012404c416f82de226445c81731dc622520b7c8b902de0c5c3be88b902de0c5c1928f9b113623944528873113e222c24a85b30592172c37e86f30826225a472c89902e622e40b7889b1f36239418286178c2e221a44dc16f02e60c5c7cd88990612226c472c5ad0ba6111c18182d505ae0eb401188ac91370c3452b8a4f09de29420b7c16f113222e40b98ee311360c240b78899117205cc77188e482df05cc44c88b91dc605bc68e88a7114a16c42e586fb1aea36da7abc01d01313b8e15a827304ea012404c80d50b1536de70188969a3b347418288869a3b0c1444485b10b961bec6ba8e0310f105be45c8309061a05ba44dc89b14630c1443e48e5861a2932438c8e510e241e2472c309061a3ecc52748a98a7a36da438c30520f5210e8158f8d0785185e43f84ef110105ce45c8173062e1df48618f9b064a08e41cc8843115221c430b888090870c341928f9b04720e641848ba91462185e24a8ee282e705cc44c88430c2e099c7cf84ba915b3e1425c84c106aa07e401548a9915222ae182889e915312542d990a49087127425c8729868e0eb2288c41d02ba114a0b9c8b902e61ca47ab884282e71444421831702e60ad411c889911720e6445588a906ba22b447188e50b62172c37e869f085228d616c85cb0dfa1b3434f8f93084522b64218317061a05ca454c30d115122ae76c830d0db61b7c367868f208e1bfc4558dc511591446421831702e622e4288830d11a51446421831702e60ad411c88b90732)) (q (ReplayFast.packedGroup 6 0x14c445986b314461a347c784e906ae0dac1b283bf21a20ff46cd858b029a0ac200ac01506160c144f28a09138211a44d882c90b6e0c5c2e586fb1aea1bf45078499082627ca24cc69f0de6108c24a8357140e05bc4178a0a88d30c2c18283111381005683681610eca27541858305002a0c9423484990d623b6c2db831713591266182830b09320e6c18b8d6b137d1266182830b062e2722234c30506160c5c4dd40158616105446d83110a1227ac1cd8be10ef226e416485b71db6172c37e869f0de6108c212849909361dec358835f020600544fa84390c5211a40a149eb86162b9c5148edb0b961b0c37e89eb201927d6185841521de35ec51449eb88ce3c745f049d593aa0c5c4e146d184721b424eac41520f60c2c4ea8a190b623b741cd843908de27d24f4c53109d11d963b28317209521d629884c08ecb43f487489eb073621d42d884670b1e22cc18589ed13d21d94298816f09d20dac1b290d11f1a366a87ec30b13a11a8e34686a2a1f716dc87d4509882a0c2c4d789e113b60b242db8be108ce3b6c2e587110dfa175c28486f2a1f7372c7064da19b42172a87cc39b20f943de7b78ed714d60e6c55d50f5830e062c068809aa1df16c487750f3a1ce366425d4f338b5a127479948db91b60c2c18289c3111626ec4e090f187362f82877cedd1edf10547b75029938e40a2876d04b21c943ae1b38a7aa1d30c2c4f342df859216dc16f50e78b4e128c6cb50e593320c1c52350e38042079c12580b69cc305ac7304ae38b6216dc2d98ae295272aec2338a929e1706bc23e49979c22119478548a19142265a51bc5b70b6a28da870c99b060e292286fd0df1532119454650df88d6119c53f50dd951e2a0452f8a9f154a2a8484cc39b2131436e484830711d943664d3830714a9435e6cb81870316006c0e3809aa1ab2a3c52f8d7b153d434e27f84f715652dae55c8a9714d20e6c5b550d1a19e00ac0a88d96a19f0b5416b802a9587172c2db85b5158543361448250a19706a423e50a58a820ffc85250c98a6e12e2863c5411fc943161cd858f061628aa860c39b0b1d42fe1858a16a17b11947858d6aa14f11ac852c70d1fc9428e1858a0aa13b11ac5854f6389723d8c2604a158616285427f88fa8edf14c43b748e98a6e23a284cc41708de163421c49c386160c144e15097828210fa84ac4172189424e08090898362061a837c46b090d1b5e22e87c70a6e1b5a836c5ad0a6e35f2573c5b10b6e2b9a445c3051115418e23390bca053273c52b4f8d8282176c7038f049d1b07c40f789029d170c3446f4dc988de119c5c048739b2e168c275829710e5365e6cb8302960317442c14afd88de2df242ad029110d0ec61868864840713f442a41b389fa23ba0b7c5311f1d05ae0b581b314ee27ac0b581b314ee05bc1d8820321110d562988354921b152474688b890eb0c2c4f841b383660ec40b790a3062641bc299858b05723a2a362c3131d15080e29986c520da080a362c2b510e90d9e18589ee836705ac0b783670d8a2c1c0d9816b1f362c042778afe86cf05ac0b78399121a1b1457d8b0915fa119c1d7836711662c021b3c531093a12e41b383b28d8b0c14362490d82d61b144868305160e05ac498c4fd126124360b590a70d8b05bc362816b14f629cc0b584fd121922ce45c8de10e251c7e38f89a48c2f0b247bf41b38c2e06cc1d7489388262de230bc5310c2d05ae0b5816f0d8b14c41d886c50c2d1d2683187491f1905ae449816f02d60ec40d9831721460ecc1a38dc90abe22cc831c305061a418a68ec30d1a3922ce2998329016e102c4594dc9876600a484a489382d60c5c0b7816b0762424c2998f9b21460ecc1a390970abe0ca405b840b112622ce22f8dc89127224c459509782de0ecc014816b076206cc84ac5332146179c19383290b46165c05b82511afa431c18141b38a6605bc85181b3065238fa849cf9b07322a6c5568a91154e16cc8218a829b6b05f413b4ab18a6a160a0b5c16b02de14cc1d74a51860a270250dc30b143528d65288307134521ce10d84ea82d705ac0b7887314692aa655884f7123128d61cc8db51e2228d48498aa9177d424e83d908d8b6241f423386b50d5e1c5436088a98bae22a42434a35946a3c4283dc30b14253c46504830b152536d655d830b14512aa65f0830b144d28d655c8be1153d280638785d8938f0c146da48a5860e22921d8c16f075d05ae0b7816b0762185a431c30b10c522b64e2874320fa119c5f086b5156a1c543894743938e2932389c5490b72175a1d8c16b02de428c36283b10052009c45646c5a11a1b120b5c16b02de0e644398a3514022aa43898f1120ca105483d830b0e8541ee24986b506160c444db82c90b7a1652832c30b14193c461858a1e8e270e643898f109fc30b24781c6f31e051c4e1cc83af092616c42e586fd0db21c4a788cef717c20c2c5084ef786162812554ca0107322aa454b8aa320fa119c35a83110e2a36fc5204aa987320ebc554909717c2210a771c6b50e2a371a554c5b1073221fc5488a9b20fa119c77b86b507961c54788858294033b8c829841507322aa48328a0106162862500c49306163f846b58a0095530e64832830b15522782832c30b1441414e1858a0ea08f13f44b74ee3873222245578a99092610545548a6b08be174c2ce8ee31fc3) (ReplayFast.packedGroup 6 0x271e2998fa683cb26941858155060636946cb8d9908ba079486b81011dca2a2a0f2c1550606079418a8da721c526961858ac0932f0d7c2d489ae932b14cc1f3499388ce3dbc7038dbe92e7150436e8de10a1d0d7e18b835f002a36ec00a835f060e0c2c5274757802a188650f830b15590d86705840086b7105430b42cd933a26943ad87571326105424985b71ade1bf434f86f31c1a109416582cd06b60d843104923860e27d245cc30b152d22662ad8f9b0b0a39342c1426389f624fa12cc35d04c6144c12c8a92911713f4491477d819a15d41408dd88ecb13bc27e89728e3f285c1858aa28e270c2c53846178b6e3f821afc3170e86185c18290ed0c2e1c4c192877d146e1c7c183899d1326266c6b7904308ca1d9437e87030736040435786c711323844244845f06bd1c7e182871f064a28dc24983071326266c6b784130dfa1bec2f8869f058e108c45c835d11411c4e30b89c7139d185e30b90ed202e272c19287131116124c18589bf135a16d420982c90de61dd637e8ac28e2726545298a371492292c82183990736291422f8d770a66167438981411b320be448481ed18e91c4e23289970eea1c4a30bc32521da405c4e58db71f660c2c4df89c9135a26ec2da84130926185a6dcc40d0b11272e82a830b09f2272a6dbcd770b3a22e60aa88b89b5b0d747f84da98736410a6bbc5331af91d962e586fd0d3e3c4c21284150ec935861cd8d6890b321647a54be1a0fe40aa5b5ca1115930c2c54d4a1394260c2c54f4a9384ba36da4e1c30b15411d0e4e1874294ef008405b4a6b8282061a533cef715212996510830b155d298e53f8a6f1c5e297252ace031b7e2b22521d0a3152928e65438a77146b3c348498ee4937326e46f085dc94670c2c38f90e1073635ac512c6b50e2a380a50ac4670a821772507c30521b1281e1838a0a91b7236c52a49f58616292a4f5cf190911276e5958305155d2756233909c938341644dcc4930a1d26d64d58ee5133526be36b8efe91b70c2c4e548b988be365c181802105260ca483c48b39f3a1432454c063016d1c4e3898f4c877f0e6c1df48839152220c52748ad94c22712454c3071b71226618288a090b31ab4365434f869e0e02416ca05060e2c5a414c29903bd1f1e25c87a380a207ea3c7ca2f1dca27fa3c0cd770b951de62da8ede8eeb0d5c6e646c38d821c3c361476596160c1c4f9473f9b7a3832389c6b10d423832361c5bb08d622a235fcf85097111a6414830286b33e0438740158d7e00544d48469062e1cfa00ac01502aa41b436186bf21ce11741ac8469062e4394389846321b222841ff848721c21b04209869f084a108c080835721ea062c02484bc8e27055422e87c708a911a600a86d708d11bfe2d88f088daf06bc24043598dae0c5c1ac87110dfe1afc1888d6f14751b5e35f874286b3005436186bf15422a7c234835915491afe83680150d861afc188831708d2118c36b90bf0616289c4ef8a2f145626dc1ff870d0dbb15042de85d68daf005435f831708d2118c188906d0d861b5c18586dd0e261d942db85cb0df61c0c6ba86c7218e121c1ff89e08ecb26bc85289b88e2726d4516870b8b6e172c37d8d751b7d1b765738a2513b60ffc6d046d7802a1b0c50a46bf8d7e271a361c45d0edd1afe00a815508ba41b43b789c320960c1418589bb139626fc1ff85b50b963b6c37e86c30d3e12348498f1289370eb422b446982aa117436b845486b3118c8634015802a0d645478a97138a0c5c2348a98893313fc4884469862228e46b786fb1aea380c53f435988d200541ac89cf062e295a234c01506b22ae48368a6907362a8c53d879f15822dac23384991166050455a816f06ae36b21acd06d002a0d6418b849b0e3e439420a88a1073611a435f86b10d661abc350868d0d82109470690d902020d5c1ff8dc10782123451a807b03623e3c2e8818c8d7f0e6c6b590e088d314c423486b10d661abc35086dd0d8238341ab8fd7091e167c286853d0b06179c1fe850988c6121a234c531082a3b5c21c814108c63d8c8798f9b06ae0b1c7068a350d3a16cc8334359a0da005424d85090d7e1c2c1ac8469073643c455f83ff217a2a32234c41514d6299c23385411fca13cc387871514c61a7c35786c7093a109441690f7091204042e8835f828242221acc41502c214c41888713073642343d287a30f4e290c24c85b7028243dc6d686b106ae0d7c1ac86a108d2109416682cb0c43188408447138f0228cc535849908ce05047b890f71c1a1ad41ab871502de1c4c531470b94b61e1453e839b08ce3bbc24c81411dc63c1235fca770f32299455d8a930eca2adc1ff84870e161afa3b2c531093242340a090f70d621abc35086c11e3a3832284d06d002a126c38f90e50a12169c44c877506ae3f5c3b247759c1a228434e839b10b11426836801521ca14243b2d0d91132430445045098a6243cc0a090f70d621a84706889911420d5c1cd816f1159126e24d83170e85126e5388415153e297c1cd8aa521ba1d0c54f899f0f1e297c29883af0932050486a86b30d1a1b7445c8a9d02de13a41ab836b1c320efc1e183fd04ba162c1998d60893314c48798f6305aa0b5c7c244699ec612e40a0848f1b5235ea00ad06d002a419418589c713de285c4ef8469062e28ba234ca2707361dd4862846720fa)))) (q (q (q (ReplayFast.packedGroup 6 0x205427e8fcb10161f7440d849d1fae1fbc1ab8edd9b8a1f5437e4815902a13fc40b4edb8a5e3bb276cc5ff00d13b4e1ab83fd072d3ac626e8a189d330a047934b6b8a522daa1f2c09507c9236e22e88da86db14ec1b64e77835e407201cc0bf0071398605e8e98937311744dc4da98a7236a2106c059041917ce03c8f7687c3015c2f9400980ae00221efc3e10ba20f7a71ec19314c51bbe71e8d8f0dde00440018eb09c9f0acc15680b69c3f14c444c4deb851e3d4218fc31f063a02da6f0ce1f0b0536fe2338dbe9b9b022c8344dc796b20afa6e0c2e90b5536ee2d085a301fd36de31885fc9b53128c0fb84ba942737245098b989b4f0c1453d4d9988be1dba671c4a315cd2ef628d8582971f05440858e4e936f409c4db4b7785fe06125b8c1a108d12dae2aa85209373054c4dc4b5985120a3c2904a29893e12ec5378a2896af14c47bc4b4f816a37aa573c53109751f1e01d8e7683b3169c0ec87c686b30b241ac4a93804a3b4a538c5b11b8a1bec6ba90370bb129be02884b894db0d1c0154a6381ce045a530c0c3036d297e1a983aa94b702b42414a55852e0872529c29b0ad9291e2168f5a8937117420e81530935224e0f2889316b529160a784529477168c7e090ce9473172451385aa946f00c40344a35832637e24f9c9f319b23f0c6a14a3381f216aa514c49f0a4a386425d4a2785a2289a506c0af0ad927ce50689f2944f0b4c0154a19853208723c0c5b10f0128562d8900a942711ac5bc49f5969a27d2507c4231c1a104c5b84a0d8462089466e4a099036201c23287fc8297052c08581bd837a0612501c91d13f70c1449f49f7812a3dea4facb4f08de2d624f9cd4f1f86338a4f2cb1b08ce2c824e7c0f101e616aa358c5b10d61070e0e1909a939726cc6a7822f19c50f9622f83e4901f1d2c27b880e8e8b1d1427b87c293930c143e749c592ee082c5de49c3811606224dcc41d08a526de2d98b8e936b0c1449e49b3845a08dc66e44cf899e17c21acc3590bb126c652b8abd054a24724d6c08b04e926962f085aa919714bc4cb88cb0b5a14bc6be49978b5a3f12465c249093e14bc29288cb0755264e04582b304e925ce20d83ac92470a2415f48f589f223d2482c4fd12a923d627e890087930f242e948ef89de13e455948db82aa115a450c25f1c51216642c8d7a913702bc056832e90af10542098b7690870a34197471f941e236a385c4fd12791aae20a84131615175e2dd86ab0bad1ac62dd85bd159d1a96185890086bf16ec23784171e92175a1adc4131efd0b3655a84ed1579079620a841716ad06ce7ce8d7a802b06cc0f2801516d507960d98015059a07941af8a6520c61bfa166c015036607941af815508ba29942d882cd0616417c4fb42cd94e628d454141b3859a06cc5094259862e1d0a0d9c1e5059a06cc16782590d4a124c18589e713660d6c50146a584b207941af82cd03660b3c2d48eff08c60c2c4d9870b143109660f28493059a06cc167859d058e267c51d8a710b6e0964547841509f23df44e1835d1aee297a12cc1e5059a06cc1678a3b0b6e0d7c552849305aa169c2ce85a902aa117477f845708c60e6427c8f97154214f412c889a859b06cc16781e5059a0d7c57386a50d620c2c5048a2908ce3c22358c1b3059a07941af86a50b523bfc23182cf15ce0c2c7848a288d4b0b340f280151afd16561588338859b0b340d981e509260b3c18584fd11de23dc4b988f4859b06cc2d482cd10860794167859d058e28dc24986a509f21ac422f8d770b291ac651b849310ae10547814595946e241453c8a89028210540e281870b2a040480c46a5892629bc53f84f908262a542ca8d770d4a298a166c2cd132e079424981b3059e29841858992859b0d7c4cb81e5092606cc16782c702c2439447284f921b20b344918a331142117c51b8923082a1b8c7be86b10e3d265e4cb81b290870c5c4d741b3934a210c0d990be934b210c0d984fd061623ea4bcc4fd12f1210e4d281b3108526960d98aa28d571aac21948f1860a0c2c47849939326105c30b83051359264e18289be920b1de4544485794da36a452d41b38366079442b84670dfd17e60a08778836724140f2835f10ae06cc2fc83111e22124c18589e5136227cc4b9c4130c2d17e686f83110b6217e452a41b383ca215c0aa830312e60d7c4d78411061606cc4fd87119c0642ec38841b38622124c30b81b292e7055411c845d0b6228e42e586fd0df61b646ba8ed91b8e0e642318454920b215c48281e5061616c4182905f137d241642b89c50baa055422e8905133626647869093136924160aa845d060e438451a8a46917322e45064873a1422a5a42bc1e506be1e3a38fc3570e3d1e3e27e8757923e0c2c482471f8a66101c73083dd08c60e6421c42599aee347c43941e58eae1c7c875835f205207944d48a27092628bc12c8a0d082a119c18889b7059216f47b58dbe84b3055422e8a2f0f1e27fc08090891e19079681490eb06be0794167859d058e16a44d2830b1572290424985bd04b22a5c20a84670dc61ac43888439142a0e6c55e8d7714d1096655c849302aa117477f8457035e0e6442b825914d1215e3cf8da7062602da0f2d02921d60d7c0f2885706222694185801514822a5c4b98141132525ce2338493060608e478b897313720e6c55e853d14d2) (ReplayFast.packedGroup 6 0x129468d4eef84d20a3418181a7016d3bb629d8d7c9dc7009c12482d71cfa0c0c0ae83aa9dbf0924774827701a60262408c5ad10210c0618085aa9c9316b47244ed39da629ea477c8ef154e13cc5554ed386ba29a275fc44d1b113ad619a86f49d0f031c0628ca68427073411382129c9309bc0fe4e47818601a270bce470d5138460e68df784fe08426f6ce4700d9379e1e7836e9abf031c6f44d5d881a162a6a2c5cf1c9134f614685849a7338ec2714d2f8a5e34a625285209a4f1eec81f85849a4b12942b0852083bf0a5c0ef435386a611241d94d1b8ac21382673c5c50ac2138a670c055018a09f40544cdf89f22342669c4671fc9312620b8f748a1f1504287444f889e0c0a5b5c4a516d52f1629b84c081e703bc07984529413155475a49e18b9e061a4eec4cb0fd51dce1fc877293b302ec03349d793ae08cc1148d4e93af35141168d4293a32744624816d181127460b48163181507c64e989d112fe2634276898483db25fc48e81f1120507ae0f581ed1559274e4e989d712fa13cc4bd49d789de13e44c149d389ee13f427f8bc493a327445e784f5178d274627884fb17b120560198814939308dc03748e1806601a241cc29b0ad120ae017807e903b03ac08b481b81d6051240bc44d1f5920561188066901f08bc26585ea900f0d041f883768ffb00bc03447fb80ee01d468447f7808a08040fd87f38a7212e2148c1dd0522086a3f8c34d07011fb62648fb70c9a1b5428047eb8cf60ddc006c00d002608123f3c7af08ae1ca425e44318a5610c23edc3a71da11eee14c82208f7303146fd80668bef36742fb8ff28f6f1bec7f9476193a6277c3b088f309ee13f427f89d913ae27740b7853106ae22644e88edd13c11ece1f484028f5f16947cf84568f4b3dac2ed478b894a138a3c4c3a908a11e160288a6c8eab0f2c40e46a38dce1a8c6ce475384fe40c2126c24d0482005239dc19d1d7d1cde02a8df28e5b00c4074816301861c8e0a28db700d11c5e06d805d035e02da354c3f106820dd22ebc0e903220512266c0f51005125e28d8ff48863127c29042098aae1612088c5570a41040e062806680a71d2c029810302221c443d241118222014c104810286e7030c32b80311bcd0d0e30080688223014c081874b1fe61bec6ba8e0305ba014c0818111026a04ec17c8ff30dfa1a7c3f58f13020a1cec2da83311f9a02c4240874b0fda10c2088c74b1fe61bec6ba86fd0d3e044470184cc841304443a5871106221eca088c74b1fe61bec6ba8e031391041e2528eda82071e2424b810300a61e243fe86ff0ffa02c424087ed0b621f6c1b9806300c2017c20885a50b52139c08382f705e9041e3f987a90b96185c37e8491092a1a7c3f887f7084614ac47040538ff61d2c02981010fce3b9441c4053816212043a587231072203c3cf87e71e1a014c18287ca80a70d0c38b806300c20174029833105ee1ebc3a981110592104c80f8ee5020e08221a1c4130b76018c030805f00ba10cc2eb8cd31a4e34a435483f909a2030c34f8eb31b39082608981b719ce338408985bb0412081c7018fd10e1e032c1f586f3068637b2391c74b00be017409f81b1101e3c1c41c4489861a1bda081c1030912178e3e583050f3d133e2d085e31dfd122608187230912118c2d084cf0e961eec23287b88e470c1424484630e96040c2d0878908ca1e2c267ceff0e45122608184890b8e133c37f87ce899f171c18286ff0f4910660738419086512263a585af0b961c0c363872d0dfa1a7c08187370f0a017c02e8f13099e122239bc3050e5a1d2c08185af0f6e172c37e869f00be01747898e05099f0404267472d82063f4a267c1b120e9125e18287b885c30e6428f4103899e02c418b8481092e0b843a58103066216bc18887370b961bec6ba88150863172c38186c70df61a9c37e86af0d3e014c3fe87eb100e1d5478984131c0a35ac7088487020e185c21984310196064c1a083f102821cb40e9820920251cde39b87b28e83146c1d644cf81620c5c240849705c2040c26787378b5e3c22396c06100ba3384697806902c6385a34ecfeb0029133e2d084ce892f118c170874b0b420c5c3f6849708d6133e1868eff0e75133602f805d0fd63c4c0808105027e071439d449785c20c5c3f684630b420dce77f872c85c30b8408185c50f2a13dc3a042e18e961e243d2846b0dfe040e3cf881705c2178c08142e1902e171c3d785c510561fec3f3833100c6018402f8fe91a4a044c6a9806300ba018466f81350276346c69c8105020e06de06181b71bee01a2081c7fb0206205c2e387af0b8a20ac3f385af085a0dcc26282c908261bcc33482e086e7171441585c71fd21eba081c7fb0e96205c2e387af0fce104c2d785c51056040c3548433022610c436082c9090e12241b9869d099e16bc03085f1099a17846af43738196104c198806100ba108c7898105036e18e43a985ff041637a467041038592104c38b833100c6018402f805d00a61a7c7898105020e040c39b81c50ea6082c6ae8ce11a4e34f41b981130de6030c0db84971d0d205e3fd87e708261d2c41c880f00c6017440a870f0e2a1a7c36384231da6121a40ac5af0bb51fb63a58a0908d6119c3f6480f907211ac3fd47dd9e6a019a3a5c74b0fba205a405c42d0ddd1f763ee880e8fdf14d415a85848fbb)) (q (ReplayFast.packedGroup 6 0xc4074806300d23b542fd818f1c5519d601180630cea1944137826918e201dc0cf805501da0abc29a856f1cb6309c0188c6b0036024c0258c77128e37ac7588ed518fe31bc034818f07da0a0c6eb494798e216642908c811a3e0fbc63d833f128d31ae15b80990046018c33a83fd0ca209bc0cf80ed0a6a15bc68a858307da37ac63f40238cea0ff4328826f033e019407682b70ade31e46358023072d396e023810e8e4705dc181402387d609bc2d6804b12f631ec68a836f1d9e008c0b0817702fe37ac6258c2718fe03a4018843703321c8a68ac3b5012a100c0878695184e17fc51b4c6b8cea0ff4558497b809616b46354947876e30d428586930d020e7a33ac65104de09a463882af04a631f42bf8d1519020a1433a82690b3a251a328c26f04d231c40cf859d056e0abc12980a1018e31f43288675128f335c378467598ee15fc64085990b2e31e4270833d1e52251c33a821d0c86072c11d46518b5a012c1ea809906de008c0e1419f855e0ad40cf80c30176317415d8c0a833f067c32885ad055e0ad4129897b18fa32e415d826700a230746a08de79fb23db24bdc19f0ca203b4129897b1bce396c6338c170dee05840b6902d185d396e1338d410b9e16b429a825300a20dbc1da83e31cb63db46054e5b8b5a014410081d5039600841338d4106de0ed407682530ade3b648168f6d1822303c6028283006201a42fd86050c9e1a6c11e84031cb6141c0528c09076610d43964ed98b9e094c0b081890dee303c72d86950bfe08bc0374e5b8ade192c60f81a91c7d379e62e8c77181a1bdc0b0816d184e330e027810e92f7067c2d6826f18ee012c4bd8c6b868e379a4bdc19f04de31dc025826918e201dc62e805501da173c2d6859b055e15bc63d83e912f601a40018031184e043c0bc8161012a312c22b880b06de06441a28c6b0c6e186c0a28285086e320423f8c7e98d731e433e869b1c66192c2618c7f043a11fc661497b87d217ec30286730d36100c1da8385101631e471984c309960874637419f8ca20abc15a82530ade0d5c01a897b033e09bc63e80690bfe181434a8c6b186a31ea635c26f00d217ec3178c7d04d203b4157856f0cfa1a6c3258c7f18d6396c3f18093021e200c6138e69189531ae21a844d18d6312a72dc3ab1b2a0ebc014833b18f22dac10e83eb06ee394e2658c6e98d70644034872d0bf6309c3178047021e05840a280eb024630ea0cfc253056a0abc328897b006a0d5c07685cf0a6a15bc1f3819f183a30341338d4100d2181434d864b183e30d460d83ab086a1134604818903221cb48168c04986b0edc3d9419f81da094c01a8c35033e31f261ac03500d21bdc2fe816102da18248168ea9186925ee01a8c5d18d60aec605819f833e3aa2328c57f0b32165c78e857f00aa1664157853512f601847b0821d1ece00a40e58c710a4215fc640828500ee094c20383ad1c7e31ec0c7850b07ea19424bdcd150afe251c4bd8021002e3ae24bdc57f1a2a251c133859d19ae38fa4a3c5ad190231bc63b84c9045e25ec4a9840706ba251a68ac57f0b5a16642cb82af080e0e0c270880b043a3454661cc8118f231bc143822f0ee5202e2d6801b1ca517a6143822f0c21067e76c860a81db330c09a801f1c7e330c0768c4301de31442d6903d18ea067c00f80250b9e166c0d78ecb196a114c63280c3101632b447085e90bf607343118c851be20b74704480b818616b472d8385080e32bc4058cb28bd3067c00f8cc301da16b481e8c7501de31447658c650186310c03a803300aa039401388e10bf6180431185e91d42400c19f8165195e32c460a83811b2609a45b54ea1832e363c314863b022e3a840a24cc39e4e16742cd811b19853c9e00f8e3e833f0adc0cf801f055e02dc08d859d0b3604cc661c1a701fd323e17c8caf09963212644c0270701257e5c684fd12bd189e31384c90996330a313cc8f098e32220cfc2b50b5a40f40728025055e2fc478c82dd023a2fac0cf8bff0afe300c3138bef032604543158de31e4e08745f984c904523eda793c5990b2e3c761c484e08c4f007c765419f8b5a3c7472d83b50c4e0ff415a82b71e3204745f582dd01ca007c29a856f0b0637ac60083ed03360454316869b080603045f38095025e067a78ec62707fa0ad478c811d17d6015c16e85ad207a2fc4072801f004a14d41298bfb0082160c2588deb1802066c08a86250c1218fc7548be704d22fd403b81cf0bda07d419e822917fa3ac45f946279b1a189a78cc2f917f1363609a8bf88c4f0ff415a82b70a6a15bc6c68be917de032c600864b090a1a5434b86270c76065407281b902c63c646288bf901ea310c801838d195d3c6617c82dd023a195c09e8bea9b1b007c2ce859b1b1a06b40d480fe833f16742cd81c9033e067407f4f179c16100a788cf671ec209da786c3fb0e093506014801d1ee5153e142854e8f1715543c5401180220dd266ccd41045e08a466c4d419a8608d466e4cdba07e0a445b5480b87da202a66bc1a7060514662d385190605335666d8d4119aa336c6a08cd699b708cc11a822919b533561168cd49e130f342208fac9e0f0e0c25c48b3873622cc21c46d58b46169c2704505805e14144ec86d50c0935061178237046a3502766cecd03093c0e2d190349dff33bc2588cf89def05940dc4d1b8b8a) (ReplayFast.packedGroup 6 0x1bc22a7c4d1067a0fe41be439184aa08ea19fc45d14890b9e20b88b283e72bec5768c4915f1010e22f83dc807b031c6fa8c348047008c01e804317de04ec0118bf9008700f415a804305f204e4632404380ba0cfa01ec023056a00f416e8f1902660ad4011803d05ba3c6417c8253185a010c60a8e610c1637fc0f9857f072232dc656838b195e08a619e8f2883e70ad401e82dd05f230b41298043182a008c78c856f19663984307869b017a0be41c68393195e32b41f58e9280870ad401e82dd00463c6402e82b70a6a09bc095839505cd00f602182b5004600f42a78f18807b04cc0218229027a07cc32482911c12310c63a8c2d1926072c02b80e70cae00f403b8625071a0e4c2f68caf067a32b2324c0430a9f018419fc3231c7d0b9e09e838d0726160c63a8e8905ce32cc2428cb485cf16b46218caf195a32d42168e5c845301140f341f3804604ac0da41e78b5a39420bfceb109ba03b601483808087008c0218bf3027a3212021c04301da05fa0dac12d17f105fe02f82b500463c6408f8e3e81db04ac021c0430046094c076817f17d62f9c75e813517d105fe021813d01db008c2cb859d056a094c17a8f19182a310c75e81331859010e0d880230b2e167415a817f00860bd41c68f18808716742cc826f04d2079c01182af0a6a06d402185830de2069c1c581f2808714d4011826f036a018c13480ed0afe38fc0d3804303e72fac5fa8bed04521922021c0630b9e010c0988387005627841a683dd1d5d06d61c68bf082ff09bc1348023056a05fc0da81f3045204f45f841f38afe04f45f58bf517fe2ff40c9828301960fac4ee41b58b2e1664273859d05ea323c63a8229125105fe137826900460ad429a8583072a05fc2cb859909ce15bc5f88beb17ea300c5fe81cd0452064c03b83f909a21fb449d8985040a06d43b2417f85060a1c64e4023867e030c0f982b505f20b9c17282dd02fe09a4011803301da094c47085fb0bfa188c6f7863f0a9e084c11384c3039a37740fa84cb0962325c1388c948a9f30f432b8df1185231340bc8e5a867f07cc15a82f905ca0cfc16e817f04d2008c0198c6118be089c6ee8def0bf601b219fc13b03e705fc0f982690b3a1c8c0f982b7056a0cfa0f9c023046a3194061802302fe09a464981cf00660adc12980670bfa181431f869b03ea07cc328854f02c21c640bc8c5103220c14735471985b230b2328c56f076a12c4656897b07aa32c43d98cb28a9f3b3c2588cac82ff008c01982b502fe031c03485fb0c46153c60a82f9026a0b74602813b025a302c32b8c068a9f05fc0638023006601a42fe860907fa14d40f4827704a63db475483b50772194412986f7004614d40f482770e3204d4129817f018e3db41dc83b5004600cc03485fd0c123aa41fe853503d209dc617854f18651c6609d82ff13a1194629a8cad1962153e1a38bbd075905fe29a802303d209dc07682b504a605fc097854f021e013c32886f705fe20940b2871918cd209662987198b5a08d425886f992721ba618289148ca316b460b8235096224e4313c3091099153e2e7819f85fe06220bfc535004607a413b82b7056a094c0bf8c050dee05840cf8c25067f06840e4419f82ca0bfc611417f8a6a008c0f48277056e0ad4129817f033e04ec2e7818d067e15fc01185990b2e14d41c484e11e22069c4e882350c4e213a19fc535004607a413b82b71c8208d438c419f982a1bdc0b0816d02d231947fb8c5082ff307437b816905fe3162011c33f018e008c0bf82671a82067c157856f0a9e19443748c171bd2181434d840307da0fac60f8ff91ea11ba60bf85ad00a208040108ecb033d19462d683b50ca219d6028836e8ca30ed41fe8065182e0edc60d8397075a2dac1c0454f867e008c0bf82671a82067c07682b7056a094c2a78651077a1bdc0b0902d185e05a47fb8c528ca3031c7b6454f818e16b40288de6867f008c0bf82671a8216b4129833f00a20dbc1da8407183a11c605d8f6c867f008c0cf82af067e11c460e857f18420fec1fc8c1f1ff23b02238c33f01460ad40cf817f0046099c6a082530ca23db437b83b502c20eb4238857f0dd2153c66483fb198d153e1fa83bb197911c665c83bb19890cfe011817f04ce35040cf85990a6a0cfc60e857f0a4211c460d8407075911c62bf8c2104ce14d42cc85211822165c157850b03421bc460c84e1098e209471f433f84a602ec7b6802302fe099c6a080550b320abc29a83b508e230746088c170afe01dc01a852118420eb41428c1b067e01a42fd86730d923ca40c786f1183111c61da802302fe099c6a0819f056e0ad4129856f0ca20eb433a83bb197232542bf8cbd0a160a14017807300aa01a437b85fb02c2193c336867f0d921ba411e854f1976004c23886f88ceb00bc0398055198a32642bf8cc9050a01a437b85fb02c21b240c781c88ca300bc13385990a6a094c2838b6b0a423d842bf8c8b19360744141822f047a38d44ec417f8046067c02a82b7055e0ad429a825304ee303403980bb005e01a437b85fb02c205fc63e857f0dd2320463f83fb1caa30ec0cd86c9050e31bc0d080611e7505fe0118c0d01760ad412986f702c23db41da819f0b5a0adc1dc83bd18f631dc1a3836f009e309c0b48ff71895008e011865104de067c157867502c205dc0bf8c4b184e))) (q (q (ReplayFast.packedGroup 6 0x30c08b4119801233c4117818f19f60464110418f850a33f40d78d01031e37a41c28cf8831f063c2fd862f0356069c6748ceb1e6e3ea2142c00919e208bc519818f070633e403780350bf618bc2f48d03050a0a0c679851b14ed0a160048cf100b2063c6f98075050917a611782870bd129de6c98435031e056c675814901d606ac6744a33835e0f1668083f7071233ea1bcc0c9018a0bce6768137199908860c781ab034e06bc6748f372002340208fc28114ed00260d580088233363c300806e8013209408b800919d1045e0d08cec8013333408f80c30012340c08c81d519de00cc03385fb0c46063c0d383c51e6e045a004cccd0186047c0c7822100120bcc000800300660f846778281146633d2179c11f018600247118285834e33aa08fc825199a02d411a8cef19ee0b9437041199d6233ec05a821b023e33a463380b50436047c67482dd043a130c0c781190c5a363c33e8601104a3334036800706f108861fc83ef19f60e2467f40098a7a0b7405680b504360a4411081d519e633bc03b828505e6002466649dd8c46277253bc573055528ce1918dd2894f1b240028fee8027018c05b8f3b052e0a346798cf119ea01dc0e88a33018a004c7dc437b818e1cda179c1a1035e33b47868d00801300241c68cfa801307746798d03050a085c14b84a7004a130c1b883f914ee0dec0048ce903560bca004c6791b1e04dc67681930012045c0648f3719ea069c71d4a77804a31846748a7718cf10b40d78d008dbf209466643c583ba33cc0ea8cef0042319c26e83c50dbe33ea633c029070233ec2168bef98523402076c2851a0609f467a83c501d91eee5f784c30f7531860d5812097df02846308cf51ba62fbc6774c6184fa3162470c2dd07d6031c47085fb1bde317c1728cf098bf08bc2658ec491c3031c4e4806f11c233d41178cef19e20b946e94c59852233ca629c115032604ec6764c0781ba39523f6ccef1dfe1fb2519c4c90e0b39bc68144d58aea34fa1e2c07709ba33ec02d80b9015a02bc1e28ccd01b6035c6128cff19da33d41f5857704fa09541198c071bb10f160e781e909ba33ec26180b9006608d40338ec70bf617f43018cfd0c9e135431f865f19ea09f412a8f2b03ea0aa42838eff0aee0d1c67f83c5075913560708cff09aa0fac1f78cfb09ba340a26ac0dd19da038467f80b9015a00cc2618077180a314c67d8ec30e0a0a1468184d509b628cc674842d183330646804a3385de048407b8a328e0b015438286c919d2064467582ef0349314e0708cff00662fb426181e90bf6180c6f786d318a633c426e8d03046a15c428083851dfd314e0e78283044e0842626cde500cd03b60708cff18a602e406c8ccd01c233fc06e8ced189a33c40578c5919f603b410e4c5981ba33b406c8ccd032601dc02a80e119fe02e405686ef085a238468085fb0d920a1460c8d0298a70fa41f58c5199fa1fc467d4c4d80ee0a0c1138e9f0e0a0b741f683ef19ee34046818c3586661bd21c8c27d072130ce33989e11af235b467d84c306f530be1f68d84985b0fbc67f4c29835e306231ac63519ed309602e80d9016d308e2b782bc98430fb41f78d010e12340a60fc12d19ed306e13f828319ea39146794c198bca120260bc29b1a05302e6f2806e980f064c0958ce89807035c7a38ccd04622fd60198bec97df08d40198ec68dbf3a2436f4bed818e019a5dec0cd0aee1012576c2eb19ed29163708cee93c30b9467b49dd9be233aa38bc0771fd9197632e80c90e2d04de09b8cf68cbb0a1c1fc84d1045a036c02e829d0fd6063c79d865c904b04f467b477d819a0a1c11587728cbb33d467982830cba333406287728cc333e41e287288cbb33d467983f90cba34043308717827233b2330c0c9032a274232ec27d03a2132c11682110c9a19ac0d7857307f21982009c09f099208b42fa864d0cd61c64283850b19fa20946c9400b8ae61324116827f00b2072c0058013000a0744679829304a2094c17f82a919d619746ff85ff1e52019c67d8ccd0e2e34041fd819904091c5e0318293035e1c5c79d8cff01ae0fbc3be819119d91c662b984c9045a09fc73f854b07de0fec2ea8cff1a0206bc4ee800503a233cc1498717199a1c6403382150c060b7432f8dfd065d27762b984c9045a09fc6c882110c8e197418382aa93a315cc264822d040a251e03b807519e6213617f8cea840b09fc02c82050c3237640e581d10d76094c679854d05fe141c17d8d968bd3132439185e8904b08b40c780a50f660ff44128f4719da06440ca884c904b018c2b984c9045a09fc79d8cf30bea19346f7866b0bf615342838d1f078a33e475b838b19991ece0528cff0ca233ec3d98824909b34042268cea904b0d342b98d9507660ed428384031cfe1aec34c47b399fe15cc13f87b319d606440cb8ced024e33a23d9c4c9014a113468082ff19e617d4326869b0cd6101423685508e4700040058ea68e3337bc2fd89c88e13179475d466189a219667f385508caf08c467746518ca2195c32c8e988caf195c32cc22d046633dc67886358c6a33ba32bc651050215d40668ffe8ca30a041f5865d0cb219846ff867f0d363ca4755870906760d0428383b5075a33f2324c3eb07f233fc6818e890bca3e842058eac824b030c0928cec825304a467b46258ae215cc67f8cf5051a) (ReplayFast.packedGroup 6 0x146788059013e064c0cb8ced19d60bfc7658cf319ea07441158c0b042101660028cf10146333411780071912130c02c80a3199a0494004812919ea1bc467f818f0e2e33cc17f8ceb00ea1842094c0a3199a016464484c3000e0de411587230c210496146829319ea33cc1bc822b0e2d001600282dd004a3ce2051c00b19d204dc676819300b2007c004838b00e233fc05b818f05360a3414b8d0319ea2744678405980b2333400f800900e202dc14d8d03071630b202cc0a3000a0b74012800900b202bc11b822f19ea03e671d8cf080b3086c02c40a381f2028c03740f980ca001416e85fb1bde0e2467f83ef07da30846818d0101f233c4117812519ee30d407141259912130c00f80090bea3cec6794119803e393208ac035031e00f42018cfd076a3e9202cc22f19e1004e17f8cf2800b004c6c78601071a33340028cf100b233d41bc89c881f30fbc2b38d0280b30094004811905160162002c38d199a004c6c786010c56378c00380f9000a33d40518118800b001c117800500cd03e61158103000b00141074013801633a40138009180a0454052819b0326065c08c8d0119da33ac67a813701f603f466680f919e208ac1c0812509a63d1c0098d02824b046467a8007004e002460283810986134c10a8d030c9a15d4335865881f30a5c07c4115801633a4072811482330a340058ce9000e039400f8009016e309405c80dd199a33b40c9811507c2363c000834281f3002c6748025180a066c0c981971a0233b4675844b01f6135c10e4059822e340c26e821c801f2bb4007400b8016305c00580f919ea0a241458cf319e208fc3228059098604642fa4059847e002c07c8cf5051633c402c80f519d6081403a80070bd2184c0948cf7024a333211fc0f519d6002c07c8cf5051233cc1458cf103a2081400380e5004e190c318823f0292141c2858435076633f207cc0f901ee009c60282f119e20bac67d84d707010bae1788cf106f204a466683f9046e33dc07a8ceb040a01d4003802505d6087c26185ee85e308b417844df852633ca220c6510cba33fa1a5c34b0c290bc61bc80070032009417883ef07f217a467f8cfb09860e0c1c58cf9199a15cc75b87ed0c06197c36982a91c721402178c05906f2081400580f519d601d400386191bc602bc1498cf303a204a47da8ccd014233ea102c00b015e03d46758007003e027c0528199032234046768e89026e3b2c14b8d03199a33d4678822b01421dcc67d40a18012004a005c01f0012028467880b7017231ac1788d03001633f42208ced01be301c67a87b3003e002405b844119da3d1c1788d03180e33d42ba83ef18d602e40508cf101ea33ac03a8519040911060058cfd05e2340c00f8009016e028422083fb07de17a426f8d0119fe129467390ab081a3d7a28cc2f11a0602842648cf0888303d46758191014233c41788d0309920284678805901ea33ac03a8007003e002405b80b90c321aec0548629088233ec0058cfd05e2340c0728027029210d41d985070c4a1532220c2f11a0631ac00f8009016e02e40508cf101ea33ac00384d107f21102005c2f11a0631ac00f8009016e02e40508cf101ea33ac00383f5001633ec2688441888233b40c887ea888302e409b87731999002e22085d505e2340c1fa8c6b003e002405b80b9014233c402c80f519d603e407b8007004e30141c084c30b8a16ac25286250be615440c886e519da191c6038211001633d2220c2f11a060fd400f8009016e02e40508cf101ea33ac00380e5185e120468042f181ea03e407b8c0508820bc428c85aa85e3306c628856b0ade002407a80f7088228cc67e8c6b003e02dc05c8ceb000e0394178832f06620ac467a82ab0cb618c47738bee98a3301407a80f701f211045198cfd0986134c6288cfa9467146c1814441983603e407b80f5004e301452985690986134c67d8c5119fa28cc1d98fdd0882174a628cc6b003e002405b80b9014233c407a8ceb000e0fc43f5819119da04dc2f58ccc985f016403a8c2e9837007c00480b701720284678805901ea33ac03a80f901ee001c0728027180a17842f285ab1a0206646288cfd07e6306a635c0a118cf2bb46784c518a2e28ca617c199183702a43148ee6823308bc08c4aed801208b41178cf514ef30946664a3387660eb422d84528d0b007c0048637817202da2f4c3f907ea314226fc027003e00241f783ad215633fa050caed0141135e26b84df0b55159e01384dd07010286012821a800f001c13d80250142086a1d0cee719f902864f08007814209ec07280270032007c012800919e20a1c13f82831a0633d467982f319fe3b2c05b8c2519da333486782ff19d6001c12890211c7e33bc79885690ace00cc1138d010bc212141d0841d076633f47108db71dcd0e8626180a7014230142d584d319f63b1c7d58cfd076a3e82003ccf1050e340c5f78cf1050633cc1438d030a3633f428382ff19d609fc67a800904f63094666801f1d9633b405380e5086e3b9c31986370bfe1a141d080071c8d0bce0048c1a850b179c2cf851e8443389c5de41ab832a30ba08bc3ef07f233fc3788cfa820708ac08140098dbe0684676811719fe063c0048cf1045e06bc68081ab034e33a46758f3700de18040b38ea0831f031c06582f2823304a46664117822e0e5466641178232)) (q (ReplayFast.packedGroup 6 0x45211dc051068a00ac0e58211098609c2103c205040e016210dc205128e085660f8ce900b203746768193040f02e44128ccd00aa0d2a102c059015e2bb20e8c23519dd04de0ea8059015e086a094c825199a08bc050c05901720a22035c03517d9016602c806b19f6018c09440599a0601ac67d81d100b204dc6788825199a08ac05041d180d633ec0318059026e33c44128ccd04560de40048f3b19e6074467f82051a060e0c67c803500ce17ec6f784c90be907460e88d0100d633ec03183ef1d12340a102c1d11a0201ac67d80631d1107460358cfb00c600241fd870480d70744052806a83a304dc67884cb104a333402c822b04fe0de42f5406b80b204dc678827f104a3334115837900d6130c0e88d030bd60fdc5f741d1904a333402c813719e209fc11583790ee501ae02c813719e209fc4128ccd04560de402a81d11a0613441fc873100d5074602c813719e2209466684cb0e621c1c5f7418f8886057a09bc29700c2002405b405980b233d201ec0350079044e1488dd304ed03e611381cd00662fb40fa86410c05016602c84c30226016400484c90996340c67d828f115101664128ccd00b20184678822f0e9e0164031806100be3c0c07c85c905ea0ccc09b41538066313209bc5c900c60184781805f05ea139467d8825199a23841a88cfe81f333dc02c806300c213940598009186a0ccc1978f9b058501664128ccd0012016411780f880b320946668009026e33c472080b719e601640a4cc0b0be904de0048e3a8227044c6784129801239ba092c2810c2904661f58e4a8227278481f40e5893e12fa02cc379051a33d200fc28b025100360ca8f5880170e0c67c803500c6002405b86f1215602e467a8d1f00ce141c2fd867f0e31001e1e285e500121202002cc05004e001467d812519d603ec07e800707f20fdc1f88d031a0233f422683b30a2e16ac2ef880c800f002c0038cec8017001467d820519e2007c0068d03042a34046f58cf5001604dc66684cb0ea5002e0068d03040a33c410a8d01003e001c67681371bd633341158cf4800f044c0068d0302921a1402c800b19d2001c0728a34801b085468081130d0a01640928ceb000a33ec0058ce9003e00240068cf51cb233fc08c8ced0dde29da08cc113042a340400f800d1ea233d2006c00519f6081467884d1042a3404089868500b2002c6748007003e08b4006819319da04dc7608ccd0efa33fa089c059040a33c40028cfb02260a6c68184d1051a0a4c67a8cf3045a19442fa8cff0c9a19f47ae854f19fa360467c4113982e049467582151a02113467e843500b20814678800519f61344721850b09bd016610a8d0100b2063c1bc8cff023233d202cc00519f6002c674820519e20854680812519d6039400f80590326044c67681370e12333475f8d0319fa13441a081531d8233fc37586791b1e314c67b4153815e3aec6c4831d02a63fda02cc20519e2001467d8059051a0a4c14d8cf519e6340c03b81d109a208b47dc405980b2052411f8d0280b3002c674820519e2016467b82dd042a34040928ceb00ae001c00486150c36184c2ff866b0c860bc41a1820705d633d461a83331a060bfc1978cf30baa08ec2a8825318450bae11582ea86870814678812519d6001c38b801285e3082c144c06f0dbd01660058ce9000e039402c8d0302920f8202cc059001633a400380e507c208fe0028cfb040a33c4268853d042a34040928ceb004e007c004807700f21cc46798cfd089a0ecc05b8a5b0a3a415a02cc20519e20854680812519d6001467d80270012016403b807919e633f414a844d0766340c241851d09a2415c3984059801601646744215842a33d40028cfb051a0494675800b19d2001c072801f00120bfc67980770c6e066c2168df8829304946758027029108560058ce90336001467d842d000e03941bc8df900ee33cc092884c829301dc03c8cf319fa146c0ae83b2801b19ec006837c824b001467d800b19d2001c03a828919ea0de40928d0107ee291a092c289003e08fc102800b028236ec0028cfb024a0fc467e864909cd04960928d030bca0a2467a8215003e00241bc80b7001633a40cb807500ae001c07286130c62052421a8a5a85d704f46664289824a340c0058ce9032e01d40028cfb000e039400f8009051e1a1405b80e119fe0fac67b8a4707c2340416e8c34847f05040138019003e08fc0028cfb001633a400481251a0633d410a8c291a0210b400f80b706f2065c003807500ae0a2430d86bd0c2618c4072802705d6175423b8435086e33f428d83b285d7283428d83a0851308540928d030282001467d80270032007c00483f707e202dc6808cfd1f62146c11fd0cf0605085660b8125840a33c40058ce9032e001467d800709a20fe410a823f19ea11040928ccc847f0a3410ac01f001218dc0028cfb07f20814678800b19d2065c03a8057000e18646f1821519ea08b42208fb5094e333210ac00b19d208146788cf7000a33ec1fc8197000e01d402b861b0cfa186435d86130c62085426880e5004e0024199832f0baa15442a981490ade141c21a9023199a420c67f83b31c6633f210ac00519f60fe40058ce9032e01d400380e505ba1a141f04205804a0a5c094c9e10435028e2f28a5a80b3039400383e0800b028c6668c890986002c6748007003e) (ReplayFast.packedGroup 6 0x8dc6fd8eb68c6b2a942378a808c632bf45dc462b8c56214c277884e8c5713c427e88de8217042c0c244d587de1352312cbdd17ca13b45e9461b944e370230cc3f70c21184e03b827d0c29184674180351bd917ae29c85eb1b523e12218c2490861025e1f1809707b917d62dc84670bb517ce2aa89c68bdf0da42684203840623622f5c5eb0971043e013801d021d17ae77c81f9098117a66d486be8baf2c9c1828aaa8afb03dc63045678b6e16c456845538d62170c575454f860a0cd22a6ca13176102f60c880bc8a97037c005441985c6106229dc1910e5914762dd87588a3301dc6704517818a2722286c3f11fbd142e1f58e8289bf129467344db81761ff226bc02f13b106760b185d6822314a4088417582ea0672268c52b1d2112fe2948a08894f01cc3fd44839f96226223fc0c51d9111de2d889b688970344767444381a2403a220c44d219510ee0268dc2817b02f477b4197832e2072004c26f00110ece12b882a831f00cc11a8bec82f706a4077817b031d0d4622683b2852b0a5428d8eea866b2ae419a8ab706a214c46bf4351866a2adc1a88ab90f3222645544043890e10e41fe8399008510ce22e869c88333bb400a421d843a3d8425184ba87c30ae41e2c5311ab90e866cf8ff28723119c7e8438b85321b821bec4130b6a172c70286fd0df61c0c34f86a70d8e3c4c6ce84330832121c01f81930212032c30f8e6c86f301c404580e286a32a1c55d8ab90e222a7a1a5c457035212021a2c7ef025214f41fe8fce868710546d9843b020229aa19acab909fe246218ed06108a10bce082842885e3127c175c3691fad0ba6549902c83670e6c0d9850c85c714b46be40e58a560392169c3eb08050b4600f85a50fb50af67338e7a85130a240c4815508fd0aa61f586ee854f064c0dc428988ba11fa143c57d0ba50a0e2d382d305a23e147eb423f86d22f1211dc3e708b60ecc1ef421b87e63d0a10ac04d0092062a109c2491dc6232c796421181de057a0cec0ef033a057a107c0470131083623389ea840f14947d78276840b284c5e141f58a5a3f8a0eec3a71d1d0746255801e839f14bc1248276839b14a45048b6b1b2a3eea09bc555020d04a629a87c4824b156405b411f8a6a162a08bca2b142e0ffc4ef411596ea11ac5cb40ed94321482064d0330fcd029e0a8830304d60612052c52b049e3e1474840a18b4226ba04dc9791771016629782490a49007e1d38e94802714b429d8014801f14ec4fb400b85363d4a004c0d30092026c6be8676800f0324092400581963a6a001c00b05ba00246788c1f19d2000c02c80051ba633bc0768c58800b002c16e800919e2209466680070006029c02c80b919ea038c140827d000a340c6798cfb1ada1eec26184db19fa3acc7dd86608017307c6748825199a000c02c80b9001633d413e8cf313920bfc4ee85fa801700246788003183e33a402c800b19e603b467781d5003d002e0048cf10016307c6748825199a016405c81dd05fe33ac711802d006633bc13381fa801333dc4128ccd00b202e40078cef1c4217f431f800304fe33d41998009057a094c0e6800b006607d477f82f9104a333402c80b9001e33bc71085fb1bde000c0538c0505ba0ba4171821318be0d24261838119f500264128ccd000e33b402c80b9001e33bc71086050d36000c1438d0301560bcc67f80090ade192c60c400f800609fc67a8333050633cc1438d0300b2002c60f8ce9104a333405c80af0012099c0eb82ff057a09446758557065e0b7470a806e8017016405780a118cd001e001805901ba33d413e8cf30502340c13f8cf1014e307c674800519f6001c2fd8c33085a1c24680400780b2037467a800304fe33c46018634800b000c13e8cf30502340c13f8cf113c235e2001c0590006003c00280071e8e0fb41f78d011a063ad467b4005814a33d44128ccd04560014678400780062094052805901c6045467e812919f602bc666801319e2002c0038d02822b0fd41f981148027003c02c80af148a209466680a519ea016405c88150bf6193c08b801319e5045e301865f0bf619fc0528cf5001e000c0948cfb00b202e46b68d790986340c2b9811f05520cc4129889b1b4a1754283854a800b029467a8003104a33340028656814b003c0018059015e0024070811719fe340c1f68d01186a33da007c003014a307c6748059017202bc4128ccd05ba27840078cf082530fe41fb811597de340a002c1d500b202bc4128ccd043a001411b8cf4800b0164057800901c2045c67f8d0307d6137467d4003800a33c400180a193c220946668dd503a1000e00180a10bf6193c60f8ce9032e33ac0028cf1128e085467a82ff19e618d4009c1cf0721000e0028cf1128e307c67480590172209466680551be6000c01983e119de0b7409b4005904a33340028cef039a016405c8205025217ec6f7820f0c9e086c67a839119e6084460f8ce9128e0bfc106819719d500161028c1f19d2016405c8825199a086c67a8005066204a43008603002618ec32f8ced054e064c1878a6080270cd467b4005843633d41028c1f19d201644128ccd128e081c0cb819b032633ac6808ced1e8e02842fd86051bde1a6c0028cfb0efa340c37a82dd1bba004a002c059183e33a40c98ced1e8e066c680819719d608140558825199a001411d8cf90aee))))) (q (q (q (ReplayFast.packedGroup 6 0x128c250840711d20da408e812b0056414402487f107bd213e186884e946b05cc13a4333866629c238bc5a70e2d07662d381d88e2f167c17a41d983b212ea17ac71705e921ae20580b68e2f1afc52a46e98a52155c38b462b8cae1162313c62b141a21ac313441f864a107c4c38a3513ee1ba427b8711170521ae27b886a8dd3107c1888a350dd2283251ac41f062213bc27e893b14670c1448b4a198a6a1e242c5462b89de13f431583091275257e4af89f708d628624afc76508d6257a513ca271b421d92513cda113ed283659284f71271261e4c38a0c93ef27dc4b84a1b89de13f4315830d122d28664ae84f7170518c63188b94941b260427b8bc8941313f427b8a1b154d261e27784fd130d257e277895e93ef13dc5d949eb837e11740a78f90883f0c4420f49df815a12023c7c78f14c91d76669875c9393411c5d049c793920ff450a8da10135107e4e3841e9343103405b45d78aaa129476d8748883f175c7cd89df083e0c8c84587810a7a26842c4441f8bae277c20f895b8a5215542c1441f93be175c20f821912b51f563ea870e92b70c8c4ad49e188a2173c2d5475d8eba2dca4b9c30514fd256e00a8379838602dc3c483788ebb13f44ad441f8bae277c7cd85c90f1605ac20f875d12e614f43c0908a92e71e2c27185a5160225ca20fc9dd00e2272420f84e5072e14f41ab85cb0f021bf44b2869f1b3a26de4ac84fd16cd107e2eb89dd0b921e2c1bf89e1083e14cc71880d3129b0e1411d441f86fe175c2e4878b13ba01c419182cf136e14f44e485d713b2134c20f903d19aa172c3c086fd12ca25644a689810d3e38ba4f0c5d70b921e2c1918589136f1e244db874893bf175c20689dd86420c8c05b49d98b9a162a4e4c5b11391274649984fd161925064a084fd165527262da8965971213f44b249c7864a1b5a4e1c2730c8e09d209fc1c3021a04fa4e0c023169d26de1918789002926863c4874892f317442c2497382d611424a8c1af016d251e7e68ba28baf0c442eb437d88d60df22ebc5d70c9b13e44a8864c8baf251c18885d692a30c1478f4947862213fc78f83051271246646a830d15552386184830d149d0c6e18d80b691532d9427f895091332c94435c30911a1217e18683348317117c0c5484d812a117c0c443e588be0f92415c563016d20a620b8ea4904b155c2c1481d81a60b0a28ac0150e91005e00b8514902b005c8264659802e196232bc0170cad10ee00b843a8bd7005c2f5461b802e186a2f4c0170bd1152e00b854a857b005c15e40a5802e0292141c0170505203600b8f4e824b005c0924785802e1e123fdc0171b15002e00b800a8fef005c77747ed802e28e23f5c0171df11f9e00b8d448fc7005c70f47cf802e393a18fc017063d1cee00b873a8f97005c77841c3802e070a3e4c01714d91b1600b86c48f8b005c51347c3802e42aa2cac0170b291efe00b90ce8f77005c7c247b3802e3e523d4c0171c811e7e00b8f508f33005c79d4795802e3b2a3c4c0171c7d1df600b8ed48ee7005c7444759802e3932158c017056102de00b80b68057005c0154753802e35c20e4c24903911d3e2ab8edb0492169c2cf8e8f060611042f3474b8a6a120a3a2c3b71b411cb623283a08e4725cc22a418b802e025479187e30e76062a1f2c09507ca062c1cc909683933a3c0e481108e2f05dc38b8582850b005c29485570b0605dc72682848e2f005c2e38e4d0bcd149e25285610a4d1c2e00b87db02ba3c541d3852905fe0af42918e89081602247fd409d813a3e0c02480e48ddf16a446d45e38bc60bfc3ed45e38a5a0e9c00f8523094a39e2246cf150b4a116c1d3801f05fe11521a1c0170cae1e240154225802e399a104c561020d072625483aa82ef14a4104410b82a2042a059c5611f3102c669a8d4b090a3522029c22517e5005e00b831700a502ae233834280c314bc290405f8a92270202ec3eb06e9008621a83aa802f1c2c7e385e3002e1c5c27b8794802f017c2e48fc100c2017405980ab01620b0c0108017040233547e440b19f96014a031c09f00d1017e17c870b1faa1c5c3cf874b00be0c94029405f9fa6017c02e8ff308261bf434f842502023f6c2098ff30dfa1a7c2128d9d007e040438186c70e2e02c4055805f00ba1bbc24680631abe17f430e813f03920584698810901ce03a468281771a411bbe3778e048e3306540dc406380c6017c02e8cd1085a339238bc3050e171f2c38b87c90e161f3c7e587448e2f1f2c27987c30e161f3c2e2806300c213e47df87be8e17175402941c7838e270a384c24f06051c1e2978da31e1d1a3e68e868f13411c16435830d134d1bbe2da85b70f511b962d385a30b52139c41486d48dc30e646b546df86d2432235fc4a303aa12ea35dc3b909151a9e2e685828c6b437c31a8a8e8d3b0c3442f468593ea2c2233dc44914bd15461f782810aea1542022c0451ba119ae5e58b85173a31245a0466192962d2427d8b428acf16d42b3465d87d20ee42008e0b0105196e20b8afa8cb316ac32bc41d083600aa022c39303aa0114100849d0fed1946582830514f11936593870b16650cde1f7857508090b0606e833705811926861864920ba13fc41f46498e9204dc44084f7107d191e02482008c8b019c26b80310005190e1248e628c83057420e80fe8c7f01d47124637818a) (q (ReplayFast.packedGroup 6 0xcfc29a858480370cfc00d87890afe03f41c4854880370cfc3a58115003614f42ae817308ba053c23189c682e7103419f81150036157405b81730a6a05346cd89c3040209ac02681bc82e703f417c833f022a14d4139829113ae006c1d7840d0aba02dc29e833f0e9603f417c8115029a159c4e385cb0c6a1bec0b98d751a8e34ac25e843712dd006e29a820312f2103429a801b0402075480a401b803608540c689c3049a2052101c0fd04e607ce148901482e703f42b381730b9612c437e83050d5e12d434281f282e71e0485941598962276a08ac33f022a02b42068a1882af056c315411b82b606bc22a4115867e045436a811b083a0cfa08dc115063e0cfc29a84830c4d045607e856702e61b141018a530dae422c07e833f0b961bec6ba82f90bd6009c1c08da9043e046c3c085db12f2144408a84c9098e354a08dc33f0b961bec6ba86fd0d3e17ac01380190f7e1e240ab811b035e21d40ac835712e625645a685da82b317ac00c8da90cae009c29a82af0f1208fc0ac83ad08b108fe203823f06d20aec11d420382e627a40b78357067e17ac01388e90032026407e86c505f2159c29a8a3b02ae09d414882410e5a02dc08d800b2092040451c41578f12055c810417381fa159c19f8173130e257c16f83450d3905ce19f853504061e2405b855d048216241398275080e05ca101c6c5040603f42b385cb0df635d414382f30a7a1762101c20306122502179c54907121622143c6c50f8a0cfc01180fd0ace172c37d8d750a7a0a1c17985d901350bce07e85670b961bec6ba86fd0d3e422c7f2875d213e116c32082f30e091f1607e833f0a6a15241c485828f7705ac22a46e586521b5220ec5eb0ede1e5c01383ad083a118236ac5350f121f2c2c246678b3a1b922a4c6d509ca0a4466b42df81fa172c37d8d750cce152427b84ef05be249a2a4c549113213f451941f383e62c0a20ec41d08f2056422c47978a62101c11f836905d638c433b84a10475186e15c831e8b6716cc30d4115822a119c5bf4765882a3dd219fc015067d152650684ef09fa24ea16fd09f0a92132416f8334867f0cfc27b872386d620f4185883e86d70c34391433f867e0daa391c30f11d91a763b289f6867f005434e414f9342053c391833e8ebb11ac3ae472d8a6212742728f070b111c5e026802a8e0b03f442084fd11191a7638287e302de0d5c38b869d1356266476e899a8d3b1a74186886f1dba218238bc30b061e21e44448edd10ed1c16382868f09fa20f418688ec85e703f417984fd061a28f2179c907124e24841ae82f28e0b0c2c347830f20ed190607e888b158d186e2da85b715950f7e51a827286d70dac1ef44bd9fca18d418289d5126d12de06a8172896b0b6483544458e0a1114187888489473f344b3447791fa0c2c48a421984320c8207ec32501f903fe07f84f716d10636024804d03190c86869832084330c1410c84ff09ee2cb2222c30b0e09107e32b845087bf268c187801511010dae185830d002a219a191c30b13d9085e2e586fd0d3e199445782da81ff254c279895481fb03fc07e821701fa03fc190830506220862190c91709e6246a10cc21912790bd629c85e885df02d405682be843313cc49d421789fe13dc5dd8bdb0b62172c37d8d751c062e2a0d8c8dd061a2aca09fc91b023b0c3442840fd883e04fc07f88e9093a03f408e84b70362085c77185e8842f107c24e85c901fa138c0d8813f01fe0dac1b287c5023a12dc2d68fbf09a623a451483ab088a174a0d8c41f01fe03f42e4849d043104762e4849d09c640cc41c40fd883e04fc10b8385204a14f407e853905ca172420f849d0b5a04fc1b583650056273c47487c50cb2047407f904903620bbc3c082f5060a247c27f8abe85eb2c5458e872d16450bbe2e981c508c103f620f813f06d6085c0fd841f027e0dac1b2802b0b5a12743e287ed01fa40cc6cb413f81fe107c09f849d097a13442e48045043104fe20f849d09a203fc2e4813f043320e4271413f883e127425e84b90a72174410b81fb1c02012409f82f702760bd209fc2ef083e127425c8539097a085c0fd8219027e27d217ac18d0e9103b67b380ec85071eec3f584b881ff0bd407f841f07be14c414184d106d6232c51481fb1b3605547d6428385ea03fc20f82830a6200542f5832302a20c8481089a10b15104649b830512250bd620f80ff0a620bd425d85a505062e3a17ac5310982338c3dd40ff883e0f7c1888797050616b44fa85eb023a1c5c1ab80ff05ea12d452286411dc611dc20880fd0946408429e8a1488ef009c00c861a85eb107c3cb89f52066294c4ee840d056e162207fc71706ae107c4fa85eb023a0f7c1888797050614c417a84770b4228e408080ff2092055c22582ff0f1209d2522c10108ee28e62e586fd0d3e10a444a4717883e27d42f5811d0f2e0a0c29884b909a2169438b813501fe294c0d38789142b36e44ee49f586221d224b9ce0d08523674080864112e62c2a4accb5f09ee253a453c9f512b11e5e20f89e90a623e3c1b5849d0b920a0c2d68385071e3efc8128217043214f43dd865903f604740948f33139e104425181c305ca4122251c3570f2e128c1828a7d0bee2a323cbcdc5142a1bf43cb89f48947229c1868a5887bf0bac250823f11d214c41ef8717027a0e0482843df85d6) (ReplayFast.packedGroup 6 0xe920d5c0cb035507ce38585e309190026724800883bf034c3fb40b383e6139407e801b0c3607c431885c50ac2129414880b30a4217340ef461b8c3605da0f9c1f300363ba434ec2b30d891a162978dcd0d8919061d580588673190419c467b8fde155448b43458a5e092476d8cd71056179a0f9c0fd09ca07cc1a2433997a213fc4c041f38f1e07cc34284fd003619ec2aa8529097e1614187830b067220fa342c68f02c20cc4564830b14e60df4541467b86163c7a0f9c01b0cd615545b581f312b519ae47a88fd09fe2872333c4ef0ccd11de47e84ef11fd0d162728a0908ee13bc3354339868a0ac2199c333067119ae47f86678616245a20fc7c9083d1976060865c85c314f41704665893e14ac7d685248cb714e42744657933a0c3c43d465190fa0c3c186899e840f092410342198432012c0e744e5a066006a25fc55516d612fc1488d9509c9190627e84f9131d17065c38b9f179a31245a1455b89f6239a293c55b0b8102ce059867b0a4d18d6056847c8c63137c4e9462b945613ec50f426f809209ba2e0cf0b1f310f5e2948f68852714d405782af05260f7c13a83d70b0d16fe2e08acf0b7e2b822e0c5c10b862e3210fc52b0d7e087a0f0c21f05220784088462789a2006a312c35d10b10af601583a9057911a631389cd0c4e18920bdc1af02f611a2197ccd7065d106e0aa845d08360ea422b456b815e15aa312c30910d90b1616286248c4f0c3c45242c5858a13cc27c8bc88c2f383c5d043a5874a3a522a6c48108a5081650982050a9a11945c945e9874a39f2265c54b06710dee1bd87370176344a263c4c70992132c6b344c79aa6131c6ad45e78ad614822bec0dd1b8d154e6a18d0f04b635322a4cd9d13f9000e018802f000513565c38b9f08de2f4a260c94b073625b225ecd670996356a25ac45d02aa1eba251c45f10210de64d08378893714e44cb40ff8d5603fa219c465008510861858a48883b0c24518441186160cd21f2c3090e350ece8388a4e8693022c05b4337819a0cda19fc5b50aa50c8605d83b28553030c15442df88ba3c6a160c28d05810b6e013849a85170bb42be428780aa1f72126c0eb1d4108fe14084d4843b0a2c10e40a785ae029a002c195000908662978ede840714ac514418d9a0e129a09fc3491f45042e1948327016d03fe32d8af88037006c1438219047e14e4085813f06420934101833f01fe16dc16481c50b96063437e84f70cca1a7c16d84291c1a04044a3418d93061254101861708260632126c32101fa13cc27f892912a6071416485b70b961bf4332869f049a0b6e1ab84b90982123c0f4861708420b6a126c4291c1a04047e6896882170a1c11f85390432127427485e9027e054416b830304d60714085423f802a04fa10cc287003603f41f28da90a7204fc10c849d11d23e3c2f4835706ca126c16f8651047e093216fc21911d213fc16f8f8f06ae03f420883ff083a159c2e58da10dfa229c31a869f1b3a0c14499441d9f1e12742d685c5070a199c20e43e580361c7c27f82f391e2436a126cdcb04990b7e4858305125d0aee541830516190a1e00d828707ca0b7a143c01b07ca0bcc27e828709263c7c15d861708262582179c3e500362ed409f8aab002a0c1459381c505e635bc37e869f0d5e0aec78981011f9a3c8c5ce84650cd50f9600d84f909fe04fc00a89711e3e0c1449c81c512ba3fcc37e87030d3e1abc36388a90826367478983570202128c23283e50ff2251220ec7530b550e0658f830515350da62a0851c868b02b44f542c597a213bc5ed426f84de0b1219fc01b131213dc5ea42f392c213f45c242bb920a2d92143c01b179613f44c441b185e613cc66f418d971613dc4b0413f803606c40c6801b0576063409f84ff107e063419a813f09fe0c24489890b12120ffc18b890f050e247a15dc8e91e3d063600d81b101fa04fc27f830d061621042db85cb0dfa1bec34f8d75031a0aec29c8f8f108a0d5c6ce884685771d244348317105e21ba0c6c13f09f2063418b82ba827f006c1a28a79027e11140d885391f1e0d5c19f4345827e006c07e8445061a22d444785b70b961bf434f81b10a723e3c1ab8d9d117d0cfe2fb8a8885e7237427788d4840703f4101892a85bf03f456d84fd125506c619081b109e613fc42741b1836213dc08e42bb8b6e172c37d8d75061a236441788d2850f1504853413f8036246427e813e849b215c211411f823e2c4211fc5b50b6e2b32101c4f715bd063600d818c837b2ea418688aa831b05640b9c4f911610566470871b1139047e1828a88822b1d642f3401b867e045400d8407023e008c6bb414fa0c618c204dc3291431006e00d811f067e1e24194809b067e14d400d8de081370cfc00d8129022a026c2f589e9023e0abc1018788823f047c19f409b829e0cfc0b987890aba006c0948115029a026c15d8d9b03423b32058c04d0309026e19f801b02521d2c08a8173004603f40a785670b961bf434f843308f614f417c87950f0226dc04d8965016205646ce4173867e006c08f414f80362ac419f401b881a1b1400d818d029e0cfc2068172829f0cfc00d81150bd6053c1578789037a080e15d814a837b0e3c43a418d871e05ba00dc40d0d8a0ff419f801b031a1e2419480fd15c6261c4af8a26831b006c206833f029e05ce3728a52829f))) (q (q (ReplayFast.packedGroup 6 0x8841c38d55069a215466e80d901ae353c69b828104fa356c6a687410a360ed46c980390fca116c6a18d1901e6075c38b485581b6355c1f680b909b6181434d885490af0594696438781b6355c1f688570d2a1a4c2ff8681070e353c06980d90812343a1c3c0db1aae09f46a688591a1e21746a8884f070e337242ec835086e133242cc0cf0a2e337242bc0db1aae02e420083b91a1e034c5de8d4e8443036c6ab8d5907da088468780cf01a603446a78bbd19ba34dc06d8d570172000602a86950d2217fc002800100d11ff606d8bbd1aad088606d8d571ab20fb405c80730442348c02b819b0d921ff242ac401108f0ef41c28d508443036c6ab8d5907da02e405788551a6e035c6038cdd1a9e00bc423822100cd211e4238cdc8c7f337401780551a9e036c6ab83ed01720ee432e840104ae1a446a6863f0999215603980db1aae35641f6885710aa001242bc0db1aae02e43fec5fb0d2210041de8d51070e1ff466e485580aa01c466e42a19a320fec6aa412b8256348a06fc2a10375036e07080d501b6353c6878cdd01be213e11b84d68e6f39a469643fb82c2059469680ef20090e0e14a8d4c81bf037c69b80d51a1e03846a783fb1a320e241c144cd85fe34b21fdc5fd0c12098473043f5832a30a46ac43839aa60e0c6ad85fb1852356400881231a450e0e06d8cdd01aa343c01780b900d20e246a983f9070635640708d4f0502036c66e805501aa343c03980df1a6e02e42fd83f50d920644696438381be34dc0ca80d51a1e036c66e83fb01c2353c1c18d5100aa3d542ff8eb68813136c66e43f58bfa18242fd83831aa203846a7828101b6337402a80d51a1e00bc03980df1a6e02e41fa86c90326348c39b83bb1aaa13340b0832108111cde041825708130bfc6a643f587f20fd46a98d5508123e921c1c3831aa60fe40708d4f0502036c66e80d51a1e00bc03980b9109e08dc39b484f81be34dc0ca8191032635646968d23034a0c944ef4847846e353a41fc86b1ff51c1e0aa8706907b165400a482f9fea138a38dc30d10a5086646582188ccb2d641ef42f185e2199426842bd8e362ad415e8e8a8ccf0c5c15a81290fde1b1452980d50c850af618b883d057a14d43f786c50cce294a3e1c24104e90af65ec883d06222b841898315062e2f742de82bd178e20fc5eb882f0e1e1b6442388df0f8608e482d850f091e0e645eb800f168a0e6c5d282db05e91f0e41e8539132602da007c7c3001d211e1868ab4907f14e412485e6857b20fc5ec415d82ba0af2420c9a1025120fe27d8984907b2ad41858a22907304545b5480f861a235a3c7c01b21851c36235870d0a39186e22683aa85cb0b946b642cd859a2ab22f4c4170f1d0a2673b8288891b15c4201446f968a2d248438b4a83db045457341eb83da11bc0f58e8d135111be4bf81eb143d0ec61d8885486db3fec52d4219893e0db42d681f304923b6c2f487bf1cea3c3c30d8cd7095235cc2464207882e11bc752401f8a72127c465824901ca081c00f82188fef0c941d247ed83f207dc0154003800601a23edc3f70fb51ea6061806e89433f5c250849f07591e8e68f849f1fad12fe06590088793016c03c83f10c2907360e685c9097d05de1028131029f0f240a78b88822b07f400a81d70f461342088c5570a5205dc41280e10f5204442cf81148f530ca43d447eb9e1e169c02c41b3892635ec0d986b30d1a15c41df452182aa3f142ce8302874b16b40f9849f086209241b683a50f7e0a6c7878cd70cae35cc4d244b7809212dc1ec8fc484cf1294290826703f91f8e1de8d8702310b8637e86fb0d5e35d417047dd817e184a3edc0c504fe203a3eac3e9076e1c02008c6230ce610b41fb80112005185e01a80691abe030c69d43c9829e185a1e3c3c707911f2605a80ad05851f167c983aa8f5f354c1fb8d588f1f1194459475d874e080a2f3c49f0bcd010e1ab8042890f121c77a90868eb32364557810516cd156e2ad88528ea726442788bdc8ea304144ab474b8faa1472396c85d15451c6e597830515691c2e6d38b068e0b2ccc1828abc8dcb2d2c1ae8b6e8c9b3c540fa801f0fb6277c0d4801688ef006c0b9845f0c9a11dc04a864300463faa23bc4770c991b5678f830b0cd519ee0a883028c9b04c4256864c8b2b14b422f90610b290d0e22e89b9068504c600d81310a5e05cc324c2490cf504c6324801b0c3605cc0e2813109fa13e425686a51e3d1afe355843a8b2b0e9c46d413186260c5443586c5011a0ae4071859502624042355c02920e519ee4c986c48ccf09244c94649895a175e0fe80b283bf349414884de82e7077c324817283bf192400d85d71435024e1248ee9039e0e9404987bf03bd195e124832e8c930f9400d861b09f211141f28477880e006c27e84ad12b6199c23b42e199a60b847c541f3874e01642d281f28c63195c18688630cad186e12485e39e5e1b122b0cdb31ede058c3a843e5895a0f92254c249020e158c19743e587ca0c141f2801b06620c2432443e587ca0c3427e890909fa13bc00d81bd1e3e19ec0fe43e5803606f427784f909fa20fc185885107ca175c44f43e587ca15543f781fc87cb219c15a8129096e190a1d9c3991f1506f60de84e507ca02cc27281bd0765109e1ae8426891b12943f641bd8166006c3a484ef037a04dc0b943a58952) (ReplayFast.packedGroup 6 0x86c37b81691a3203c4027802b0876078c6a18f2b1a99086e000825f1a8601443df410f89b617f4304802f000202e42388039010207fc6a181611a5a01440b487bf021e34620edc0af0f3e353c056877d1a1e035c66e80010b4616a406d8d57017232141de821b1a5a34c4238816904a6097c68c8d4301e2013421d81db067612b4337421b815a02bc3be8d0f01b6355c1de879f1a9e035c66e81ff08e1084621a821083ff00042d385a30b52321412b81fe842320d46aa41ff860235320b8ccdd09b61ea468780d31395051e13e80e385f63532051c3e91aa9021664285d2807b0fec68c403b842234b2000c00101b6355c05c803d1aa60214687814701b2035c6a78d3702e235441de803b0aee0b4c34a86931bfe1a04304811901c6131c21a80a282e30e4c0a3c0851a1e00f46a9800119ba03cc0a380af1a6e1e7c6a784db0bfa1824130848a828f0004057803d1aa602140798d370f3e353c66e8d0f02e20ed400080851a1e036c6ab83b91aaa0ef46a88729015e00f46a980f31a6e1e7c6a784630d2a051c1ff8ebb07ae272c4b083a11319051e06d8d57007a354c1f58bbc81e7343c66e802f0442182c319868301e503d669688171aa903ce06d8d570c6a10d407183b91aaa113469681650322051a071c0b9015a1f94040850d0541021606780d319ba353c28b80db1aae000401e80d31a9e17ec33f86d70baa17946ad84c70aa101f6067835701b60e5a01ec00108c6036c6ab83851aa201f468780cf01a633744e58d4f1d6e15dc301803d0da635543f884c30a02140c258801b08ee1bfc1f28d4309be263c045883880fb0e146a880db1aae02e41de807d1a9e036466e837501be02146ad40df87de1232042c0010bca277a03ec001070a354406d8d57077a01ec642829d0aee0e3466e80e3139602146c4803d07de35546ad87f10892134a000c0db1aae02b40578d5907da00042428d3701ae1df406e8cdd1a1e353c03e808581b6355c05c884f0aee3cfa03ec00100fa354c05680af01b6355c6ac84851a6e1df44238d0e80fb02b405780db1aae35642428d370efa343c06b8cdd005e03746a780851aaa037c1da83ff077a03d46a88d5b068e3eb414083ad00fa08dc3dc407d9aae0ef46a88d4f04be095c03e8d431a9a01440eb83431396162442840df810a355405680af01b6355c2428d370efa343c03980d719ba015406e8d4f07da037c129825f04ae350c6a682951dd6356c28382810aea08fc77e846d1cbe1a6206fc0ad015e036c6ab84851a6e1df468780d719ba03746a7848b02e2182a042c0db1aae121469b80dd1a9e02b4057877d1a1e035c66e83ed06820ee404286bb0c16181c6ff866d0d5211941ce408581b6355c1dc80b9015e094c12f82571a8635347758507073e1a0c33685ff0d22135c15184028003036c6ab8d5907da03cc6a980011a1e021469b80d701ba33746a7802f01be35541dc863f0cba0a7c7d540df81ae337401780dd1a9e037c06d8d5707da02e407a84011f561a4c4f986090916094c12b838281eb03746a780d719ba036c6ab83ed076a0ef40ff8d511a9a0d1c1d6850701ea088432940f584ae09f402d823d1e56072c6a1878502e21f740cc819b1a5a03d469141718bfe213a042c07300b6036c6ab83ed0172065404281ab0c2a088466e80d90aee353a042c0df01b6355c1f6817119ba03646a7827d1a9a1ff434986810c1202146aa83410772086c266408581b6355c05c80af0a3607fc01c8d431dd6094c17f8857010907fe1da83bd0e820d1c6a8417181be036c6ab83ed017200bc110860b0d2a10041da83b9077a35546a883470e82353412e817100fd037e06d8d5707da02e46ad80df1a9e036466e81ff1aaa0ee41ba840083ff356c06f8d4f01b2337406e8d3700b6036c6ab81ff066e192c1bac2210d290cde06f8d4f01ba34dc0ca80d919ba036c6ab83ed017215142a387e31aa2088434a86b7080211d41da84351f5908862ff84da83ff337469b807301b6355c00285fb09b5037e039805b01b6355c1408575066e06ac34a8d37001b17fc06b8408800303cc6a98d59000235540698d4f019e337406d8d571ab2037c0068d5081bf0fb401a83b713663eaa006cd5500f2034469b80d31a9e016c06d8d57001a353413e8577035500360258d5501a234dc0698d4f019e036c6ab80af001a037c1358eeb040607fa06fccdd13e62fd46a1400d832a016c06d8d5707da02e42fd86010c0a003431d869b01be1012000c0d11a6e06540698d4f00b6036c6ab83ed017200042fd86050bfe19cc34d86130442100419b8d4d06760ed43a08d5a8003034c6a780db1aae0fb40008bbc8443036c6ab80d31a9e0cdc6ad83ed017210041da8fa1080a15bc0688d37032a033c66e80ad190a0dd4375842d0986348c817856b1a9a175428c86b908ea10d452f83ab0b56009c2e381208003034469b80cf19ba036c6ab80b90d2a37fc00080d31a9e033c66e80db1aae3214140827d1ab6353428d8221075a0cec7c986eb0bc2130c529422181a6353c13e8d4d0502356c0678cdd01b61c5c6ab40f381b6355c6ac83ed04420e1c6aa834d01e6343c06780d319ba353c140827d0ffa356c6a686950e8217fc38bc08f079e0a546a889f300d503ce6ac80db1aae0fb4079860b0c1e17fc34d87fd1a9e036420440f39ab2)) (q (ReplayFast.packedGroup 6 0x2ec26d80070c02356431d8718807b35341908d4e804f18bc7a04005990a001402783c7004d00e626d80bb1d2d009e0028001081e00e4687802702c202046a883891aa60cf40998cdd09b61bdc2fd82530ce63ca46ad857f007a353a01cc0470009009e02780050002009c1e5820e804f009c0998cdc804f343c00280811aa201f401380390102001402780010106101c250903c804f136c2fd80270ce60194002804f010235444e58cd9017a101c250857f0b020eb46ad826704521fc46a940bd800a0004041c40f076a11c412982e880fb019403e902d19b101f600280811aa240b401ccd0f09b617f430480011a8612c403e83b5080e11c401c82530aa6248c6a7407d881e06f42b78504809f048c0274047808e0f640c18084809f348c6aa80811aa20014099838919ba354c1f88083009e1aa43088d0f0cf2272c66c8d8f00fa19da041c0050712354c1f8813319ba01e40408d51085a356405e81610106033e02b80010186064c6f485fb0c5e1b2413d80b703523d0469640bd800a0e246a980811aa204cc66e8035015217ec33988071852131a054ccdd00da136c4e58cd90cee343a040c38f000901f60bc807c800f032c01784db0bfa1804304863b01023d1405e83b501e900166ab812f0266048c69b8cdd1a46001c6a983851aa2357c2fd866d0152356403780051a5902a66af86050d36180431d80cb090a0fb4153870102c202a2037c44103523554004c0f708f900166af85fb03260154065800100ea002400286c91ab20fbc06440099abe180431d8193000209ec25f848512a23562003c12f1a6e048c69181930266337402a8d5701960fac154842d1ab2033c0378d2d00ea02340038d4f0012343c01781650dee0c1c0db40078002001c064c7731ab500260998cdd025e34dc0918d230326355c06582a9085a3564067806f1a5a01d4046863301d60d5c215842f000200243d485fb0ce6188c6f880d11a8600cc06b8d55079e0d1c7848fad089203247d140d78682201c14384c505963df42f887b712ad034633b81611e81023666e80010bfe0232037ccdd088206a46aa80d10bfe136c0378d0f139633640bc867681a300041e4827b016d033e0998371072d02a600083b5077a083c687408d89b601bc68789cb001333641ed8008810704bc69b407f869611ea03ec1971a59013e70b84da807b095c12f8d4d022a350a01dc0c11e2e0202006c1271a45000601d8d0f019e33740698d4f007a35640068d3701b6355c05c804f00023532027c055032a12141f6807704fa146430981ab0c7617fc0dd82a50f51000617d8000807700f46ac800d1a6e065406d8d57090a0fb405c807d08021a5c31d81b900fe34640068d37009e02b40b08165007501f606d8d57077a01f46a8407f81b6355c01e8d59001a34dc24283ed017200dc0b6808d1aa201f41b0808080fb013c06d8d57076a0ee47d68d54801b00f46ac80ad015e1df406e8d0f1a9e01f468c800d0c6601fc0ff8d2d033205a4074814280ff003430580ad015e1df468780d719ba00bc02780db1aae02e475486bb010635446aa83b51f59003605680af0efa0034687407d81ae0374027803d1ab205d469681991396000405680af0efa343c03980d719ba00bc06e8d4f01b6355c01e8d5907da051c1bd40719c263aa2027c03d000216a406d8d57086a01c403e8d2d08a6174422d807f1a1e05940b48d371a32035c06e8d4f0152013402789f31a8609e46a8825f077a23ca054c001086a01c403e8d2d00fe343c0b48d1901e239c203fc001086a01f4696807102c2034469b81631a3203c472d407d85fa0002038c0db1aae00f46ac83ed017201c4687807d1a6e035c06e8cdd1a9e038c0938d2300fe206c0798d2c80ff00bc02a80730c6618a42ff860d0152135c14f807e81e703746a780d719ba07fc37b40e3807a35640008199033634b469182ed034901f60388d0f01b6355c01e8d5907da000405c8485032a0a2c691808d1aa201f401e8d59085a0e146a9408d877a0d843e3407180020a2c038407d88e61af431e81b880e3036c6ab803d1ab2034469b8485019e02e469182a70c7217fc0b8403d8002036c0878d3701e6038c6a8807119ba185c2fd862f01f634b4046803d1a1e043c69b80fb1a5a058c68c800101e201f472d40fb81c6354406d810f00e2337430b85fb0cda01f40008d57015a03ec0af8803042100f60718d5101b6043c0388cdd0c2e17ec336807d1a6e00046ab80ad02ca00f46968d5501f6057c07bc435106901f60718d51021e036c6ab816101ee01f2090c38d1aa501f603e8d2d02c2038c6a88001021e34dc07980db19ba185c2fd862f011b18d421a828b028a03ac691407d82c2038c6a88001021e34dc07985a70b4616a406d8d57017232140908cdd00aa185c69885ff1a1e034c03e808d1a9e0c047d28d4d1aaa0fa4309412182c2038c6a8810f01b6355c07bc0d9019e353c68783bd0f8e183c34d8efd0512356a071c0e307263372079c1930516348a01ec16d0079038e0008065021e34dc1c28d5301e6034c6a7805501ee348c0c980db1aae0fac05c81210bfe184c071412180ca05c207bc001015a03dc1678120821f076c6a880af0f3e353c056877d1a1e035c66e80010b4616a406d8d57190a136c2fd864f021e0ed41dc8d55068e186c1d68d2d0a0e) (ReplayFast.packedGroup 6 0x189a001c05d1e3e018c19a801f123607dc24f80590a5608241928ab301da28fc105800300cb0c5c17c405d80ba018c19a8abf009f3c7c24f852b00ae2a5453c8aa1009e3712031c5070035015e00d8f1f00ae139402d8a89134e01941988063157e29e4187837d1541019638f8f1f00ae016c27240639e3e015c272805b00bb0c5c38f405b893e01640fb81f91dc60ea4015405788b6399478f404f882a0b82025c20b0001011e47782cc807f024413a403d96c61c4c4f3894f003613fc27b8b61026e2d7a01bc9a10f122002018c45d0e0d009e36a9028801b18ac481400980120af2005c0150761002626484bc800f24d41828910800b02bc1478d388003009c66e8005000e34dc0018d5500020e241c28d571aa2031c6af83b70c0a1a6c06f800b1ab500160038d37024e001c69b81391a46354c0018d55000a346466e8031001200dc3544009807a33740048d231aa610b46ac80071a6e068c0028d190062000c6aa8d53001a355c06380690bf619b4803850c801b354c0038d37000635546c4800d086a0f542868d0f04421a0a01ec0051a32337401880091a46039c0018d551aa60d041f880071a6e354401e8d591b1210d428686831bfe17fc338880700da13c41b1400d800e34dc0d18d53000635540008d890902103c21a850d0d061f2c6ff84c7100d00260028d191a46039c0018d551aa60fc40038d37000232141da80091aae00346a883bb1a1e009c01e8d590346103c6c48481096e350c43a8cd9050a12c400d897e807700fc74180378cf219f46c7860500c6298a013c00701a100366918009071e355a004c3b5000635540038d3707720edc6878d510096112c22181611a5a002406380648013001468c80071a6e04e466e803100d2009c2fd4007801200dc6ab8485000635540068d53000e3544027838d19b9003600680071aa100360018d550682002401b8d57090a032c1f983b7009e100466e8695007637fc02e4007806e001c68780091aae1214065819500020e4c04686390d2a00340dc403b80fa0022006c161008e3b3a004c0091ab1001e0028d1902da001a004c009000635540068d5306820fc40028d1900020e3c1c98d5719ba032c01880690bf619cc1bb8773098d00260018d55001a354c1f8805b00f2001468c80011aa200241ca8cdd01863acc6f484c70bf60fd4364827b016e06a40d68d2d1a46058c0674009801a35440018d551aae0edc0658d53007634b40d4805705a61a4c340800880af00042bb85711a9e1fec6ad403b800635546ab83b70196001468c80010076037c064403b82c60644074803f0d2a1a5c30f863b02120c146ef400d800a34641c28d510712355c1c68cdd1abe17ec317866d00de1cda001c0051a32003469b80031a1e05b402b8006800700ec0018cdd1d5e01ec00680050882061c22e8f0a8007015c6ab80031aa201ec0068d37000a34646af85fb0c5e110439b407b801a34dc02b8d570196001468c8d59032a121472b80031aa218e42ff8d5f19ba04840018d510c7217fc6af8cdd1bfe356403e850a80af003469b803787120202006c0051a32000c6a8803f000232140068d0f00ae0f2c1c4840f1aa60e5402d8cdd006e02d413d80831ab64054263822907f21cc4759809f00f5020e1e5857b024a06047ab83ac80f733746ff867d0c2a1814062806d1a9e09bc66c403780ae0e246a980031aa2001468c8001101a1cec72a8d590f5e34b4691842d01d200dc80140578002015c0d080b680af355c09c80031aa233746af86030cbe031c13d828d1a9e272c2bb82ab060e18da006c00d0272028a006c073000a34640938d2301ce3afc6ac819b00ae1cec13d83891aa61ebc216800d1bf1015e0938d231d7e35640cd80051a32039c02b80730006354401f80011aae001c060816100f60fb46a98815071a09ec6eb80a880f70fac01ed003085a00de316867d1d05000e0028d19006e343c1c28d53071e355c00380c102da05a469b8d2d0272337400185fb024e348c0088ebf1ab100de0258001079e02647d7845d00020f3c7b28347006e0eb201dc3d307a2021201bcc850fe9003605d8064800f00ec03d8051007a33740038d4f139638a412980bc800f00f406b825319ba00ec0028d19010603a4696800d1aae00dc01c83b5077235541a3861b1ab2001c1608d3680f700ec1c9800d00f6035e37b8cdc817b095c70c8d4c80f7094c03d8001017a248c2a94083807a33746ab80c1000a346401b807b0006020c37b403d872600ee6ab8d511a6233740028d19006e04843e3860b0ce237fc1de803b067a0464276836280770fac01d400d801a00f409040d1827234da01ec56f1aae001468c803707d600f46a8803b877a00ea01ec393001b15bc6ab80051a3200dc66e8d311aa2136c01c85fb0c0a0ed41dc862f0d3635541c28d53001a35642208fad1a5a10d40ce803d1a6d00363258011001a34da05eccdd1a86353c4f988a0800f001468c816d090a001a051cd2d19ba136c01ec5fd0c12001468c816900021ecc3ca803c810717f430e8e9c810302041ca8cdc810302046a980830bf619cc000838f1aa208a46ad829b034e02da041c0c3000a28dc68c4081872a337406180051a3200c469680690bfe001468c86331cd101f6216812a80cb04e466e404f9abe389c3ea4047876a0f3c0518400800f)))) (q (q (q (ReplayFast.packedGroup 6 0x4ac0608335119604bc057801f1dc6027c3f640c1825604cc02481310232094c37e81290f361a2403c80730182128c46588131dc21f5a060c56f025e03043e9412f8aca018612480af00c104ae09981190dfa04a4095812e8267012424f801a825f10c419a412b8dfa1a2403c807302563b84099830d025d04ce2518edb0fad04be2188732825710c44094129809204c436c807900ee3bec2898591062e208c3d385390b5a1abc03a8079087e20241868fc50e79046602481310dfa1b6403c807702523bec08c831710450466095812f0eb641b408c412f861e0c2c83687208257012427281e90db201dc03c8efb02560c5c3bd412b8db23bcc344865500f201cc03b82650aea0c2c1e08782825304a420887708253012409881290eda1bf4357807500f204ac3b5876882571bf4344875d0e9a1d8a094c30b2081049e3c38ed70f19049607e80488243012400d804902421f04091c0fd009d04863bf81210e4a232c3af4121861a1dfa024c7a100920c143e6411d9dae1f7a08dc22500b10466186871c80bb14bc3244049862e01e403a8049103220143f48ed70d6a1c5441d83111b7e1ec2024c0491066017439c845d062e20ec00a815506220c4c0e387b10b7a046441b89510f75046641d807900ee416a024c7a100ba1ce420d815506161ddc12486851e1e129c02487be822b055422e807500f201cc03b85d3189e315c60486c50e82034c06a858680bb0c343d0404f8262013c02e8477022a2b0c37e8119023626ec09089bc82371abc23b801b02e604c408d803101fe2bc208dc6af003605cc0988121006203fc57d411980ba013c23b813115e6048401e40ff8ef2046c6b5405d8262013c00d8173022a26fc02e803116150176027813108ee2bbc21a8af901fe36b4561404f88ee13f4027894302e611dc08a876109f213bc00d8249006204647f986fd0d3e104c37d85b500ba0b1c182830314ba17e40514119966e04dc59c404f89f213f4277811906ba0474182801b02e600c4090835d009e249487d8b74824316d46e58e2e823b04542fb88f68233006c08a803d02463fcc18286fb1aea254c027811d0241013e00d8209026e013c08c412396a62d5409b89e2824327c408889ec823b380c4f1411b82820e643f54119860a13e455f4115822a04c412988e502620c3c18580a304a60c1c870837d21d90456185801b09f20444068410f86320c6a07bc0f70401042670e827881f721c486140f7805214bc255824701eb0eac29240f38d620cfc5c940f183aa191a076c291207e09ca075c4f9057903a6157855f0b09018624f80610bce15ac33240e38ba236d2031c15500c503368588aac817f344406680bf199d037e0478014815f086418b80ae8157246c08e80ab12360c1418b893c8157246c055897d131a0c14098893c8157246c352898f0156040448d80df12560b242de80e903d242b433186ad11962624071894912ea126c4b590f912a903a646589890a72038c4a4897509d2126c4c1896b12aa1254233841507363a92071d06d12fa11dc4c640df81fa2632055c91b136a263405580fd125502ae48d830d10a207144c6813112fa02ac18b898e8157246c4c6897512aa0c3442880ab12920c2c4808fcd119625ac8788988815726342db85cb0dfa1abc34f891b12ea2554186885108be02ac0c3815512d500e61ab8626805f00bc01c40db8a52209206bc5b30b7d03460018abc819f0a6c14940cb826e199a064c17d0c85030e24f805911961e141d28ee2817b271456c40a9817a0ad41e280a8817b1fbc2ae80bb862a2102054c7ef02520a6c18f856d071e1342051caa3015202ec05e8aa1056a028c0988a9b16ae006a051c91301462a8a060c56f0412007c02c821900b63eb47c740bd922613fc55140bb817a293420e80c1153602ec84840c1919602a205dc0a901762a7409b80bd80362a8a05dcaa309ee244a05ac32b065a00da057c4a30fed02a655180a9153a02bc2798aa0815f19443a181311536023c05740a990b602bc12c80a90a563e3a057c0150ca102a61ab8aa5007a3b7454040a389ee2a7204fc3651f1d025e15787c2811f14a42d6849f03da3f14178408d80b6007a044c0bb1e7a1912042c5410e19020e370851e81032d6440e407d9b7a38ba03dc2911baa09ca036ca6f097501a66e78e192071002617c8008802f116c299806900da005c1d1816b06a23ef2037c1eb18e9005e037840b0d8a01a403680170a2901be299845b07c601a400b806d002a38b404b406d8a66116c1d382d103a2077474a852302ba056c2d28559024a21ac228808906d901a603483a700da11340b5406d8a66005c03483a700da092c0b5806f0a6611e443585e50b0501be03483a708b605ac1a981af0a9901b612890cd203501a6299845b0ba6166c17f8ed0802f14cc22d80690236174c011806d04f209cc0478241002e21ac2c3406d80d214cc22d85d30b36236c0f9811b00da0904135883e80db008c2998275011e1b143c7406980da14cc22d844d00de174c2ce8023035e0c0c3cc808f081601a2004c009000101be036844d0a660b5c0d783030f321e24047827908b61dbc81e406d83e605ac22d8533063901a6299827504f22654122878480c71bbc181405d8be212bc21140579056041a001c0571e3e018c19a849f00ba016400182191f5a) (ReplayFast.packedGroup 6 0x104c15d409f862e006c00181631522293c26790448107012c2e3804f00ca01cc18285c7062e1dd418b869f084a04140418b17099e2272041c3170036058c58c84cf114501ce2d7841500e6172c37e869f007300e42114073882a0c5c00d85af0b961bf434f86af084601cc04c80830a520c1406840838b3e0c140018a830aae020a04ccaf5161a11943a28d6a80e70c5c1c040658b8e012c02783170b5e01cc03284150132172c37e87030d3e1abc363842306ae0e0420a801b0a5a03a204cc04b0b8e013c0398065082a16bc2e586fd0d3e108c1ab809880cb0c5c00d8065013e058c093409f803601942cb8a91061a0b8c46140738b8e012c18b801b0a5a019402785af00e6172c37e87030d3e1abc363809f1a2e108c1ab80cf01d30aec2198158819f171c025804f062e048204fc5af0b8a012c2e586fd0d3e006c032809906ae38346ce84f316e901ce02585c7062e006c03285af0b961bf434f8a0f06ae01cc04cc627009501ce027838080cb167c2d081f50bbe3c52025c04b00ca0344039809901d22ab204cc099123901ce2e282bd123a13c40b48aac80cb171415e804b09ea2472025c04b00ca027c4bb406580ca0c5c81440658096033c0a5804b00ca171415e85c70b5e168c03984cf1126055c27a898a82af14fc24a815705921b8c36d8f8909ea13020abcacf15aa17a4562414b809615bc032814b015e0c3483688648297052c186801510c9052e02580650946033e04f871a809701940258b6d02c600241b3404b80ca171415e85c70b5e033c0558ae917220b24209804b17be125437986691b5d012e2e38ae90156171415e821f0095033e03280e902d101960328097862e42c2032c0970132255c4b182c900ca171415e84910b5e0d6a04cc5c509e20af204bc5c5057a171c278892c80cb252c2cb830d0832214a025c0650095023615985d6806f16b46d8808c803307b417840178b5a3fac00b849f0011005e3f9800902ea0f3402c4009801203a429c89df08f6005c2f5801905b6026404b8950801300243f9853900da05ac6d4814b02fa055c0c080cf006d0606288841e82fb052c00482eb0b5a11847f5414b801214e425d87f306ca01b43df85eb02a20c0c135824102960de2004c5a7093a167c2d6834f093a03a452981790a72161415b821d13ba006c00440e9865214e4074803682f30f843624175893e035e77182f4814f029c58783051509029e54282bd16a605d45c1830b13f203f406b830d117a13940f482170202071405385ea82eb048c15e415f893e057a0b8cb0702ea05c400d4175960e24c457f4171a1da232c44a416f816e1f2c69e4169862e14540b1c49f1fae0e3c06d415f8b5a092402c80af089e1f120aec8cd1b39012602485ec82b701246ed414782c60932076d03b01d9051669482bc8287381c21c413996962cf459d8ee5167d04ce09c839682530d5c3a54121a16e2a4205ac115024204a45d68115024204a405a8535117104be5f08e2e816b04540908129016a2e7c24182bd09e225b205ac317016a049414240b58a2a149c29880b51a4e0af44b682f900962b52094c3170252050c09784a30266050c094812f015e006a097c129025e11dc5ce412f825e006a0a1c1290286290c09780150c6104be2f986e903c211dc17c812e828704a438f85ad1aee04ce2f78796825304a4456412f95a62e6c02589668253006c0e48127a16a2a52090c11502320484093831702524204095c8cb003504a608a8127062e42e408c4127822a0c5c4394125893e134436f8fac82430484185811882430484528811882430c5c08a411d8a56127c03680688233126454b411597622a6482981151392006c251896f09fe13dc5d781cd174d04560b98ba10c4e0d5c5ae85f716f50306060825b04be3242060cc7104ae31ca054c56f0986155400d8502813f171427a82bc80f31d4448e407789e602aa03acbb312e2082c56b405b91ce238c2a088ea8093012407e805b0dfa01246b7804900b61bf47f987aa80e70234109405b8232016c03986af00ee01d404f81f3024d01d603c80750d5e3b5c09387d10f060c34018872680e701dc0548077060e1d8c3ad807900ea1abc76b8769024e0c342ca871c80b701cc08a807900ea1abc08c8ed7076a016c093804909ca06f401887fe80b70ed403b83050d5e049c3c9805b018102a6183876680e71a2403986af0152049c03b830706121d9c018872a823301dc1828786822b01dc18383050eb502a603b809f860a030203bc1210092049403b85b70b620c5c3da40778092172c090809f00ee02a408c811d022901ce03c80730fc104760988048822b01243c98017061a1cbc21e81150836006a08cc6fd0d5e012403a8079026204743ff40a9809204c441040778dfa1b6434480770231027618980ba80ef1bf405486af01be049c03b80170f7a030203bc49f01be16b429885d300ea01cc03b809d04060d5409480f5088e3422094c2030092037c04e84e5049e146c549878502de1e8c17f807500e6342c0c68d0c824f006c02441198f3a1d1c29c807900e601dc18687350946232c3ec88310786144c1ab84951f1e1cc2060c07500f2049a04fc121024a0c5c37e81190252012409886fb1aea027c3d6881f104616dc12485d9209e14f46978730813f0124098811904a61bf4094879b0ade)) (q (ReplayFast.packedGroup 6 0x329c02081d500fe03c40fe8ca107ce304c01189c280830104002803d17ee31cc11a80aa8083001401e8bf70016329c26185711956137465183970082031c002807f18e608d40c785fd0c1201bc60980331d8e25ec652406f8c0218ec0028135027604b46158c6318821f940b683ff054d01060028c9f007b130c005803d008215cc2bb8ccb09ba32fc1cb806f00ff01440f3406f846e001474385ad0b9a31f40198ec7198a25ec60e827904be19ac0f54041807a08dc055403d80162ffc2bb80050b9e16b42e680ab04662fc40ea81e701e207f402883e717ce270c5fd802385220ef407e815e801b13b4075400b804600142cc85970b3a17342cd8389071e002c01e806f008203a4261800d04f209cc06a810b092e2784046807e801b0e2401e800d052216b41888026811b0a4407e820480ff00146008cc1195211fc663400d871200f402082990a7a008c2e6808d1d0a00343aa807e801b16b40068781144213e4516400d8b5a0032046c04100de0e2401180050b5a00e42a5802703d60cc418f8c7317e231e462e8c7118fe02e406a827d00aa08dc0ca83f702b601fe00280c11826303412a8c1080830e242d685990b2e0102037c3890b5a16642cb8c29008313840f8403d8b5a16642cb807e8017002c5fd804117e100be002822f045a2fda011c5ad03e2008c1c4802f01fa0bdc046402f8b32165c366838b09cd008e0118cad00a200142d685cd03fa1aac75c836f07aa0422011c5ad03fa2fe40028c9f04a616b411b8eb71e3e02ac2fe85730c1232dc011802f01fa25fc4ab835d061a252c2458853012a3052017c5ad1e3e07c42ce89fb007212a400d4023800a132a005c035006631da002c02f007a001406c80dd01c2034c1cb800b015a0b740378023011901be2d681fd03d601bc5f88c5d026a04b405340ad8b5a16642cb85cd023e044c011807f89ce07c2005c0d301b202b42d685990b2e0ae41598127021e07ac5f88c0d03e23c7c2738e0910160ed41858470800b00f401785ad0b32165c2e68157000a2d6400581fd057e07ac63c810f19b6139c03f400b8b3217340028b59005e16b42ce802303e2346c1a24005805e16b400581f10d9a055c00282ad0f9e0ca42b4400b807a002a03fc5cd057a349c729403d81fa00bc2d6804f007a028c4b8830b1422008c27f8bb4807b00f41ab80390ace16b4027859b00fe030c1fe8da1029e02f4541830d016d02f601c85670b961bf434f80bd1e25030e01c8397026604f46328cb3090a1b5c65a40bd8072159c2d6804f0b9e166c1fe8da108c6053c235845302aa1d6201ec0390ace013c2e586fd0d3e00f403f85ad009e00e42b385cb0dfa1a7c2cd85f71c1a10a45418b73020a02de4d788ba80ff00e42d6804f16a21c445b3403d8b5a00f46ce8b7c805f16642e6802f16b201fc08886f1016e037406980bd018603f42d680270072167432b40c38b9e16b42cc85cd0046256c07781fd0fe206f40cf8524817b16642e6802f16b201fc08886f10b5a023401180ef03fa01bc06181350fcd02362d68f1f0e0a0c141318b2880ff00bc2e785ad0b2e166c046814b00460ac40fe81eb021e070462e8cdb0f1631bc06787f1017a036c63e807f090a31fa0a5c08d0b3217340178b590b5a052c0f8810f03be058417781fd03d615f4378848118ba31fc2428c7c82c316642e68b590b3a0acc1a2410f85ee01bc159810e829716b44bb8bb709f62f02046c02f011a16b40118161080e175a046c5ad007216642e68b590b3a0ce40a5808d068a175a0a5c0390b32166c326814b0dfd05862d680230bae03be2e785cd12b61fc413883dc805f006c017800b8046002a017c163005e1b12002c5ad0b32165c17782bf000a07c2017c5ad015a036406e80e101a60acc09381eb18fa2fc462e8c0d03e20dfc0178d1f02be0ee463d402f981a136c2fe86090b9a0ed411d802f0fca05840b28c27189603bc66141638b9a055c06c80e101a6058c68f834d1299058e2e785ad0b9a0f8c0b180230d4e07f40f5817f18fa31bc5f88c7b181a08bc1dc894a82c7173c2e683e30b5a40a41298f1f02be1c140b18bff091230720b1c5ad07fe25dc27d8bb682bf16b4330415782220a3405b414f8b5a0814027814e829716b40bb41278b5a1f3c0fe406f8b5a07f4037411f82220be42d681fd18ea07ac01c8842822327043e440e98b5a07c2067c5ad004607f42bf84070bae0af40f58c6f09923202061c1bd08d1029e61d8373184d027e1218b591cc5026604589dc8087105423380431c1901ce0bc8da90012007c06184d08073006c039831701f60c9404c8073062e058c01c82d502be1d2204cc31700e6127c29590330972030c3a4408385aa1c22039c31700e6020c013801b007214ac24f85ad09a240cc03681d90406386422782e31f59020e00d88cb0412274a039c111003501963c48535135a02da025c173062e056201cc317007205c4182804b0072171c027801b0b8a29cc53a816309e6034201cc04b0b8a01cc2b7803911de012c18b85c7009e00e41c0804b0b8e013c0328039062e16bc2e586fd0d5e1a7c0418e0d060a0262041c04b00720c34039856f0baa02d42e284cf036100e602585af0b8a01cc2e586fd0d3e00e420984f3014d01ce03285c70096013c18b801b00e6027c0418413019e058c08f40cf862e) (ReplayFast.packedGroup 6 0xa44050878a812701dc0028003004d01de00d8067000a048c001868e800b006c12480a50bc6006c25280fd00ee041c2b180a500b2000c04984a9207a16a42d182d50f0a00140c58870814b006c25281370492029409180030d561904018815901071294355864104920164297869d1386020c223803a814b006c059808080ef006c29780fd03bd009e2eb8026808b011402c8a5f00b20924029400381fa006c47484a501ae006c29580771f1e0d5c00e84ff0072159c2e586fd0d3e000c191830b0a9101de00d852b094a27a45b5806d026e386200ec01d014a01dc3ab40a580ee0c5c1794077816e006c24f803700ed007605b801d014a00dc00d40a5816e007404bc01b093e01de09280588087371438186c70dfa1abc34f8560803b00740218007107a1c8a021c01d06d602dc02188e9108a254c6cc80768087025c05b801d0a6e371437e87030d3e1abc36380430e45007605b84e515261c8c00a80ad014a0072056c45d02aa02b205bc123016e260418b86f8816f025c09186ff08d62572056c2151ce5025e051812312e20c3418588fb0256212a04ac175003502062978273010209da035c06b000d01465748ae521822b12011cb7704e9003e31080ad016e2f345568007176e02e440787911652025c5e9845f012a01440118bcf0b1e0e64189800e8173025c26a8b87176e2f4c51285c0816f2ab45c3879116520c4456e82c9015a001c2978249012e2f4c2dd8bb7016a14f429183991db6123c10340b5882e14741af870f02821abc1d987ea812f025c55640ad955a203c0668621015711740aa80a9838e1b12053c1510492046c02c8523007e12946c14099860a0222046cd651ac610dc69940899626274421089bf14922c4c186812b112d001600286be80ff00143fa4071800a04fa037c0051f2501ae0028fc480d3001432c4067800a0b8a02ac005104d014e002844e80a300146bb404f800a3faa024c0051af9011600285aa8083001420c403d9fe636ac07f403b800a174a01ac031000d00ce0aa8006805f0014776402d800a00d200cc5410669002e04c81ce800f00cc017800b000e00b400d803b04a60064416403b805e00cc01d8041216d00ee01d802f005a006c00588cb152100ee017802d0036001c0058019140900be016803d009d001e0178033000e00ec27f802c807701140198b190076281a022c03d008a013c01640458066048201ec0fd005900ce0168131006600b427f8045122100ce022800b006600f4017808f152901161858033008300b401e800b11f2037c27f8a0a807b00b400d803b9196002a01acd770bad00ce5338967005a00cc27f8b9c806700b418b8115001614d415a81c5066500be00d802d805a2e7c54b8305163642bc04e88b8805b25b445c800b119600245d68bab016a150429c8b9909ea0af47c78b7902522d6a00ec49f0a5639f407a8347003a01a40724019893e0062011c1bf211d004629e85430289002e005830d0612292c0088a9102f2046454a401180160c340b98a968017231c005863102e6230c03988c509fe2122005c0fd118d0016002813d001500160058005193e0e541c689d9196615dc0028c9f001616b42cc859703e202ac2738233008a31d2005c011001600142e6858b0b0a10343b94011805e00b402a8023001600142e6840d07120e3c2c28011195232ec66080c5006a0cf475b82370bf617f430185ff0c461b4c0548e81188e04d409d8c3718da039c1b981931c7a012416e85c30856072c165829b0446268464681a704fe074c62d83c91d4a14ea008c0050b9a16141c78389025a04d409d8033018a145c11b86010c061b4c0548011188a30c4634829b1342069c0a38c548023145c2ff85fb018a01541fb87db002230f461c81950c260b9461f4033800a32846518c4118560fdc216803a805f008c00580050b9a00bc2068e810b0900be65a8c43004600bc2168389195d00be011802d000a327c1c4838f195e32b411b8618805b30040da8beb0336008c1c4838f17fa2fec21683f71d0619e46c78a631b1a2fa2011c00b000a2762005c0230016001407484c3005a00bc0198bf71922320c7438148806700bc01680e90986008c00580050b5a173401981fd1386072c01e8e870082322c6058df6808315dc055403d805e02ac0058052805f008c0178237008100be0028023005e320a016c00b000a16b401e81fd03ae386c1298eb900a200b46538bf7182601ac650402d805a00f40eb8eb900a216b40fe82531c36008c00580670456322c6078c8700d70ef42384067805a008c020c02f17e500b601e8e1b0016075c75c8051009a00b42d681fd04a6008c00280ab008202fc02985771916307413f80670112180c32f8ffc808300146538bf718263284038806a807b03a4011800b000a16642cb8033194e2fdc6398c8309ce00f412980f909620e14650403380460104055800b0066014e2bb8bfe8067008c02080ab001600cc2bb8c8a806703a401180410156014c01984c31c2237bc2fd810280a7002c2bb8c7c808301040298bf1045631ba029c23100a501060028bf718e6089c641403d81d2130c011800b000a16642cb84e309ce3354055803d0aee2ffc6458c7d1d0e054c708403d8b5a009c00285cf0b9a31cc0f580390bae125c1c283dc804716b40f8800b000a173c2d685cd007a))) (q (q (ReplayFast.packedGroup 6 0x45a046c4a30006021e18280d2810300b4408407b88c601ec29f830501bd01ee24a82e7013100e6019802d007101e618280e08087033c27a804280d301e40654065813a040a031c0cf0a82025202fc0a51ad603a2029c0ef00ee1194049404f882a06ca023c435075d001e229800680731154003403788ae001a018c3a7000d00b622e8006801b16ec1034003800600dc017800d01ca028c016800f01b2000c00580d1017e03fc351400d800600c42e280d9001a00141cc839b000e0c5c0618309007212d446d845d00c616a401d826d048a01a408682de8063000c0058047005b00b408b80310a7a000c2e2849d0fe60e142704037862e03aa018c0a300060c5c001800b01a203641ff802d022e14e407b85790dda1a7c072815d017d00b60168003001613d4068400380623c8403380370012003400180d101b2039405183ff0e1901361cd890c806f00240688067014600dc7808006806f013400288cb006d013686080d91e42128c01bc039006e030c00680050ade1754001804d06220302026c0bf08ce16f436e870f0d5e3dbc0b3820c806f0c2401c400d801a00c600480d0801b00b4006802789ea045a006c52f0492009c075831700ce004418880c10b7a129402c8399001a2802013c8cb1e410036006806704120c5c08b80eb09da232c007400d8d5e0034003909501c900360f9800d1dd215bc124804d0d3a0202006c00d0062009a006c037001e08240064027809a14bc2b7803704923b6c02c83a90cea009c1ef8e63010e15ac06a8eaf0f7e014c26c8396804f09bc013404d806e003c252800c804f14bc02c809f0d3a00ec2238f0f059e226c1614023819e0254235851d06d2045429e81070009002e011809b0046036c005402386520c9c4d0400b862e1452004c0090e9e027400480eb0062008c0048b6b022e009c00f800f092214d413982af013a002c026832e8013017c04e85350046009c13982af056e00244ee832f0dae16a417e816b08b1002604e80eb00be008c04e8009000a003c249804d0606009c071804e809b0b1c167804d0239017e29a8023004e09cc15b807a804f008c0138329064e027403280ea804f009c011805f02ea027408e8b6b022e003c24881e9013a16e4046830501a605c41ae84b301d61b2c0188d7501ea176a046c49101fe028c25980eb0d9600c46ba85f5000d017e04e80eb004614d4290809d004e07a40028009001e001c02f81410212014420a862480bf0274075802302420c0c02f8091016101c616b867a80bf002416a8200809b001c07e80f901e61e92013c02f023d008e0268023056e2774090802304d20bfc08f8185049200240c482fb013a08e4002800f08ba0ebc29a82b700f6017c038800705f205ec046802701fd017e00381010b5e017c2e482f902f603f46b0811880bf045c02f811280f70ca40b7404d85fe0484426811e804702740758249001209140908535004609e404589dd013a14d403d82f913ae046a011c26b04020134011412183421e240904027860a009c0b880d3011207bc09741218a6a162c2a58584823f0274075405180a2034a08ec067017b0c140504051860a0362002c0050a9e02f2000c00100a1003e000800e80230004008411b8002280a08cc0010271016e000805a80f3000403c40f3800203ca08bc00105790456000846e822700043a9411180021b92087c0010ab5042e000870482130004385410580021cb2081c001076103fe0008ed281fb000410240fb8002045a07cc00103c903de00089b081eb00044f240f1800240a2077c0011b9103b600088c881d7000486140e980022e42073c001170103960008a8a81c3000459040df80022cca06ec001167503660008a6881af000459e40d380022bda067c001169103360008b3e8197000442940c78002233a062c00111cd030e0008a568183000452040bf800229ea05ec001166102ee0008976817300044c840b7800227ba059c001145502b60008a168157000451740a580022f02050c0011669025e0008be4812b00045a5409380022e4a03bc001178501d60008aea80e700045b7406780022b02030c00115d1012e00088ea808700044a5403f800227fa01ec001120500e60008886805b000448e4027800224fa00ec0011181006e00088908033000445b400580320c4c05d8001177e006c5a38bdf07fe00145f1801d004e001c2de839080370064017801a804f00041888ae4803b0064055801b8002217c4714019800238da002c00121520cd2001c0011582006406840018072006c00280670006006c00084e5000a232c08e4003803600042728005119602b2000c0050006000400d8067004d000e0008005005a0074000c0fd000a000c00d81230a5e09240768043007e0abc15a832f05f200c42d38001000e3b6c03a853d007a1e045c4403f849214bc7c38ee9007e00c407b40438006274a00ec1231105001600e8005012a006c2f7801d800a048c00e8003003603ec18680cb11a213cc46a401d81fa048c00e804300962aba021c01b093e010c06b8004803b000c00d80050baa0074297807300c10076001801d024613dc5534043800a006c0f980070086025c0024043824621fc01c8a73155e010c051400582461a3c002844502f21d22002c4ff0039000e002800303fa01dc01c80fd003606f40498b6b039a) (ReplayFast.packedGroup 5 0x1ac02a80130a5602cc3b080fb001e0d7401f8e2f0d461a7c1cc86c10a1200e2004c001000f0c5c078400581e200060178001062e0ca41938017000a000c0058007006600b41a48008800f003c028839b060a037c0708171082a0d74373868b0d9e1a8481582d9084d0016000800b002e001410481f0800301040008033005a02a4000802d000e00ea004c1c30311001e0048001005a00cc021800704da0bec0c48b71034200342408038801b00141cc890d022e172403783ac800f00140168033060616a42d185a7059e00dc00383991a3e013437a890d052e13ac08b4009806a0006000800d00120174085400d8012001402080010086029400680610622042a006c0cf0736005c0078493001a164c7c586b50e2a36fa000c0410086000402280050046033484c80e68047001400b800f0926430406b90c10ade105c2dd80230e1e1b6437986d10a1d0116021852f0492004402e800300f202d404c4001800202ec00b80090002029427d800e800300240a08043002e003c0228003008e00142498041000a0004164800d218215041af80d6801b033c1cd800d01d1011e004804100060114021814d060a0174069804f10860322022c045008e0c4435786c10086002423387f90215013e085807f21820012023c045001205040218f05008e0e64002852f014d0116004814100860104167846701ba3d3435a8715022a17240278005094a0112027c0630bb9011e1cd8f05212a039a021c05f008e010c016804f0151010e0208095002e003c02b800509260e6c02180a1062201d400182c900a6024c079882880af017408e404f808201c400b814d0066013c12484a50a5e015c292808b00421aac0e7404f806605040208097002e003c002809500e604440274071802e0b1402fc09d008f0284021c3050005005e46584a3002e000c0238043010202f40018087000a04241cd8053021616343b2404d860606bc79240438102128c00b80471196001402185af009a0d5c07c805f010a01dc1cd80ef0286176a026c59f0fe5010e03888cb002e011c00284a30086013404b84f5017101c602388cb002e14e408b831100f607dc0fc807080ef025c1ff807680e3127414180711baa20ba042c0cf019a037404a80d70a821d2a02fc05f019e033404a808501ad017e07c839b077e1a1c356805f087203bc03b80730d46024a03dc65b022d011e18b808100f6000c46580050946011c19282f9060a034c070839b1ad21194044407b802e01ec18b835708c6000c46580050946021c1cd810b02123a8c35981050d1a1b9a03dc31700f502367c7811680f7232c002808d0a72000c00b8f8f00f6)) (q (ReplayFast.packedGroup 4 0x1c0008005015e05d2002c00f002600241868007000214bc00b804b049200440028311003616f400680c7003201a401384a500b20e6404190850061003e0098009061a001c0008017001a007c00784fb00d1003600380050026005c18680090002003415980cb004e041c18a882a801b004c00480010a5e005c025824900220014188801b0b7a3ba40f483588013002c002806501a20c34185800d0189001600280ea800f001c0048003062e03b2000c001018e005404e805b009600740108539019613d408b8f8f02520062010c015001e000404e810e802b00040754013802e040a005c0010016004c29580148027002c836800b0042127c000806b206601b400981fa8043000400a4013804a00a4255801280170014006830b0082000400a800f01ca028c07f80bf01b2367434f86c10042002c29486c300cd008605180d107fe0c5c8378066802f0c2c00640138056093c0108524801b000400a800d07fa004c00b895b022d005e00080150026023c00784f10079004e00680010026012407d400d8002004c00680490ec100360008013001202ac00680b7015a005400b800f011e02cc233873f090e0d5c04640178002005c0064013800200340098761002a14a407d852b001e005e05b80ad007e119403e400d800202dc0568015005a) (ReplayFast.packedGroup 0 0x581030006004c004856f061a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27692 : (runProg 6 (evenMask 217) (s27692,get4 s27692 0) p27692).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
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
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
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
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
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
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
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
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h69 h76 h84 h90 h93 h95 h100 h103 h108 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u31 := (R u95 Z1553 95)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u100 (R u76 Z2277 76) 100) 108)
  have u106 := (R u108 (R u100 (R u76 Z2283 76) 100) 108)
  have u112 := (R u108 (R u100 (R u76 Z2286 76) 100) 108)
  have u124 := (R u108 (R u100 (R u76 Z2288 76) 100) 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27692 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4631,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5284 u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z2052 u36 36),Z6018,(R Z2052 u36 36),(R Z2052 u36 36)⟩,Z3355⟩,⟨⟨Z269,(R Z4947 u90 90),Z269,Z269⟩,⟨(R u7 Z1139 7),(R (R (R Z5383 u90 90) u107 107) u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2452 u103 103) u107 107) u112 112),Z6398,(R (R (R Z2452 u103 103) u107 107) u112 112),(R (R (R Z2452 u103 103) u107 107) u112 112)⟩,Z3663⟩,⟨⟨Z440,(R Z5070 u84 84),Z440,Z440⟩,⟨(R u93 Z1490 93),(R Z5612 u106 106),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u52 (R Z2689 u36 36) 52),Z6898,(R u52 (R Z2689 u36 36) 52),(R u52 (R Z2689 u36 36) 52)⟩,Z3861⟩,⟨⟨Z693,(R Z5182 u84 84),Z693,Z693⟩,⟨(R (R Z1817 u103 103) u107 107),(R (R (R Z5800 u107 107) u112 112) u124 124),(R (R Z1817 u103 103) u107 107),(R (R Z1817 u103 103) u107 107)⟩,Z2920,(R Z4270 u90 90)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z968 u84 84),Z5302,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z2145,Z6098,Z2145,Z2145⟩,Z3417⟩,⟨⟨(R u7 Z305 7),Z4987,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1191,(R (R Z5400 u90 90) u112 112),Z1191,Z1191⟩,⟨(R u121 Z2541 121),Z6502,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3710⟩,⟨⟨(R Z545 u107 107),(R Z5091 u84 84),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u95 (R u93 Z1590 93) 95),(R (R Z5636 u112 112) u124 124),(R u95 (R u93 Z1590 93) 95),(R u95 (R u93 Z1590 93) 95)⟩,⟨(R Z2767 u125 125),(R Z7178 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩,(R Z4059 u90 90)⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R Z5202 u90 90),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1897,Z5827,Z1897,Z1897⟩,(R u121 Z2956 121),(R (R Z4307 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4906 u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u93 Z1051 93),(R (R Z5325 u90 90) u124 124),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z2323,Z6190,Z2323,Z2323⟩,Z3495⟩,⟨⟨(R u7 Z338 7),(R (R Z5027 u107 107) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1232,(R (R Z5417 u90 90) u124 124),Z1232,Z1232⟩,⟨(R Z2612 u116 116),Z6642,(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3759⟩,⟨⟨Z599,(R Z5126 u84 84),Z599,Z599⟩,⟨(R u1 Z1672 1),Z5740,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2827,Z7490,Z2827,Z2827⟩,(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R u76 Z790 76),Z5239,(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R Z1948 u46 46) u54 54),(R (R Z5850 u112 112) u124 124),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u57 Z3033 57),Z4447⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4928 u107 107),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u30 Z1090 30),(R Z5367 u90 90),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R (R Z2396 u106 106) u112 112),Z6302,(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,Z3551⟩,⟨⟨(R u71 Z370 71),Z5051,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R Z1365 u28 28),(R Z5501 u124 124),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2660 u116 116),Z6815,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3809⟩,⟨⟨Z652,(R (R Z5162 u84 84) u107 107),Z652,Z652⟩,⟨Z1732,(R (R Z5771 u106 106) u112 112),Z1732,Z1732⟩,⟨Z2862,(R Z7646 u28 28),Z2862,Z2862⟩,Z4210⟩,⟨⟨(R u65 Z853 65),Z5267,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1973,Z5870,Z1973,Z1973⟩,(R u95 Z3255 95),(R Z4571 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4647,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z922,Z5288,Z922,Z922⟩,⟨(R u100 Z2069 100),Z6038,(R u100 Z2069 100),(R u100 Z2069 100)⟩,Z3373⟩,⟨⟨Z286,(R Z4951 u90 90),Z286,Z286⟩,⟨(R u71 Z1158 71),(R (R Z5387 u90 90) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6422,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3672⟩,⟨⟨(R Z461 u12 12),(R (R Z5075 u84 84) u90 90),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5616 u106 106),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2731,Z6920,Z2731,Z2731⟩,Z3875⟩,⟨⟨(R Z702 u94 94),(R Z5187 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5806 u107 107),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,(R (R Z2929 u116 116) u128 128),(R (R Z4278 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4699,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u52 Z974 52),Z5309,(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6118,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3427⟩,⟨⟨(R u7 Z317 7),Z5008,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1205,(R Z5404 u90 90),Z1205,Z1205⟩,⟨(R u121 Z2550 121),Z6522,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3718⟩,⟨⟨(R u76 Z580 76),(R Z5097 u84 84),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u95 (R u93 Z1595 93) 95),(R Z5641 u124 124),(R u95 (R u93 Z1595 93) 95),(R u95 (R u93 Z1595 93) 95)⟩,⟨(R u126 Z2800 126),Z7275,(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R Z4082 u106 106)⟩,⟨⟨(R u71 Z746 71),(R (R Z5206 u90 90) u124 124),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1914,Z5832,Z1914,Z1914⟩,(R u121 Z2963 121),(R Z4334 u107 107)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4913 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1058 93),(R (R Z5343 u90 90) u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z2332,Z6234,Z2332,Z2332⟩,Z3503⟩,⟨⟨(R u7 Z342 7),(R Z5036 u112 112),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u57 Z1239 57),(R Z5473 u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u52 Z2620 52),Z6670,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3763⟩,⟨⟨(R Z625 u29 29),(R Z5145 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u65 Z1694 65),(R Z5750 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2836,(R Z7526 u28 28),Z2836,Z2836⟩,(R (R Z4150 u84 84) u106 106)⟩,⟨⟨(R Z808 u112 112),Z5243,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1953,Z5856,Z1953,Z1953⟩,(R u121 Z3059 121),Z4458⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4933,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1105,(R (R Z5371 u90 90) u124 124),Z1105,Z1105⟩,⟨Z2405,Z6322,Z2405,Z2405⟩,Z3574⟩,⟨⟨(R u1 Z392 1),Z5055,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1374 95),(R Z5506 u124 124),(R u95 Z1374 95),(R u95 Z1374 95)⟩,⟨(R Z2664 u116 116),Z6884,(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3824⟩,⟨⟨Z657,(R Z5167 u84 84),Z657,Z657⟩,⟨(R u100 Z1750 100),(R Z5780 u106 106),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R Z2875 u103 103),(R Z7756 u28 28),(R Z2875 u103 103),(R Z2875 u103 103)⟩,Z4223⟩,⟨⟨Z864,(R Z5272 u106 106),Z864,Z864⟩,⟨(R u7 Z1981 7),Z5958,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3317,(R (R Z4583 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4655 u112 112),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z940,(R Z5292 u112 112),Z940,Z940⟩,⟨Z2083,Z6054,Z2083,Z2083⟩,Z3382⟩,⟨⟨Z290,(R Z4964 u124 124),Z290,Z290⟩,⟨(R u71 Z1167 71),(R Z5391 u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2509 57),Z6450,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3689⟩,⟨⟨Z509,(R (R Z5080 u84 84) u90 90),Z509,Z509⟩,⟨(R u95 (R u93 Z1580 93) 95),(R Z5622 u107 107),(R u95 (R u93 Z1580 93) 95),(R u95 (R u93 Z1580 93) 95)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6987,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3883⟩,⟨⟨(R u7 Z707 7),(R (R Z5192 u84 84) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u100 Z1857 100),(R (R Z5814 u107 107) u124 124),(R u100 Z1857 100),(R u100 Z1857 100)⟩,(R u57 Z2945 57),(R Z4290 u90 90)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4711,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z982,(R Z5314 u90 90),Z982,Z982⟩,⟨(R Z2210 u44 44),Z6142,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3443⟩,⟨⟨(R u71 Z327 71),(R (R Z5014 u106 106) u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1217,(R Z5408 u90 90),Z1217,Z1217⟩,⟨(R u52 Z2576 52),(R Z6546 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3737⟩,⟨⟨(R u76 Z586 76),(R (R Z5117 u84 84) u106 106),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1606,(R Z5648 u124 124),Z1606,Z1606⟩,⟨(R u126 Z2809 126),Z7338,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4103⟩,⟨⟨Z758,Z5214,Z758,Z758⟩,⟨(R Z1922 u69 69),(R Z5837 u124 124),(R Z1922 u69 69),(R Z1922 u69 69)⟩,(R u57 Z3019 57),(R Z4363 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4918 u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1072 u69 69),(R Z5347 u90 90),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z2342 u125 125),(R Z6254 u28 28),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3519⟩,⟨⟨(R u71 Z362 71),Z5042,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u121 Z1276 121),(R Z5480 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2632,(R Z6754 u28 28),Z2632,Z2632⟩,Z3782⟩,⟨⟨(R u93 Z631 93),(R (R Z5151 u84 84) u106 106),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u65 Z1701 65),(R (R Z5755 u106 106) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2850,(R Z7589 u28 28),Z2850,Z2850⟩,(R Z4171 u84 84)⟩,⟨⟨(R u1 Z823 1),(R Z5258 u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1959,Z5861,Z1959,Z1959⟩,(R u126 Z3207 126),Z4523⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),(R Z4937 u90 90),(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1121,(R (R (R Z5375 u90 90) u106 106) u112 112),Z1121,Z1121⟩,⟨Z2417,Z6354,Z2417,Z2417⟩,Z3635⟩,⟨⟨(R u65 Z421 65),(R Z5060 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1386 95),Z5600,(R u95 Z1386 95),(R u95 Z1386 95)⟩,⟨(R u52 Z2670 52),Z6888,(R u52 Z2670 52),(R u52 Z2670 52)⟩,Z3833⟩,⟨⟨(R u30 Z666 30),(R (R Z5172 u84 84) u112 112),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1765,(R (R Z5789 u107 107) u112 112),Z1765,Z1765⟩,(R u52 Z2884 52),Z4239⟩,⟨⟨Z882,(R Z5276 u106 106),Z882,Z882⟩,⟨(R u7 Z1990 7),Z5974,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3323,(R Z4598 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4667 u112 112) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z961,(R Z5297 u112 112),Z961,Z961⟩,⟨(R u57 Z2099 57),Z6074,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3388⟩,⟨⟨(R Z295 u69 69),Z4983,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u71 Z1174 71),(R Z5396 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2524 57),Z6470,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3694⟩,⟨⟨(R Z518 u12 12),(R (R Z5084 u84 84) u90 90),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u95 Z1584 95),Z5629,(R u95 Z1584 95),(R u95 Z1584 95)⟩,⟨Z2758,(R Z7097 u28 28),Z2758,Z2758⟩,(R Z4050 u84 84)⟩,⟨⟨(R u7 Z720 7),(R (R Z5198 u90 90) u106 106),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1871,(R (R Z5821 u112 112) u124 124),Z1871,Z1871⟩,(R u121 Z2951 121),(R Z4298 u90 90)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4730 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1023,(R Z5319 u90 90),Z1023,Z1023⟩,⟨(R (R Z2316 u46 46) u61 61),Z6174,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3471⟩,⟨⟨Z334,(R Z5020 u106 106),Z334,Z334⟩,⟨Z1228,(R (R Z5413 u90 90) u124 124),Z1228,Z1228⟩,⟨(R Z2607 u116 116),Z6610,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3754⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5121 u84 84),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R (R Z1658 u94 94) u128 128),(R Z5714 u106 106),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u126 Z2816 126),Z7416,(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4115 u124 124)⟩,⟨⟨(R Z780 u12 12),Z5221,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1928,(R Z5842 u112 112),Z1928,Z1928⟩,(R u57 Z3029 57),(R Z4434 u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4922,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u30 Z1081 30),(R Z5351 u90 90),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R Z2347 u125 125),Z6274,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3545⟩,⟨⟨(R u71 Z366 71),Z5046,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u30 Z1305 30),(R (R Z5492 u112 112) u124 124),(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2656,(R Z6796 u28 28),Z2656,Z2656⟩,Z3803⟩,⟨⟨Z638,(R (R Z5156 u84 84) u106 106),Z638,Z638⟩,⟨Z1717,(R (R Z5761 u106 106) u112 112),Z1717,Z1717⟩,⟨Z2855,(R Z7594 u28 28),Z2855,Z2855⟩,(R Z4190 u90 90)⟩,⟨⟨(R u65 Z845 65),Z5263,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1966,(R Z5866 u124 124),Z1966,Z1966⟩,(R (R (R Z3233 u31 31) u61 61) u64 64),Z4543⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4943 u90 90) u107 107),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z5379 u90 90) u106 106),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2443,Z6374,Z2443,Z2443⟩,Z3647⟩,⟨⟨(R u65 Z428 65),(R Z5065 u84 84),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R Z5608 u106 106) u107 107),(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,⟨(R u52 Z2677 52),Z6893,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3854⟩,⟨⟨Z683,(R (R Z5177 u84 84) u112 112),Z683,Z683⟩,⟨(R Z1789 u36 36),(R (R Z5794 u107 107) u124 124),(R Z1789 u36 36),(R Z1789 u36 36)⟩,(R (R Z2902 u54 54) u64 64),Z4249⟩,⟨⟨Z909,(R Z5280 u107 107),Z909,Z909⟩,⟨(R u7 Z1996 7),(R Z5990 u28 28),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3341,(R Z4607 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4635,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z915 u90 90),(R Z5285 u112 112),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R Z2053 u36 36),Z6026,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3357⟩,⟨⟨Z270,(R Z4948 u90 90),Z270,Z270⟩,⟨(R u7 Z1141 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2453 u103 103) u107 107),Z6406,(R (R Z2453 u103 103) u107 107),(R (R Z2453 u103 103) u107 107)⟩,Z3665⟩,⟨⟨Z450,(R (R Z5071 u84 84) u124 124),Z450,Z450⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5613 u106 106),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R u52 (R Z2691 u36 36) 52),Z6900,(R u52 (R Z2691 u36 36) 52),(R u52 (R Z2691 u36 36) 52)⟩,Z3863⟩,⟨⟨Z696,(R Z5184 u84 84),Z696,Z696⟩,⟨(R u100 Z1845 100),(R Z5802 u107 107),(R u100 Z1845 100),(R u100 Z1845 100)⟩,(R (R Z2925 u116 116) u128 128),(R Z4271 u90 90)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4691,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z969,(R Z5305 u124 124),Z969,Z969⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6106,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3422⟩,⟨⟨(R u7 Z306 7),Z4988,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1195,(R (R (R Z5401 u90 90) u112 112) u124 124),Z1195,Z1195⟩,⟨(R u121 Z2542 121),Z6506,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3712⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R (R Z5092 u84 84) u106 106),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u95 (R u93 Z1591 93) 95),(R Z5637 u112 112),(R u95 (R u93 Z1591 93) 95),(R u95 (R u93 Z1591 93) 95)⟩,⟨(R Z2769 u125 125),(R Z7217 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩,Z4070⟩,⟨⟨(R u71 Z740 71),(R Z5203 u90 90),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1902,Z5829,Z1902,Z1902⟩,(R u121 Z2957 121),(R Z4309 u90 90)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4908 u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1053,(R Z5326 u90 90),Z1053,Z1053⟩,⟨Z2325,(R Z6194 u28 28),Z2325,Z2325⟩,Z3498⟩,⟨⟨(R u7 Z339 7),Z5030,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1233 u84 84),(R Z5434 u107 107),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2613,Z6650,Z2613,Z2613⟩,Z3760⟩,⟨⟨(R Z620 u29 29),(R (R Z5139 u84 84) u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u1 Z1675 1),(R Z5741 u124 124),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2830,(R Z7491 u28 28),Z2830,Z2830⟩,(R (R Z4127 u84 84) u90 90)⟩,⟨⟨(R u76 Z795 76),(R Z5240 u112 112),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R Z5852 u112 112) u124 124),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,(R u57 Z3034 57),Z4450⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4929,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u30 Z1093 30),(R Z5368 u90 90),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2401,Z6306,Z2401,Z2401⟩,Z3563⟩,⟨⟨Z386,(R Z5052 u124 124),Z386,Z386⟩,⟨(R u95 Z1368 95),Z5502,(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨(R Z2661 u116 116),(R Z6829 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3818⟩,⟨⟨Z653,(R (R (R Z5163 u84 84) u107 107) u124 124),Z653,Z653⟩,⟨(R Z1735 u36 36),(R (R (R Z5772 u106 106) u112 112) u124 124),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2864,(R Z7742 u28 28),Z2864,Z2864⟩,Z4211⟩,⟨⟨(R u65 Z854 65),(R (R Z5268 u106 106) u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1974,(R Z5871 u124 124),Z1974,Z1974⟩,(R u95 Z3256 95),(R Z4575 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4650 u112 112),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z926,Z5289,Z926,Z926⟩,⟨Z2072,Z6042,Z2072,Z2072⟩,Z3375⟩,⟨⟨Z287,Z4953,Z287,Z287⟩,⟨(R u71 Z1161 71),(R (R (R Z5388 u90 90) u107 107) u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R Z2478 u46 46) u64 64),Z6430,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3674⟩,⟨⟨(R u76 Z467 76),(R (R Z5077 u84 84) u90 90),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5617 u107 107),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2735,Z6925,Z2735,Z2735⟩,Z3880⟩,⟨⟨(R Z703 u94 94),(R (R Z5188 u84 84) u124 124),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1851 100),(R Z5808 u107 107),(R u100 Z1851 100),(R u100 Z1851 100)⟩,(R (R Z2930 u116 116) u128 128),(R Z4282 u90 90)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4702 u124 124),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z976,(R Z5310 u124 124),Z976,Z976⟩,⟨Z2204,Z6126,Z2204,Z2204⟩,Z3428⟩,⟨⟨(R u71 Z319 71),(R Z5010 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1207,(R Z5405 u90 90),Z1207,Z1207⟩,⟨(R u121 Z2551 121),Z6530,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3722⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5099 u84 84),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨(R u95 Z1597 95),Z5642,(R u95 Z1597 95),(R u95 Z1597 95)⟩,⟨(R u126 Z2803 126),(R Z7310 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R Z4083 u106 106)⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R Z5207 u90 90),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨(R (R Z1919 u69 69) u103 103),(R Z5833 u124 124),(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,(R (R u121 Z2964 121) u125 125),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4914 u84 84) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1060 93),(R Z5344 u90 90),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2334,Z6238,Z2334,Z2334⟩,Z3505⟩,⟨⟨(R u7 Z343 7),(R Z5038 u112 112),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u57 Z1250 57),(R Z5476 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u52 Z2623 52),Z6686,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3775⟩,⟨⟨Z626,(R (R Z5146 u84 84) u124 124),Z626,Z626⟩,⟨(R u65 Z1695 65),(R Z5752 u124 124),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2847,(R Z7528 u28 28),Z2847,Z2847⟩,(R (R Z4162 u84 84) u112 112)⟩,⟨⟨Z811,Z5244,Z811,Z811⟩,⟨Z1954,Z5857,Z1954,Z1954⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z4462 u124 124)⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4934,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1108,(R Z5372 u90 90),Z1108,Z1108⟩,⟨Z2407,Z6330,Z2407,Z2407⟩,Z3613⟩,⟨⟨(R u1 Z398 1),(R Z5056 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R Z5508 u124 124),Z1375,Z1375⟩,⟨Z2665,Z6885,Z2665,Z2665⟩,Z3825⟩,⟨⟨(R u30 Z658 30),(R Z5169 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u100 Z1754 100),(R Z5783 u106 106),(R u100 Z1754 100),(R u100 Z1754 100)⟩,(R Z2876 u103 103),(R Z4227 u112 112)⟩,⟨⟨Z875,(R Z5273 u106 106),Z875,Z875⟩,⟨(R u7 Z1984 7),Z5962,(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3318,(R Z4586 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4659 u112 112),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z941,(R Z5294 u112 112),Z941,Z941⟩,⟨(R u57 Z2086 57),Z6058,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3384⟩,⟨⟨Z292,Z4980,Z292,Z292⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z5393 u90 90),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨(R u57 Z2512 57),(R Z6454 u28 28),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3690⟩,⟨⟨Z512,(R (R (R Z5081 u84 84) u90 90) u112 112),Z512,Z512⟩,⟨(R u95 (R u93 Z1581 93) 95),(R (R Z5623 u107 107) u124 124),(R u95 (R u93 Z1581 93) 95),(R u95 (R u93 Z1581 93) 95)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6996 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3884⟩,⟨⟨(R u7 Z710 7),(R Z5193 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R (R Z5816 u107 107) u124 124),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,(R u57 Z2947 57),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4715 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u52 Z983 52),(R Z5316 u90 90),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨(R Z2212 u44 44),Z6146,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3445⟩,⟨⟨(R u71 Z328 71),(R Z5017 u106 106),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1222,(R Z5409 u90 90),Z1222,Z1222⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z6550 u28 28),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3738⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R (R Z5118 u84 84) u107 107),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R u95 Z1637 95),(R Z5650 u124 124),(R u95 Z1637 95),(R u95 Z1637 95)⟩,⟨(R u126 Z2812 126),(R Z7354 u28 28),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4107⟩,⟨⟨Z774,(R Z5215 u112 112),Z774,Z774⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z5838 u112 112),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,(R u57 Z3020 57),Z4366⟩⟩,⟨⟨⟨Z88,(R (R Z4919 u84 84) u124 124),Z88,Z88⟩,⟨Z1076,(R Z5348 u90 90),Z1076,Z1076⟩,⟨(R Z2344 u125 125),Z6262,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3521⟩,⟨⟨(R u71 Z363 71),Z5043,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1277 121),Z5482,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2651,Z6761,Z2651,Z2651⟩,Z3799⟩,⟨⟨Z632,(R (R Z5152 u84 84) u106 106),Z632,Z632⟩,⟨(R u65 Z1703 65),(R (R Z5756 u106 106) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2851,(R Z7590 u28 28),Z2851,Z2851⟩,(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u1 Z827 1),(R Z5259 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1960,(R Z5862 u124 124),Z1960,Z1960⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),Z4531⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4939 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1124 u94 94),(R (R Z5376 u90 90) u106 106),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2423,Z6358,Z2423,Z2423⟩,Z3642⟩,⟨⟨(R u65 Z422 65),(R Z5062 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1387,(R Z5601 u112 112),Z1387,Z1387⟩,⟨(R u52 Z2671 52),Z6889,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3835⟩,⟨⟨(R u30 Z669 30),(R (R Z5173 u84 84) u112 112),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1779,(R Z5790 u107 107),Z1779,Z1779⟩,(R u52 Z2885 52),Z4243⟩,⟨⟨Z885,(R Z5277 u107 107),Z885,Z885⟩,⟨(R u7 Z1992 7),Z5978,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3324,(R Z4602 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4670 u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z964 u84 84),Z5298,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u121 Z2126 121),Z6078,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3390⟩,⟨⟨(R Z296 u69 69),(R Z4984 u112 112),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u95 (R u71 Z1175 71) 95),(R (R Z5397 u90 90) u112 112),(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨(R u57 Z2525 57),Z6474,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3696⟩,⟨⟨(R u76 Z520 76),(R (R Z5085 u84 84) u90 90),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u95 Z1585 95),(R Z5630 u124 124),(R u95 Z1585 95),(R u95 Z1585 95)⟩,⟨Z2761,Z7100,Z2761,Z2761⟩,Z4054⟩,⟨⟨(R u7 Z723 7),(R (R Z5199 u90 90) u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1879,Z5823,Z1879,Z1879⟩,(R u121 Z2952 121),(R Z4299 u90 90)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4731 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1044 u29 29),(R (R Z5320 u90 90) u112 112),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6178,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3472⟩,⟨⟨(R u7 Z335 7),(R Z5023 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1229 u84 84),(R Z5414 u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2608 u116 116),Z6618,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3756⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R Z5122 u84 84),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨Z1659,(R (R Z5715 u106 106) u124 124),Z1659,Z1659⟩,⟨(R u126 Z2818 126),Z7418,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4118⟩,⟨⟨(R Z783 u12 12),Z5236,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1931,(R Z5844 u112 112),Z1931,Z1931⟩,(R u57 Z3030 57),Z4438⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4924,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1082,(R (R Z5363 u90 90) u106 106),Z1082,Z1082⟩,⟨(R u126 Z2382 126),Z6282,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3546⟩,⟨⟨(R u71 Z367 71),Z5047,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5496,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2657,Z6807,Z2657,Z2657⟩,Z3805⟩,⟨⟨(R u93 Z641 93),(R (R Z5157 u84 84) u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1720,(R (R Z5766 u106 106) u124 124),Z1720,Z1720⟩,⟨Z2856,(R Z7596 u28 28),Z2856,Z2856⟩,(R Z4191 u90 90)⟩,⟨⟨(R u65 Z847 65),Z5264,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1969,Z5867,Z1969,Z1969⟩,(R (R (R Z3234 u31 31) u61 61) u64 64),(R (R Z4554 u106 106) u107 107)⟩⟩,⟨⟨⟨Z247,(R Z4944 u90 90),Z247,Z247⟩,⟨Z1129,(R (R (R Z5380 u90 90) u106 106) u124 124),Z1129,Z1129⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z6378,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,Z3649⟩,⟨⟨(R u65 Z430 65),(R (R Z5066 u84 84) u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u95 (R u93 Z1484 93) 95),(R Z5609 u106 106),(R u95 (R u93 Z1484 93) 95),(R u95 (R u93 Z1484 93) 95)⟩,⟨(R u52 Z2679 52),Z6894,(R u52 Z2679 52),(R u52 Z2679 52)⟩,Z3858⟩,⟨⟨Z685,(R Z5178 u84 84),Z685,Z685⟩,⟨(R Z1790 u36 36),(R Z5795 u107 107),(R Z1790 u36 36),(R Z1790 u36 36)⟩,Z2907,Z4251⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5281 u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1997 7),Z5998,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3351,(R (R Z4614 u107 107) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4643 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z916 u84 84) u90 90),Z5286,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z2055 u36 36),Z6030,(R Z2055 u36 36),(R Z2055 u36 36)⟩,Z3359⟩,⟨⟨Z271,(R Z4949 u90 90),Z271,Z271⟩,⟨(R u7 Z1145 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2463,(R Z6410 u28 28),Z2463,Z2463⟩,Z3670⟩,⟨⟨Z459,(R Z5072 u84 84),Z459,Z459⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5614 u106 106),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R u52 (R Z2692 u36 36) 52),(R Z6907 u28 28),(R u52 (R Z2692 u36 36) 52),(R u52 (R Z2692 u36 36) 52)⟩,Z3866⟩,⟨⟨(R Z699 u94 94),(R (R Z5185 u84 84) u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5804 u107 107),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,(R (R Z2926 u116 116) u128 128),(R (R Z4274 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z971,Z5307,Z971,Z971⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6110,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3424⟩,⟨⟨(R u7 Z315 7),(R Z4989 u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1200,(R (R Z5402 u90 90) u112 112),Z1200,Z1200⟩,⟨(R u121 Z2544 121),Z6510,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3713⟩,⟨⟨(R u76 Z578 76),(R (R Z5093 u84 84) u107 107),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u95 (R u93 Z1592 93) 95),Z5638,(R u95 (R u93 Z1592 93) 95),(R u95 (R u93 Z1592 93) 95)⟩,⟨(R Z2770 u125 125),Z7220,(R Z2770 u125 125),(R Z2770 u125 125)⟩,Z4071⟩,⟨⟨(R u71 Z742 71),(R Z5204 u90 90),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1903,(R Z5830 u124 124),Z1903,Z1903⟩,(R u121 Z2961 121),(R Z4310 u90 90)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4911 u84 84) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u93 Z1054 93),(R Z5341 u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z2326,Z6206,Z2326,Z2326⟩,Z3500⟩,⟨⟨(R u7 Z340 7),Z5033,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1234 u84 84),(R Z5462 u124 124),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨(R u52 Z2616 52),Z6654,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3761⟩,⟨⟨Z621,(R Z5142 u84 84),Z621,Z621⟩,⟨(R u65 Z1689 65),(R Z5745 u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2832,(R Z7512 u28 28),Z2832,Z2832⟩,(R Z4138 u84 84)⟩,⟨⟨(R u76 Z796 76),Z5241,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1951,Z5854,Z1951,Z1951⟩,(R u121 Z3055 121),Z4451⟩⟩,⟨⟨⟨Z141,Z4931,Z141,Z141⟩,⟨(R Z1099 u54 54),(R Z5369 u90 90),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨Z2402,(R Z6310 u28 28),Z2402,Z2402⟩,Z3564⟩,⟨⟨Z387,Z5053,Z387,Z387⟩,⟨(R u95 Z1372 95),(R Z5504 u124 124),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R Z2662 u116 116),(R Z6841 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3821⟩,⟨⟨Z654,(R (R Z5164 u84 84) u107 107),Z654,Z654⟩,⟨(R u100 Z1741 100),(R Z5776 u106 106),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2872 u103 103),(R Z7745 u28 28),(R Z2872 u103 103),(R Z2872 u103 103)⟩,(R Z4214 u106 106)⟩,⟨⟨(R u65 Z856 65),(R Z5269 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1975,(R Z5872 u124 124),Z1975,Z1975⟩,(R u95 Z3257 95),(R Z4579 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4651 u112 112),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z935,(R Z5290 u124 124),Z935,Z935⟩,⟨(R u100 Z2075 100),Z6046,(R u100 Z2075 100),(R u100 Z2075 100)⟩,Z3376⟩,⟨⟨Z288,Z4960,Z288,Z288⟩,⟨(R u95 (R u71 Z1163 71) 95),(R (R Z5389 u90 90) u107 107),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6438,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3675⟩,⟨⟨(R u76 Z477 76),(R (R (R Z5078 u84 84) u90 90) u106 106),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5619 u107 107),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6931,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3881⟩,⟨⟨(R Z704 u94 94),(R (R Z5190 u84 84) u124 124),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5809 u107 107) u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,(R u57 Z2939 57),(R Z4283 u90 90)⟩⟩,⟨⟨⟨Z35,(R Z4703 u124 124),Z35,Z35⟩,⟨(R u52 Z977 52),Z5311,(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z2207,(R Z6130 u28 28),Z2207,Z2207⟩,Z3430⟩,⟨⟨(R u71 Z320 71),Z5011,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1210,(R (R Z5406 u90 90) u124 124),Z1210,Z1210⟩,⟨Z2560,(R Z6538 u28 28),Z2560,Z2560⟩,Z3733⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5100 u84 84) u124 124),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R u95 Z1598 95),Z5644,(R u95 Z1598 95),(R u95 Z1598 95)⟩,⟨(R u126 Z2806 126),(R Z7322 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩,(R Z4086 u107 107)⟩,⟨⟨(R u71 Z749 71),Z5209,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1920 u69 69) u103 103),(R Z5835 u124 124),(R (R Z1920 u69 69) u103 103),(R (R Z1920 u69 69) u103 103)⟩,(R u126 (R u121 Z2996 121) 126),Z4347⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4915 u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1064 93),(R (R Z5345 u90 90) u112 112),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z2336,Z6242,Z2336,Z2336⟩,Z3506⟩,⟨⟨(R u7 Z344 7),(R Z5039 u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u57 Z1251 57),(R Z5478 u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2625,Z6713,Z2625,Z2625⟩,Z3776⟩,⟨⟨(R u93 Z628 93),(R Z5147 u84 84),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u65 Z1698 65),(R (R Z5753 u106 106) u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2848,(R Z7568 u28 28),Z2848,Z2848⟩,(R (R Z4163 u84 84) u112 112)⟩,⟨⟨(R u1 Z814 1),(R Z5245 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1955,(R Z5858 u124 124),Z1955,Z1955⟩,(R u126 Z3204 126),(R Z4463 u124 124)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),(R Z4935 u124 124),(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1112,(R (R (R Z5373 u90 90) u106 106) u107 107),Z1112,Z1112⟩,⟨Z2411,Z6338,Z2411,Z2411⟩,Z3620⟩,⟨⟨(R u65 Z415 65),(R (R Z5057 u84 84) u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1379 95),(R Z5598 u106 106),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u52 Z2667 52),Z6886,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3827⟩,⟨⟨Z663,(R (R Z5170 u84 84) u124 124),Z663,Z663⟩,⟨Z1757,(R (R Z5786 u106 106) u124 124),Z1757,Z1757⟩,(R Z2877 u103 103),Z4231⟩,⟨⟨Z877,(R Z5274 u106 106),Z877,Z877⟩,⟨(R u7 Z1986 7),Z5966,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3319,(R Z4590 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4662 u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z942,(R Z5295 u112 112),Z942,Z942⟩,⟨(R u57 Z2089 57),(R Z6062 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3385⟩,⟨⟨Z293,(R Z4981 u106 106),Z293,Z293⟩,⟨(R u71 Z1171 71),(R Z5394 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2518 57),Z6462,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3691⟩,⟨⟨(R Z514 u12 12),(R (R Z5082 u84 84) u90 90),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u95 (R u93 Z1582 93) 95),(R Z5624 u107 107),(R u95 (R u93 Z1582 93) 95),(R u95 (R u93 Z1582 93) 95)⟩,⟨Z2755,(R Z7072 u28 28),Z2755,Z2755⟩,Z3885⟩,⟨⟨(R u7 Z714 7),(R Z5195 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5817 u112 112),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z4294 u90 90)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4719,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u52 Z986 52),(R (R Z5317 u90 90) u106 106),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z2295,Z6150,Z2295,Z2295⟩,Z3446⟩,⟨⟨(R u71 Z330 71),(R Z5018 u106 106),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1223,(R (R Z5410 u90 90) u124 124),Z1223,Z1223⟩,⟨Z2596,(R Z6558 u28 28),Z2596,Z2596⟩,Z3739⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R Z5119 u84 84),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R u95 Z1638 95),(R Z5652 u124 124),(R u95 Z1638 95),(R u95 Z1638 95)⟩,⟨(R u126 Z2813 126),(R Z7401 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4111⟩,⟨⟨Z778,Z5219,Z778,Z778⟩,⟨Z1924,(R Z5840 u112 112),Z1924,Z1924⟩,(R u57 Z3021 57),Z4367⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4920 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1077,(R Z5349 u90 90),Z1077,Z1077⟩,⟨(R Z2345 u125 125),Z6266,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3528⟩,⟨⟨(R u71 Z364 71),Z5044,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5486 u124 124),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2652,Z6793,Z2652,Z2652⟩,Z3800⟩,⟨⟨(R u93 Z635 93),(R (R Z5154 u84 84) u106 106),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u65 Z1704 65),(R (R Z5758 u106 106) u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2852,(R Z7591 u28 28),Z2852,Z2852⟩,(R Z4186 u84 84)⟩,⟨⟨(R u65 Z840 65),(R Z5261 u112 112),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1963,Z5863,Z1963,Z1963⟩,Z3211,Z4535⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4941 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5377 u90 90) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2425,(R Z6362 u28 28),Z2425,Z2425⟩,Z3644⟩,⟨⟨(R u65 Z424 65),(R (R Z5063 u84 84) u106 106),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,Z5602,Z1391,Z1391⟩,⟨(R u52 Z2673 52),Z6890,(R u52 Z2673 52),(R u52 Z2673 52)⟩,Z3837⟩,⟨⟨Z679,(R (R Z5175 u84 84) u112 112),Z679,Z679⟩,⟨(R Z1787 u36 36),(R Z5791 u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,Z2888,(R Z4246 u124 124)⟩,⟨⟨Z887,(R (R Z5278 u107 107) u112 112),Z887,Z887⟩,⟨(R u7 Z1993 7),Z5982,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326,(R Z4603 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z966 u84 84),Z5300,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u121 Z2128 121),Z6082,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3413⟩,⟨⟨(R Z298 u69 69),Z4985,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1182,(R (R Z5398 u90 90) u112 112),Z1182,Z1182⟩,⟨(R u121 Z2535 121),Z6490,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3707⟩,⟨⟨(R u76 Z522 76),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u95 Z1588 95),Z5631,(R u95 Z1588 95),(R u95 Z1588 95)⟩,⟨Z2764,(R Z7132 u28 28),Z2764,Z2764⟩,Z4055⟩,⟨⟨(R u71 Z733 71),(R Z5200 u90 90),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1893,Z5825,Z1893,Z1893⟩,(R u121 Z2953 121),(R Z4303 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4904 u84 84),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1046,(R Z5321 u90 90),Z1046,Z1046⟩,⟨(R (R Z2319 u46 46) u61 61),Z6182,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3475⟩,⟨⟨(R u7 Z336 7),(R Z5024 u107 107),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1230 u84 84),(R (R Z5415 u90 90) u124 124),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R Z2610 u116 116),Z6626,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3757⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R Z5124 u84 84),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u1 Z1663 1),(R (R Z5723 u107 107) u124 124),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2825,Z7420,Z2825,Z2825⟩,Z4119⟩,⟨⟨(R u76 Z785 76),(R Z5237 u106 106),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1937,(R (R Z5845 u112 112) u124 124),Z1937,Z1937⟩,(R u57 Z3031 57),(R Z4443 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4926,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u30 Z1084 30),(R Z5365 u90 90),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u126 Z2384 126),Z6294,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3547⟩,⟨⟨(R u71 Z368 71),Z5048,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1341,(R Z5497 u124 124),Z1341,Z1341⟩,⟨Z2658,(R Z6808 u28 28),Z2658,Z2658⟩,Z3806⟩,⟨⟨(R u93 Z644 93),(R (R Z5159 u84 84) u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1729,(R Z5767 u106 106),Z1729,Z1729⟩,⟨Z2858,Z7615,Z2858,Z2858⟩,Z4195⟩,⟨⟨(R u65 Z849 65),Z5265,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1971,(R Z5868 u124 124),Z1971,Z1971⟩,(R (R (R Z3235 u31 31) u61 61) u64 64),(R (R Z4562 u106 106) u112 112)⟩⟩,⟨⟨⟨Z267,(R (R Z4945 u90 90) u112 112),Z267,Z267⟩,⟨(R u7 Z1132 7),(R (R Z5381 u90 90) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R Z2449 u103 103) u107 107) u112 112),Z6382,(R (R (R Z2449 u103 103) u107 107) u112 112),(R (R (R Z2449 u103 103) u107 107) u112 112)⟩,Z3651⟩,⟨⟨(R u65 Z431 65),(R Z5067 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u95 (R u93 Z1485 93) 95),(R (R Z5610 u106 106) u112 112),(R u95 (R u93 Z1485 93) 95),(R u95 (R u93 Z1485 93) 95)⟩,⟨(R u52 Z2681 52),Z6895,(R u52 Z2681 52),(R u52 Z2681 52)⟩,Z3859⟩,⟨⟨Z687,(R Z5180 u84 84),Z687,Z687⟩,⟨Z1791,(R (R Z5796 u107 107) u112 112),Z1791,Z1791⟩,Z2908,(R Z4262 u90 90)⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R Z5282 u107 107),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z2030,Z6002,Z2030,Z2030⟩,Z3352,(R Z4618 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4646,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z919,Z5287,Z919,Z919⟩,⟨(R u100 Z2068 100),Z6034,(R u100 Z2068 100),(R u100 Z2068 100)⟩,Z3372⟩,⟨⟨Z285,(R (R Z4950 u90 90) u124 124),Z285,Z285⟩,⟨(R u7 Z1148 7),(R (R Z5386 u90 90) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z6418,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3671⟩,⟨⟨Z460,(R (R Z5073 u84 84) u90 90),Z460,Z460⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5615 u106 106) u124 124),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2719,Z6919,Z2719,Z2719⟩,Z3868⟩,⟨⟨(R Z701 u94 94),(R Z5186 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u100 Z1848 100),(R (R Z5805 u107 107) u124 124),(R u100 Z1848 100),(R u100 Z1848 100)⟩,(R Z2928 u128 128),(R (R Z4275 u90 90) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4695,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5308 u124 124),Z973,Z973⟩,⟨(R (R Z2161 u46 46) u58 58),Z6114,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3425⟩,⟨⟨(R u7 Z316 7),Z4990,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1203,(R Z5403 u90 90),Z1203,Z1203⟩,⟨(R u121 Z2548 121),Z6514,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3716⟩,⟨⟨(R u108 (R u76 Z579 76) 108),(R Z5096 u84 84),(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u95 (R u93 Z1594 93) 95),Z5640,(R u95 (R u93 Z1594 93) 95),(R u95 (R u93 Z1594 93) 95)⟩,⟨(R Z2771 u125 125),Z7224,(R Z2771 u125 125),(R Z2771 u125 125)⟩,Z4079⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R Z5205 u90 90),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1905,Z5831,Z1905,Z1905⟩,(R u121 Z2962 121),(R Z4311 u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4912 u84 84) u107 107),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1056,(R (R Z5342 u90 90) u106 106),Z1056,Z1056⟩,⟨Z2330,Z6222,Z2330,Z2330⟩,Z3501⟩,⟨⟨(R u7 Z341 7),(R Z5034 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1235,(R Z5467 u106 106),Z1235,Z1235⟩,⟨(R u52 Z2619 52),Z6662,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3762⟩,⟨⟨(R Z623 u29 29),(R Z5143 u84 84),(R Z623 u29 29),(R Z623 u29 29)⟩,⟨(R u65 Z1692 65),(R Z5748 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2834,(R Z7525 u28 28),Z2834,Z2834⟩,(R Z4147 u84 84)⟩,⟨⟨Z798,Z5242,Z798,Z798⟩,⟨Z1952,(R Z5855 u124 124),Z1952,Z1952⟩,(R u121 Z3057 121),Z4455⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4932,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1103,(R Z5370 u90 90),Z1103,Z1103⟩,⟨Z2404,Z6318,Z2404,Z2404⟩,Z3572⟩,⟨⟨(R u1 Z389 1),(R Z5054 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1373 95),Z5505,(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R Z2663 u116 116),Z6866,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3823⟩,⟨⟨(R u30 Z655 30),(R Z5166 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1744,(R Z5778 u106 106),Z1744,Z1744⟩,⟨(R Z2874 u103 103),(R Z7753 u28 28),(R Z2874 u103 103),(R Z2874 u103 103)⟩,(R Z4215 u106 106)⟩,⟨⟨Z859,(R (R Z5270 u106 106) u112 112),Z859,Z859⟩,⟨Z1976,Z5954,Z1976,Z1976⟩,(R (R Z3258 u125 125) u128 128),(R (R Z4582 u106 106) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4654 u112 112),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z938,Z5291,Z938,Z938⟩,⟨(R (R Z2080 u103 103) u112 112),Z6050,(R (R Z2080 u103 103) u112 112),(R (R Z2080 u103 103) u112 112)⟩,Z3380⟩,⟨⟨Z289,Z4963,Z289,Z289⟩,⟨(R u71 Z1165 71),(R (R Z5390 u90 90) u112 112),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2507,Z6446,Z2507,Z2507⟩,Z3677⟩,⟨⟨(R (R Z491 u90 90) u106 106),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z491 u90 90) u106 106),(R (R Z491 u90 90) u106 106)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5620 u107 107),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6961 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3882⟩,⟨⟨Z705,(R Z5191 u84 84),Z705,Z705⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5810 u107 107),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,(R u57 Z2940 57),(R (R Z4286 u90 90) u112 112)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4707,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u52 Z980 52),(R Z5312 u124 124),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z2209,Z6138,Z2209,Z2209⟩,Z3441⟩,⟨⟨(R u71 Z321 71),(R Z5013 u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1212,(R Z5407 u90 90),Z1212,Z1212⟩,⟨(R u52 Z2563 52),(R Z6542 u28 28),(R u52 Z2563 52),(R u52 Z2563 52)⟩,Z3735⟩,⟨⟨(R u108 (R u76 Z585 76) 108),(R Z5116 u84 84),(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R u95 Z1604 95),(R Z5645 u124 124),(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u126 Z2807 126),Z7329,(R u126 Z2807 126),(R u126 Z2807 126)⟩,Z4099⟩,⟨⟨(R u95 (R u71 Z751 71) 95),Z5211,(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨(R (R Z1921 u69 69) u103 103),Z5836,(R (R Z1921 u69 69) u103 103),(R (R Z1921 u69 69) u103 103)⟩,Z3018,(R Z4362 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4916 u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u93 Z1067 93),(R Z5346 u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z2339,Z6246,Z2339,Z2339⟩,Z3517⟩,⟨⟨(R u71 Z361 71),(R (R Z5040 u112 112) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R (R Z5479 u107 107) u124 124),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2629,Z6726,Z2629,Z2629⟩,Z3778⟩,⟨⟨Z629,(R (R (R Z5150 u84 84) u106 106) u112 112),Z629,Z629⟩,⟨(R u65 Z1700 65),(R (R (R Z5754 u106 106) u107 107) u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2849,(R Z7578 u28 28),Z2849,Z2849⟩,(R Z4170 u84 84)⟩,⟨⟨(R u1 Z817 1),Z5246,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1957,(R Z5860 u124 124),Z1957,Z1957⟩,(R u126 Z3205 126),Z4466⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z4936,(R (R Z166 u12 12) u36 36),(R (R Z166 u12 12) u36 36)⟩,⟨Z1114,(R (R Z5374 u90 90) u106 106),Z1114,Z1114⟩,⟨Z2413,Z6350,Z2413,Z2413⟩,Z3633⟩,⟨⟨(R u65 Z418 65),(R Z5058 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u95 Z1384 95),(R Z5599 u107 107),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u52 Z2668 52),Z6887,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3830⟩,⟨⟨(R u30 Z664 30),(R Z5171 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1763 u106 106),(R (R Z5788 u106 106) u124 124),(R Z1763 u106 106),(R Z1763 u106 106)⟩,Z2878,Z4235⟩,⟨⟨Z879,(R (R Z5275 u106 106) u124 124),Z879,Z879⟩,⟨(R u7 Z1987 7),Z5970,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3322,(R (R Z4594 u107 107) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4666 u112 112) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R (R Z5296 u112 112) u124 124),Z958,Z958⟩,⟨(R u57 Z2095 57),Z6070,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3386⟩,⟨⟨(R Z294 u69 69),(R Z4982 u107 107),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R (R Z5395 u90 90) u124 124),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨(R u57 Z2522 57),Z6466,(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3692⟩,⟨⟨(R Z515 u12 12),(R (R Z5083 u84 84) u90 90),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u95 (R u93 Z1583 93) 95),Z5626,(R u95 (R u93 Z1583 93) 95),(R u95 (R u93 Z1583 93) 95)⟩,⟨Z2757,Z7079,Z2757,Z2757⟩,(R Z3967 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5197 u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R u100 Z1867 100) u116 116),(R Z5818 u112 112),(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,(R u121 Z2949 121),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4723 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u52 Z989 52),(R (R Z5318 u90 90) u107 107),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z2310,Z6158,Z2310,Z2310⟩,Z3449⟩,⟨⟨(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R Z5019 u106 106) u124 124),(R (R u71 (R Z333 u69 69) 71) u103 103),(R (R u71 (R Z333 u69 69) 71) u103 103)⟩,⟨Z1224,(R Z5412 u90 90),Z1224,Z1224⟩,⟨Z2605,(R Z6566 u28 28),Z2605,Z2605⟩,Z3753⟩,⟨⟨(R u76 Z589 76),(R (R Z5120 u84 84) u112 112),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u95 Z1640 95),(R Z5712 u106 106),(R u95 Z1640 95),(R u95 Z1640 95)⟩,⟨(R u126 Z2815 126),(R Z7413 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4114 u124 124)⟩,⟨⟨(R Z779 u12 12),(R Z5220 u124 124),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1925,(R (R Z5841 u112 112) u124 124),Z1925,Z1925⟩,(R u57 Z3022 57),(R Z4430 u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4921 u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1079,(R (R Z5350 u90 90) u124 124),Z1079,Z1079⟩,⟨(R Z2346 u125 125),Z6270,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3534⟩,⟨⟨(R u71 Z365 71),(R Z5045 u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5488 u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2655,Z6795,Z2655,Z2655⟩,Z3801⟩,⟨⟨(R u93 Z637 93),(R (R (R Z5155 u84 84) u106 106) u124 124),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1712,(R (R (R Z5759 u106 106) u107 107) u124 124),Z1712,Z1712⟩,⟨Z2853,(R Z7592 u28 28),Z2853,Z2853⟩,(R Z4189 u90 90)⟩,⟨⟨(R u65 Z843 65),Z5262,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1965,(R Z5864 u124 124),Z1965,Z1965⟩,(R (R Z3232 u61 61) u64 64),Z4539⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4942 u90 90) u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z5378 u90 90) u106 106),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2427,Z6370,Z2427,Z2427⟩,Z3645⟩,⟨⟨(R u65 Z427 65),(R (R Z5064 u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1426 76),(R Z5606 u124 124),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u52 Z2675 52),(R Z6891 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩,Z3840⟩,⟨⟨Z680,(R (R (R Z5176 u84 84) u112 112) u124 124),Z680,Z680⟩,⟨(R Z1788 u36 36),(R Z5793 u107 107),(R Z1788 u36 36),(R Z1788 u36 36)⟩,(R u52 Z2897 52),(R Z4247 u124 124)⟩,⟨⟨Z897,(R Z5279 u107 107),Z897,Z897⟩,⟨(R u7 Z1995 7),Z5986,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3337,(R Z4606 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z967 u84 84),(R Z5301 u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R (R Z2131 u106 106) u107 107),Z6090,(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,Z3415⟩,⟨⟨(R u7 Z304 7),Z4986,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1183,(R (R Z5399 u90 90) u112 112),Z1183,Z1183⟩,⟨(R u121 Z2538 121),(R Z6494 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3708⟩,⟨⟨(R u76 Z525 76),(R (R Z5087 u84 84) u90 90),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u95 Z1589 95),(R Z5632 u112 112),(R u95 Z1589 95),(R u95 Z1589 95)⟩,⟨(R Z2766 u125 125),(R Z7134 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩,(R Z4058 u90 90)⟩,⟨⟨(R u71 Z736 71),(R (R Z5201 u90 90) u112 112),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1894,(R Z5826 u124 124),Z1894,Z1894⟩,(R u121 Z2955 121),(R (R Z4306 u90 90) u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4905 u84 84) u90 90),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1049 u29 29),(R Z5324 u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6186,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u7 Z337 7),(R Z5026 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1231 u84 84),(R Z5416 u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2611,Z6634,Z2611,Z2611⟩,Z3758⟩,⟨⟨(R u76 Z593 76),(R (R Z5125 u84 84) u124 124),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u1 Z1666 1),(R (R Z5736 u112 112) u124 124),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2826,(R Z7450 u28 28),Z2826,Z2826⟩,(R Z4123 u84 84)⟩,⟨⟨Z787,(R Z5238 u107 107),Z787,Z787⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z5848 u112 112) u124 124),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u57 Z3032 57),Z4446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4927 u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1088,(R (R Z5366 u90 90) u112 112),Z1088,Z1088⟩,⟨(R u126 Z2394 126),Z6298,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3550⟩,⟨⟨(R u71 Z369 71),(R Z5049 u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1363 u28 28) u31 31),Z5500,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2659,Z6811,Z2659,Z2659⟩,Z3808⟩,⟨⟨(R Z647 u69 69),(R (R Z5160 u84 84) u107 107),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1730,(R (R Z5769 u106 106) u112 112),Z1730,Z1730⟩,⟨Z2860,Z7631,Z2860,Z2860⟩,Z4203⟩,⟨⟨(R u65 Z851 65),(R Z5266 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1972,(R Z5869 u124 124),Z1972,Z1972⟩,Z3254,(R Z4567 u106 106)⟩⟩,⟨⟨⟨Z268,(R Z4946 u90 90),Z268,Z268⟩,⟨(R u7 Z1135 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2451 u103 103) u112 112),Z6390,(R (R Z2451 u103 103) u112 112),(R (R Z2451 u103 103) u112 112)⟩,Z3661⟩,⟨⟨Z436,(R Z5068 u84 84),Z436,Z436⟩,⟨(R u95 (R u93 Z1487 93) 95),(R Z5611 u106 106),(R u95 (R u93 Z1487 93) 95),(R u95 (R u93 Z1487 93) 95)⟩,⟨(R u52 Z2684 52),Z6896,(R u52 Z2684 52),(R u52 Z2684 52)⟩,Z3860⟩,⟨⟨Z689,(R (R Z5181 u84 84) u124 124),Z689,Z689⟩,⟨(R u100 Z1794 100),(R (R Z5797 u107 107) u112 112),(R u100 Z1794 100),(R u100 Z1794 100)⟩,Z2914,(R Z4263 u90 90)⟩,⟨⟨(R Z913 u84 84),(R (R Z5283 u107 107) u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z2044,Z6010,Z2044,Z2044⟩,Z3353,Z4627⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27692 ok27692)
