import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s17293 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 138001058578458) (lf 155653) (lf 155653)) (lf 12349489300) (lf 123160269340878) (lf 3506559)) (node (node (lf 9731940489) (lf 882806691430170636) (lf 9731940489) (lf 9731940489)) (lf 12953526449) (lf 1630363545496207434) (lf 109963645616186)) (node (lf 6375858207) (lf 1663051) (lf 1153058410315186360) (lf 9150611975841031946284)) (node (lf 26941055131661) (lf 14295916693) (lf 3522875) (lf 9150611993433217990732))) (node (node (node (lf 4630618117) (lf 1130534359494672422) (lf 4630618117) (lf 4630618117)) (lf 7010591510958326464662) (lf 15369789635) (lf 7822194192156302082076)) (node (node (lf 12013723795) (lf 909828289865531414) (lf 12013723795) (lf 12013723795)) (lf 55531042054213) (lf 16040902862) (lf 125357748158536)) (node (lf 123158188507292) (lf 8707854109071898132676) (lf 17249018081) (lf 8486466144289054965814)) (node (lf 3288719403) (lf 1761431) (lf 3539285) (lf 138003608412254))) (node (node (node (lf 13422895236) (lf 1130517868430622782) (lf 13422895236) (lf 13422895236)) (lf 1126004372998078618) (lf 130307497435301) (lf 7822338307344378200092)) (node (node (lf 100066162565266) (lf 909828290939273254) (lf 100066162565266) (lf 100066162565266)) (lf 125908377182341) (lf 2056371) (lf 125359358771296)) (node (lf 8338730055520019054755) (lf 16040730831) (lf 3293453) (lf 125356808634426)) (node (lf 16040452267) (lf 136354475983048) (lf 3539297) (lf 1130534357481406472))) (node (node (node (lf 385055) (lf 828755799051681800) (lf 385055) (lf 385055)) (lf 106115691372703) (lf 16040911015) (lf 100067101294636)) (node (node (lf 1286173) (lf 999906881764573252) (lf 1286173) (lf 1286173)) (lf 126458200129730) (lf 7986667575) (lf 8412580083304722071596)) (node (lf 127005875298467) (lf 1728595) (lf 3195173) (lf 9150539933640156676168)) (node (lf 1466419) (lf 6510321741) (lf 3449251) (lf 1130525562193559572)))) (node (node (node (node (lf 1204357) (lf 1130525562596212762) (lf 1204357) (lf 1204357)) (lf 1499191) (lf 122609909481630) (lf 112160655638556)) (node (node (lf 11879456905) (lf 1071957875780075532) (lf 11879456905) (lf 11879456905)) (lf 1614019) (lf 893029) (lf 125356808634426)) (node (lf 1826975) (lf 614467) (lf 761917) (lf 7527109351664846848054)) (node (lf 97318390292645) (lf 14295802005) (lf 3440961) (lf 9150611997831264501844))) (node (node (node (lf 13221568645) (lf 1130514568553513002) (lf 13221568645) (lf 13221568645)) (lf 9076653869361651826838) (lf 1035953273856082082) (lf 94568469331996)) (node (node (lf 1220629) (lf 8560226081394077073430) (lf 1220629) (lf 1220629)) (lf 125907571876035) (lf 131407076245678) (lf 123158993305676)) (node (lf 2617548835) (lf 8707854107422429315212) (lf 3187075) (lf 8486529194683838267446)) (node (lf 3154468903) (lf 14430150857) (lf 3490135) (lf 1130488177992351752))) (node (node (node (lf 9887652997286160605188) (lf 1130517869235929162) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 4094124077) (lf 1062975421309026468) (lf 9150503880653881835548)) (node (node (lf 1543675913) (lf 936849888971980842) (lf 1543675913) (lf 1543675913)) (lf 8412670170696942895236) (lf 1126035161941164210) (lf 1867876)) (node (lf 1315106069256880132) (lf 1827023) (lf 3244303) (lf 7896161332227578953792)) (node (lf 8781505959783715651750) (lf 6375956507) (lf 3506533) (lf 1130500272888872972))) (node (node (node (lf 1695889) (lf 936849886690279432) (lf 1695889) (lf 1695889)) (lf 864796144299327646) (lf 66527500755045) (lf 116559775957036)) (node (node (lf 10537361549) (lf 999910180299456586) (lf 10537361549) (lf 10537361549)) (lf 44535120437257) (lf 16577781975) (lf 109962706092076)) (node (lf 126456052433063) (lf 14430150867) (lf 3227943) (lf 8486529204579442917448)) (node (lf 1466531) (lf 6241755165) (lf 3219847) (lf 1130496975025029142)))) (node (node (node (node (lf 1597587) (lf 1130517866685792292) (lf 1597587) (lf 1597587)) (lf 101717107957927) (lf 193520556802128) (lf 125354795368476)) (node (node (lf 1204243) (lf 8560226075896518934540) (lf 1204243) (lf 1204243)) (lf 1663171) (lf 7315693613) (lf 116561118134336)) (node (lf 14966579351) (lf 1679437) (lf 2056413) (lf 7822284278442500816950)) (node (lf 130304007577765) (lf 1540295950055694418) (lf 3408201) (lf 125358687682646))) (node (node (node (lf 11074183301) (lf 1130507971886301232) (lf 11074183301) (lf 11074183301)) (lf 136902151184567) (lf 107598678076771388835266596) (lf 7084387479601361141788)) (node (node (lf 10537312389) (lf 7453277329477995986980) (lf 10537312389) (lf 10537312389)) (lf 117111747322053) (lf 811091) (lf 136353133035596)) (node (lf 11476967587) (lf 6376005711) (lf 3318163) (lf 136351656640566)) (node (lf 7449468967) (lf 16711868617) (lf 3473755) (lf 1130500272620437512))) (node (node (node (lf 112710479093893) (lf 1130534361910591562) (lf 112710479093893) (lf 112710479093893)) (lf 4094009373) (lf 61029808365607) (lf 117658213859356)) (node (node (lf 3959660571) (lf 8560226092389193351210) (lf 3959660571) (lf 3959660571)) (lf 15503843529) (lf 2023543) (lf 7527091331768779194412)) (node (lf 11611185285) (lf 44535523156041) (lf 3293463) (lf 117660629778496)) (node (lf 1369129474381430800) (lf 1558297154291318810) (lf 3285391) (lf 1130525561656688652))) (node (node (node (lf 113261375897744) (lf 8560172030501967134728) (lf 113261375897744) (lf 113261375897744)) (lf 1581121) (lf 136904835916005) (lf 1409068)) (node (node (lf 14832345237) (lf 1071978769453793374) (lf 14832345237) (lf 14832345237)) (lf 1477237857281671176) (lf 2039929) (lf 112161729380396)) (node (lf 102815948431523) (lf 14430134419) (lf 3309867) (lf 136352864600136)) (node (lf 12282388627) (lf 14832803997) (lf 3441021) (lf 1130514567211335702)))) (node (node (node (node (lf 872488965) (lf 1130500274633703462) (lf 872488965) (lf 872488965)) (lf 101717107859607) (lf 1843409) (lf 6715389547731715719196)) (node (node (lf 10403094675) (lf 8560172037099036901396) (lf 10403094675) (lf 10403094675)) (lf 15235375299) (lf 15906480301) (lf 1572928)) (node (lf 15101075613) (lf 44535388872717) (lf 7449862207) (lf 8412634131997808754742)) (node (lf 1062946280693907596) (lf 1761491) (lf 3391829) (lf 126458870415456))) (node (node (node (lf 4899086345) (lf 138001461477438) (lf 4899086345) (lf 4899086345)) (lf 11584834534455804051498) (lf 130307497681061) (lf 7822284264148849655836)) (node (node (lf 1237015) (lf 8560172045895129923620) (lf 1237015) (lf 1237015)) (lf 125907571875973) (lf 2023635) (lf 1736788)) (node (lf 12013854883) (lf 7449862223) (lf 3178765) (lf 109963645616186)) (node (lf 12819243183) (lf 16711950537) (lf 3408225) (lf 1130514566271811592))) (node (node (node (lf 918820095555379332) (lf 1130534363252768862) (lf 918820095555379332) (lf 918820095555379332)) (lf 4362592311) (lf 16040927463) (lf 8486529180390187106332)) (node (node (lf 86871888846994) (lf 882809992917844030) (lf 86871888846994) (lf 86871888846994)) (lf 15503909059) (lf 8121147447) (lf 8412553061706957799468)) (node (lf 1324087980348203042) (lf 8265082710607389065360) (lf 3244315) (lf 8265096218100487585864)) (node (lf 97318457409680) (lf 761941) (lf 3252619) (lf 1130500273425743892))) (node (node (node (lf 5435957261) (lf 7453223273088327909388) (lf 5435957261) (lf 5435957261)) (lf 106115691389105) (lf 128108541542600) (lf 117659958689846)) (node (node (lf 4228112411) (lf 8560289157077627813956) (lf 4228112411) (lf 4228112411)) (lf 1908937) (lf 141303956300009) (lf 117659287601196)) (node (lf 102266125508770) (lf 12544308438262509879316) (lf 3359035) (lf 8412679180088710447180)) (node (lf 12416606357) (lf 794719) (lf 3359103) (lf 1130493676758532122))))) (node (node (node (node (node (lf 286725) (lf 1130507970409906202) (lf 286725) (lf 286725)) (lf 101167016476820) (lf 123160269340830) (lf 94568469331996)) (node (node (lf 1187981) (lf 909828289194442764) (lf 1187981) (lf 1187981)) (lf 17248559289) (lf 1630363545496207402) (lf 112162668904506)) (node (lf 1302683) (lf 5167996995) (lf 2056379) (lf 136350985551916)) (node (lf 24741897609229) (lf 117112149942421) (lf 3350935) (lf 126457528238156))) (node (node (node (lf 9463472261) (lf 1130500274902138922) (lf 9463472261) (lf 9463472261)) (lf 9076653869361651925158) (lf 15369789603) (lf 7895981168451274506268)) (node (node (lf 14161207443) (lf 936849887629803542) (lf 14161207443) (lf 14161207443)) (lf 55531042086981) (lf 16040902830) (lf 1638472)) (node (lf 123158188507280) (lf 8117504253868195217548) (lf 17249018049) (lf 117659958689846)) (node (lf 3288719399) (lf 16577650839) (lf 3359063) (lf 1130480481410842632))) (node (node (node (lf 13422952585) (lf 1130525565012131902) (lf 13422952585) (lf 13422952585)) (lf 1126004372998013082) (lf 1062977070778040516) (lf 7896125283639350624284)) (node (node (lf 117658348609682) (lf 1071957877524906022) (lf 117658348609682) (lf 117658348609682)) (lf 8412670172896167502018) (lf 1859795) (lf 126458870415456)) (node (lf 1351717) (lf 1695947) (lf 3326221) (lf 9150611983537613340730)) (node (lf 12819226791) (lf 136354475966664) (lf 3375461) (lf 1130488178260787212))) (node (node (node (lf 1216014783430770704) (lf 8560081958509419560968) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 105015911309487) (lf 16577781927) (lf 102266124582956)) (node (node (lf 15944730714125) (lf 1044942878038360132) (lf 15944730714125) (lf 15944730714125)) (lf 126458200178888) (lf 16712130791) (lf 8486367059599694495788)) (node (lf 100067236438178) (lf 5839167571) (lf 3227941) (lf 8265105225299742343240)) (node (lf 3959873587) (lf 6510321693) (lf 3506553) (lf 1130534358286712852)))) (node (node (node (node (lf 1335429) (lf 1130534358689366042) (lf 1335429) (lf 1335429)) (lf 34638307680295) (lf 1843297) (lf 116558702215196)) (node (node (lf 1450129) (lf 7674728317161321299980) (lf 1450129) (lf 1450129)) (lf 13624713411) (lf 893005) (lf 1523770)) (node (lf 10671579287) (lf 113263389532354) (lf 1711431637323710524) (lf 7896044233139708969014)) (node (lf 97318390292621) (lf 121510330671253) (lf 3522881) (lf 126458065109076))) (node (node (node (lf 10000375941) (lf 1130525563669954602) (lf 10000375941) (lf 10000375941)) (lf 9076653868811560468630) (lf 1876069) (lf 9150359765465805717532)) (node (node (lf 5704491029) (lf 828755800930730020) (lf 5704491029) (lf 5704491029)) (lf 117111747289283) (lf 974965) (lf 125358016593996)) (node (lf 2885984291) (lf 8707854109071898083468) (lf 3195139) (lf 125356540198966)) (node (lf 4228243499) (lf 16711868629) (lf 3359067) (lf 1130493675550572552))) (node (node (node (lf 9887797112474236461060) (lf 999910175803162698) (lf 9887797112474236461060) (lf 9887797112474236461060)) (lf 4094124061) (lf 1062977070777794724) (lf 8412670146501176623132)) (node (node (lf 18790662164) (lf 999900283755282474) (lf 18790662164) (lf 18790662164)) (lf 8412670172896167501956) (lf 991349) (lf 136354743648356)) (node (lf 11611185315) (lf 1958095) (lf 3293455) (lf 8486457142587358347328)) (node (lf 1450033) (lf 5570650139) (lf 3391851) (lf 138001058463756))) (node (node (node (lf 1433759) (lf 999900281473581064) (lf 1433759) (lf 1433759)) (lf 864796144299262110) (lf 57731273498697) (lf 117659287601196)) (node (node (lf 86322065875085) (lf 999913478834339920) (lf 86322065875085) (lf 86322065875085)) (lf 57729259970569) (lf 16577781943) (lf 7822338316140471222316)) (node (lf 1400875) (lf 14295916739) (lf 3309863) (lf 125357748158536)) (node (lf 1466515) (lf 15101305045) (lf 3375485) (lf 1130500273559961622)))) (node (node (node (node (lf 1597603) (lf 1130525563267301412) (lf 1597603) (lf 1597603)) (lf 105015777091751) (lf 1843423) (lf 126454307012636)) (node (node (lf 1812111379) (lf 855785094202769428) (lf 1812111379) (lf 1812111379)) (lf 1728707) (lf 7315497005) (lf 117660629778496)) (node (lf 12953313437) (lf 44535388921925) (lf 2105581) (lf 105565330604086)) (node (lf 130303739076749) (lf 12618104422856248672278) (lf 3490121) (lf 9150611998930776129622))) (node (node (node (lf 13221666949) (lf 1130514568956166192) (lf 13221666949) (lf 13221666949)) (lf 16711688377) (lf 107598678076773038304034852) (lf 8412553052910864777244)) (node (node (lf 14295474325) (lf 8560081973902582349860) (lf 14295474325) (lf 14295474325)) (lf 125907840344261) (lf 13651122103079349665842) (lf 117661971955796)) (node (lf 12013838499) (lf 7449747535) (lf 3514795) (lf 8412580091001303466042)) (node (lf 7449600047) (lf 15101239497) (lf 3490139) (lf 138001058430984))) (node (node (node (lf 112711552835717) (lf 1130525566220091472) (lf 112711552835717) (lf 112711552835717)) (lf 1564735) (lf 65428391780391) (lf 9150548916650155622428)) (node (node (lf 10404224882845128286226) (lf 8560172052492199690288) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 15503909065) (lf 991351) (lf 7084387488397454164012)) (node (lf 15369347237) (lf 53331750395977) (lf 3490073) (lf 125357211287616)) (node (lf 106114751783085) (lf 1558296054108602394) (lf 3482023) (lf 1130534357749841932))) (node (node (node (lf 1187857) (lf 8560199052099731406856) (lf 1187857) (lf 1187857)) (lf 35738356260913) (lf 128108608659657) (lf 136350985551916)) (node (node (lf 990878240020267148) (lf 8560199085085080240196) (lf 990878240020267148) (lf 990878240020267148)) (lf 1646789) (lf 1693419988264583272) (lf 9150503889449974857772)) (node (lf 837765199746654370) (lf 963886882651390098) (lf 3178801) (lf 8265096220299510841420)) (node (lf 12550824099) (lf 14832738461) (lf 3473789) (lf 1130517865746268182)))) (node (node (node (node (lf 2483101701) (lf 1130507971215212582) (lf 2483101701) (lf 2483101701)) (lf 135802102669479) (lf 827491) (lf 6862963500321660567580)) (node (node (lf 12013707411) (lf 8560226080294565445652) (lf 12013707411) (lf 12013707411)) (lf 1613893) (lf 130307430383788) (lf 136352327729216)) (node (lf 15101075601) (lf 112713566560397) (lf 210014640652382) (lf 8486421108292781178934)) (node (lf 1062944631225090188) (lf 14430134423) (lf 3424597) (lf 126459138850916))) (node (node (node (lf 9664798852) (lf 138003608961118) (lf 9664798852) (lf 9664798852)) (lf 11584834534455804051482) (lf 130307766132933) (lf 8412580074508629049372)) (node (node (lf 5838921751) (lf 8560226089090658467876) (lf 5838921751) (lf 5838921751)) (lf 125908377247941) (lf 2023603) (lf 136353669906516)) (node (lf 15235080355) (lf 14027448523) (lf 3195149) (lf 112162668904506)) (node (lf 16040468655) (lf 123159665344712) (lf 3440993) (lf 1130517864806744072))) (node (node (node (lf 918828891648401540) (lf 8559919828922833928200) (lf 918828891648401540) (lf 918828891648401540)) (lf 4228341815) (lf 16577798375) (lf 125354795368476)) (node (node (lf 102265185861787) (lf 909831590682116158) (lf 102265185861787) (lf 102265185861787)) (lf 15503909071) (lf 974951) (lf 102266124582956)) (node (lf 1324114368627269666) (lf 941365585509941392) (lf 3277083) (lf 8412670170690432434248)) (node (lf 864788446912544912) (lf 761933) (lf 3375481) (lf 1130507970007253012))) (node (node (node (lf 3288473609) (lf 8560027917512914272268) (lf 3288473609) (lf 3288473609)) (lf 12953575609) (lf 136355080093896) (lf 1490998)) (node (lf 6375596059) (lf 15638012041) (lf 16712130745) (lf 8412724198492798189612)) (node (lf 102266259726498) (lf 12544308434414017740820) (lf 3391803) (lf 8412724216084984234060)) (node (lf 12013838485) (lf 6510338135) (lf 3383707) (lf 1130494776270176282))))) (node (node (node (node (node (lf 286739) (lf 1130514567479771162) (lf 286739) (lf 286739)) (lf 11946721428) (lf 123160269275294) (lf 100066027552796)) (node (node (lf 11879456909) (lf 936849886958714892) (lf 11879456909) (lf 11879456909)) (lf 1153027620231119024) (lf 1630362445313294378) (lf 116560715481146)) (node (lf 1302679) (lf 630859) (lf 893021) (lf 7084387493895012302902)) (node (lf 26941055082509) (lf 14832804037) (lf 3375425) (lf 123159530176596))) (node (node (node (lf 10000343173) (lf 138001058709546) (lf 10000343173) (lf 10000343173)) (lf 9076653869361651925142) (lf 15504007363) (lf 8412490002516081475612)) (node (node (lf 14161240211) (lf 1044936278686892054) (lf 14161240211) (lf 14161240211)) (lf 97926090784102505085681668) (lf 16040706222) (lf 136352864600136)) (node (lf 123158188490896) (lf 8707800064226900869260) (lf 17248821441) (lf 9150548930943806783542)) (node (lf 4228259887) (lf 14967038103) (lf 3408215) (lf 1130484879457419272))) (node (node (node (lf 1155085) (lf 1130534361105285182) (lf 1155085) (lf 1155085)) (lf 1126002723126591642) (lf 1062977070778040484) (lf 8412634117704157593628)) (node (node (lf 117659959222418) (lf 8560081977201117233194) (lf 117659959222418) (lf 117659959222418)) (lf 7822338331541218279556) (lf 1859763) (lf 1835104)) (node (lf 1315075282931302404) (lf 14966972619) (lf 3162383) (lf 8265042170506912530496)) (node (lf 16040452263) (lf 6241804315) (lf 3391845) (lf 1130493675819008012))) (node (node (node (lf 1302673) (lf 855785093397463048) (lf 1302673) (lf 1302673)) (lf 105015911309471) (lf 9076870068535266394278) (lf 105564659515436)) (node (node (lf 10478164998020038606868) (lf 1071964475802632260) (lf 10478164998020038606868) (lf 10478164998020038606868)) (lf 1646665) (lf 16712130775) (lf 105564659515436)) (node (lf 126455515504802) (lf 696403) (lf 3162407) (lf 117661166649416)) (node (lf 1499315) (lf 6241820749) (lf 3539321) (lf 1130488178931875862)))) (node (node (node (node (lf 1597573) (lf 1130496975964553252) (lf 1597573) (lf 1597573)) (lf 34638307581975) (lf 1585320401457348688) (lf 117658213859356)) (node (node (lf 1712273) (lf 8560172032700990390284) (lf 1712273) (lf 1712273)) (lf 14161584323) (lf 892973) (lf 136351925076026)) (node (lf 12819095707) (lf 13826097355) (lf 2105595) (lf 8264979114614571089974)) (node (lf 130303739125925) (lf 990909030104334484) (lf 3547567) (lf 136353669906516))) (node (node (node (lf 11074117765) (lf 1130534359763107882) (lf 11074117765) (lf 11074117765)) (lf 12953526455) (lf 107598678076773038304280644) (lf 100066027552796)) (node (node (lf 10537312403) (lf 7453250307880231714852) (lf 10537312403) (lf 10537312403)) (lf 125907840311491) (lf 958547) (lf 126457528238156)) (node (lf 2886000675) (lf 1695823) (lf 3252619) (lf 9150611981338590085174)) (node (lf 7449468971) (lf 15101255881) (lf 3391835) (lf 1130494775062216712))) (node (node (node (lf 9887797121270329483268) (lf 1130525565817438282) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 4362575917) (lf 1892455) (lf 116558702215196)) (node (node (lf 1269787) (lf 8560172049193664806954) (lf 1269787) (lf 1269787)) (lf 14430052547) (lf 958565) (lf 1884262)) (node (lf 125905692565667) (lf 16040845519) (lf 3227927) (lf 116561118134336)) (node (lf 11215908654132681342992) (lf 1558297154291384394) (lf 3441003) (lf 1130514566540247052))) (node (node (node (lf 1695903) (lf 1044936277747367944) (lf 1695903) (lf 1695903)) (lf 864796144030826654) (lf 66527500755017) (lf 123156845821996)) (node (node (lf 121506572230805) (lf 1044949475108126800) (lf 121506572230805) (lf 121506572230805)) (lf 57729796874249) (lf 16577650871) (lf 7896125292435443646508)) (node (lf 3959791659) (lf 14295916691) (lf 3195179) (lf 9150611991234194735176)) (node (lf 12550856883) (lf 15101305037) (lf 3391869) (lf 138001058545686)))) (node (node (node (node (lf 106663500726404) (lf 1130534359360454692) (lf 106663500726404) (lf 106663500726404)) (lf 105015777091735) (lf 15101321425) (lf 1277980)) (node (node (lf 1812127763) (lf 936849887495585812) (lf 1812127763) (lf 1812127763)) (lf 1859779) (lf 15906676941) (lf 123158187999296)) (node (lf 15101075615) (lf 44535388921869) (lf 1941725) (lf 7527172402059630149686)) (node (lf 792728653582860428) (lf 1540295949585891350) (lf 3178833) (lf 126458199326806))) (node (node (node (lf 13221798021) (lf 1130525564072607792) (lf 13221798021) (lf 13221798021)) (lf 136352328261814) (lf 130307766132963) (lf 102265050841116)) (node (node (lf 14295408773) (lf 909828290805055524) (lf 14295408773) (lf 14295408773)) (lf 125908377215173) (lf 2056439) (lf 123159530176596)) (node (lf 15235063971) (lf 6375989323) (lf 3547567) (lf 105565599039546)) (node (lf 11879702699) (lf 16711950549) (lf 3318163) (lf 1130507969201946632))) (node (node (node (lf 112711552966797) (lf 1071971068376105040) (lf 112711552966797) (lf 112711552966797)) (lf 35738356244535) (lf 15638257891) (lf 8412724189696705167388)) (node (node (lf 102815008792731) (lf 8560226095687728234544) (lf 102815008792731) (lf 102815008792731)) (lf 14430101699) (lf 8121147495) (lf 7379535393577343860780)) (node (lf 15369281669) (lf 12396644407632502259728) (lf 3522841) (lf 7822338331533634011208)) (node (lf 106114751766673) (lf 1810525) (lf 3359091) (lf 1130494775867523092))) (node (node (node (lf 1140957193) (lf 8560226073697495678984) (lf 1140957193) (lf 1140957193)) (lf 1441187619047702576) (lf 136904835915977) (lf 102266795671606)) (node (node (lf 1302559) (lf 8781560013969997512772) (lf 1302559) (lf 1302559)) (lf 13490495625) (lf 1693419988264583272) (lf 116559775957036)) (node (lf 95669055742114) (lf 51132995625029) (lf 3211569) (lf 8412670172889455689804)) (node (lf 12550824083) (lf 1008927826794610844) (lf 3506557) (lf 1130525562327777302)))) (node (node (node (node (lf 1409392645) (lf 1130514568285077542) (lf 1409392645) (lf 1409392645)) (lf 105015642742935) (lf 843875) (lf 7084324429206577840156)) (node (node (lf 14161191059) (lf 855785094336987158) (lf 14161191059) (lf 14161191059)) (lf 46734412161093) (lf 909415) (lf 112163608428616)) (node (lf 105563720745104) (lf 121509793800333) (lf 210014640652350) (lf 116560447045686)) (node (lf 1062946280693858444) (lf 1827031) (lf 3473749) (lf 136354743648356))) (node (node (node (lf 109960827576452) (lf 138004682702958) (lf 109960827576452) (lf 109960827576452)) (lf 11584825526706189451290) (lf 130307766132901) (lf 8486367050803601473564)) (node (node (lf 10256777044239291965458) (lf 8781695104366632828964) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 117111747289221) (lf 2056419) (lf 1753174)) (node (lf 12013887651) (lf 1712335) (lf 3244301) (lf 116560715481146)) (node (lf 11745452199) (lf 136354475983060) (lf 3490145) (lf 1130525561388253192))) (node (node (node (lf 918828892453707908) (lf 8559982879317617229832) (lf 918828892453707908) (lf 918828892453707908)) (lf 106115691405495) (lf 15638257831) (lf 9150611967044938924060)) (node (node (lf 102265051635858) (lf 909834889216999492) (lf 102265051635858) (lf 102265051635858)) (lf 117661570236610) (lf 974935) (lf 9150422824656682041388)) (node (lf 1324114369164197927) (lf 1008921229322158224) (lf 3293467) (lf 8486457146985404858440)) (node (lf 105564995960976) (lf 761885) (lf 3408249) (lf 1130514567077117972))) (node (node (node (lf 5435957257) (lf 8560054939110678544396) (lf 5435957257) (lf 5435957257)) (lf 12953575601) (lf 136355080077512) (lf 136351656640566)) (node (lf 4228112407) (lf 15638012101) (lf 141303956185273) (lf 123156845821996)) (node (lf 1417261) (lf 12544308438262509764628) (lf 3440955) (lf 123158993305676)) (node (lf 12416491669) (lf 778327) (lf 3408255) (lf 1130496975293464602))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1130517866014703642) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 12349374612) (lf 1008928926440472734) (lf 105563585773596)) (node (node (lf 1187977) (lf 1044936278015803404) (lf 1187977) (lf 1187977)) (lf 1597507) (lf 1941613) (lf 123157785346106)) (node (lf 1564831) (lf 647243) (lf 892989) (lf 7379535399074901999670)) (node (lf 59926672416805) (lf 14832803989) (lf 3408193) (lf 125358553464916))) (node (node (node (lf 11074084997) (lf 1130507971483648042) (lf 11074084997) (lf 11074084997)) (lf 9076626847213796245654) (lf 15504007331) (lf 8486276978811053899804)) (node (node (lf 7748434236364146507923) (lf 8560172038198548529174) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 117111478853827) (lf 131407076245678) (lf 116561923440716)) (node (lf 1335331) (lf 8707854109071898132620) (lf 141303889002688) (lf 123157516910646)) (node (lf 7449485359) (lf 15101255893) (lf 3424599) (lf 1130485978969063432))) (node (node (node (lf 24740152582149) (lf 1130514570298343492) (lf 24740152582149) (lf 24740152582149)) (lf 4362575931) (lf 1044961022799544484) (lf 112160655638556)) (node (node (lf 117659959279767) (lf 882806693443436586) (lf 117659959279767) (lf 117659959279767)) (lf 8412634141899923931268) (lf 1728691) (lf 136354475212896)) (node (lf 10773348923200854310916) (lf 16040714443) (lf 3211535) (lf 112163071557696)) (node (lf 16040583343) (lf 6241738779) (lf 3424613) (lf 1130496974353940492))) (node (node (node (lf 1433745) (lf 882806691161735176) (lf 1433745) (lf 1433745)) (lf 864796144299327662) (lf 1908841) (lf 112161729380396)) (node (node (lf 10537361557) (lf 936859785516154954) (lf 10537361557) (lf 10537361557)) (lf 57729796874309) (lf 16712130743) (lf 8265042159511796252716)) (node (lf 126456052375714) (lf 712787) (lf 3211559) (lf 123158724870216)) (node (lf 1532083) (lf 6241820701) (lf 3187075) (lf 1130494776001740822)))) (node (node (node (node (lf 1335443) (lf 1130507971080994852) (lf 1335443) (lf 1335443)) (lf 11437512784544503578646) (lf 193520556818524) (lf 123155772080156)) (node (node (lf 14027202705) (lf 8781559983183671934988) (lf 14027202705) (lf 14027202705)) (lf 15235326147) (lf 7315693645) (lf 112163071557696)) (node (lf 12819095703) (lf 13826089154) (lf 2056429) (lf 7527136373262611120182)) (node (lf 97318390243469) (lf 1761367) (lf 3342661) (lf 123159664394326))) (node (node (node (lf 13221601413) (lf 138001058758704) (lf 13221601413) (lf 13221601413)) (lf 16711622839) (lf 107598678076773038304280612) (lf 9150404801462079504412)) (node (node (lf 14295408787) (lf 8560054952304818077732) (lf 14295408787) (lf 14295408787)) (lf 125908377182403) (lf 974931) (lf 1671244)) (node (lf 11208532131) (lf 5436465227) (lf 3260675) (lf 126456051843126)) (node (lf 4228243495) (lf 16711950551) (lf 3440987) (lf 1130496974085505032))) (node (node (node (lf 112711552868493) (lf 1130531063375659082) (lf 112711552868493) (lf 112711552868493)) (lf 4362575901) (lf 61029942616103) (lf 8412679153700431380508)) (node (node (lf 1946378259) (lf 8781559999676346351658) (lf 1946378259) (lf 1946378259)) (lf 15503794371) (lf 958549) (lf 2031736)) (node (lf 15369281699) (lf 1712209) (lf 3277079) (lf 8412679173491640680512)) (node (lf 1369121227842879504) (lf 1558297154291384346) (lf 3457387) (lf 1130517865075179532))) (node (node (node (lf 1695919) (lf 1071957875511640072) (lf 1695919) (lf 1695919)) (lf 860289795624386718) (lf 66527500738633) (lf 125355869110316)) (node (node (lf 10537312397) (lf 1071971072872398928) (lf 10537312397) (lf 10537312397)) (lf 1477237857751474244) (lf 1117028512710705334) (lf 8412634126500250615852)) (node (lf 10994520702001000833058) (lf 14430134467) (lf 3260715) (lf 126457259802696)) (node (lf 12282388643) (lf 14832804045) (lf 3416479) (lf 1130507970141470742)))) (node (node (node (node (lf 1089541) (lf 1130496976098770982) (lf 1089541) (lf 1089541)) (lf 135802505339063) (lf 1843421) (lf 136349911810076)) (node (node (lf 10134659219) (lf 1044936278552674324) (lf 10134659219) (lf 10134659219)) (lf 14161633475) (lf 15906676909) (lf 125357211287616)) (node (lf 12953297041) (lf 42336231399437) (lf 140754267504860) (lf 109963377180726)) (node (lf 1062946280693907620) (lf 1540295950055694358) (lf 3375445) (lf 125359358771296))) (node (node (node (lf 1122313) (lf 1130534360165761072) (lf 1122313) (lf 1122313)) (lf 34638576050203) (lf 128108474425509) (lf 9150422815860589019164)) (node (node (lf 954848892909928580) (lf 1071957877390688292) (lf 954848892909928580) (lf 954848892909928580)) (lf 117111478853765) (lf 2023651) (lf 125358553464916)) (node (lf 11476983971) (lf 7449731147) (lf 3383707) (lf 7527172404258653405242)) (node (lf 11879702695) (lf 16711852233) (lf 3375457) (lf 1130511267736879112))) (node (node (node (lf 774704907479523460) (lf 1130534362313244752) (lf 774704907479523460) (lf 774704907479523460)) (lf 4362592315) (lf 128108608643239) (lf 123155772080156)) (node (node (lf 102814874558611) (lf 8781695110963702595632) (lf 102814874558611) (lf 102814874558611)) (lf 15503843523) (lf 8121147479) (lf 7527109346167288709164)) (node (lf 1026915284114751620) (lf 1008921229322191048) (lf 3195163) (lf 9150503904843137646664)) (node (lf 105564995961004) (lf 794717) (lf 3391859) (lf 1130496974890811412))) (node (node (node (lf 3288473613) (lf 8560289124092278980616) (lf 3288473613) (lf 3288473613)) (lf 175926223028284) (lf 136904835899593) (lf 109963377180726)) (node (node (lf 2080595991) (lf 8560226106682844512324) (lf 2080595991) (lf 2080595991)) (lf 14027399305) (lf 206716307161204) (lf 8412679162496524402732)) (node (lf 102266259734699) (lf 12544308438262509879364) (lf 3522871) (lf 9150539935839179931724)) (node (lf 12416606373) (lf 6510338135) (lf 3539325) (lf 1130534358420930582)))) (node (node (node (node (lf 2483134469) (lf 1130525563401519142) (lf 2483134469) (lf 2483134469)) (lf 135801968320663) (lf 15504023779) (lf 7527046286976412385308)) (node (node (lf 10403111059) (lf 882806692101259286) (lf 10403111059) (lf 10403111059)) (lf 55530505183301) (lf 909391) (lf 116561655005256)) (node (lf 123155906789520) (lf 130305886822541) (lf 210014640521278) (lf 8412679167994082541622)) (node (lf 1433647) (lf 2023639) (lf 3490133) (lf 136354877866086))) (node (node (node (lf 109960827576452) (lf 1130514569895690302) (lf 109960827576452) (lf 109960827576452)) (lf 1126004372998078634) (lf 128108474179749) (lf 105563585773596)) (node (node (lf 118209782145171) (lf 828755801064947750) (lf 118209782145171) (lf 118209782145171)) (lf 125907840311429) (lf 2056403) (lf 136353804124246)) (node (lf 15235113123) (lf 14966989007) (lf 3260685) (lf 123157785346106)) (node (lf 12819226795) (lf 136353804878024) (lf 3514795) (lf 1130531058946473992))) (node (node (node (lf 253969) (lf 8560027915313891016712) (lf 253969) (lf 253969)) (lf 106115691405471) (lf 15504007335) (lf 126454307012636)) (node (node (lf 102265185853586) (lf 936856486981271620) (lf 102265185853586) (lf 102265185853586)) (lf 126457663258818) (lf 974903) (lf 7822284272944942678060)) (node (lf 10847144912193109418018) (lf 1008921229187940496) (lf 3440925) (lf 116561655005256)) (node (lf 105564995944592) (lf 6510321749) (lf 3424633) (lf 1130517865612050452))) (node (node (node (lf 5436219409) (lf 8560081960708442816524) (lf 5436219409) (lf 5436219409)) (lf 17248559295) (lf 7449698347) (lf 105565599039546)) (node (lf 6375596055) (lf 15638012041) (lf 16712016057) (lf 125355869110316)) (node (lf 26941055131685) (lf 14295916741) (lf 3506491) (lf 125358016593996)) (node (lf 12349489316) (lf 778319) (lf 3441023) (lf 1130500273828397082))))))
set_option maxRecDepth 524288 in
private def p17293 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x140c0c5817693f306ec25249f79356018a4fac503031205e24f9c23702dd27c61eb836707ee0f3a4f1c08b13c527be281810d037209aa4f1c97b098212d44ca89e30455273626589cc93db143c281819d033627ae0da817a93d3140c4ee457b8bde15ea4f3c22d044927962b885418b6a15024f1c1b703b926b6042818f135927864ca87fe8b13177c2c449df828608124eec137037a05ea4edc1b702c513d627a89d98a1617742f785ec93af009c102496d80ca25b24eac519094a202a4e9c4a50fed13de26584f68a6714cc2cf49d1836e259a4e7c35f081d273626984f48f8f13043e345ad8bde16b22efc5e10bbd272e401897b0fdd20064bd8800939316a42df8600938f132c26984f789ee0d941ec85dd06f216662f78598938b146440449c384f220024e0c44d094126fe26e83fb0a3d26f641f8337108909a6281826893770434137426982f205dc007806b04d125ee085897a9373078c12d823a92e7020c4b949a9868212923e3c7c7040126464d487fc8807100c3d4480d838e12923e3c09913211f1603684a48a5b00244974529901a1f143e34041804e0102133c93d1051069e0d380630a9214b42b485450a5215cc133499d837e140c0bb817b02fa049c4ce42678a0625fc1048267136f09c40e847d78fd21f5c06487ae936b01ec03b87a2901b06140c0880c8103020401d492d80c624b405e49b380fe018a2bcc5fb0af126c6036826e8f8b05fc3e24981804a24da4bbc503098212d40838981044e09ba0e7c977039d26be104897e923f12cc285891f0ba917e628f850b123e17e24d6c02d00ad0e961a483a4935715142f385389343008c02b493b8a22008c01280f2905f04b40ad4825801e05ea3e5c1bf02f50e961d28408868b0d144cc898712761f2c41247ed927a20123e5c82f03aa0d1449d89990386140c083826b04de08743f687ca933f05b4345498d80fe0ccc4bc47ed8fda263407b8077030209c40d6899f00e20cb44bc499f80d2046c202883b07f21bf24c6c4c11002264c0738200905f24ec417496d804a00ea49dc1c313010d160e1896d025e26340838344925b15342ec8548868b070c041896d005a24ec0ea850304d609bc0388271043a03a44d0817d125a267c4d38345135203dc23f87f0935311fc40249a7934a202407f87e4934b03dc07d87f4925b20bc19689a500f600ec3d489a3067624b24d2c1a712f1268e03f807b0f75268626089730401267e3fe80f70fd125ce0778972931b084c0b1455b8ba2156a4b6c4c112da084c0ff496d838625b249dc503026e05ea41ec20904e224ea0eac1d5132a20da0eac1d5131a143c0e58197037e260441e499d8346140c03189790a9209c429682670ad208240ac41d5820e07524c4c97512f2215c4b8898283ab26844ce899f0f8207544c4811d01de1f8c41e80c9042a1fda074c0e913252686281898904cd267e4ce802d03aa00ea49dc1cd127605624cec98d133726544ccc50f0a0606640ce81bf133107564c6850f0a060194033826b03aa020c0cc819d133304c40bd49978bd2151a4cac1070a0606e413e826a931b263441e49938a06036a4c8c10d04d1263e04b80c0931b26344c0c981045a140c083826a931b260410a87f70ce2261c4168067037220dc0bf8181102a1f4c0fe802d0fc600ec06487c09303140c4c0496f879225ba4c5c5fd0b9717bc2e5498984f620f2298c56b00c614c42a5497b8a0625ea4c3c503130b06fc0bb4983882a21624c0c27b04cd25fe096815892fb104c202497b813e037a4bcc1cd12ef018c2b985e70a8925d603f81cd0ae614a42a28063065e25ba4b9c02b00ad25c619a896f927a21424b6c503020e09ba4b5c06704dd25a60e18967825e058a4b2c1c312c704bc0b2457789a6147448784f284d3140c06f426784d201ac13345358a6a15da09dc13902761322299c5330bc525861f1840e81cb0344072495f89a6147a4aec1e50401161609980148a6f161429b85f912b7137c28f4959881a255e2cc85ef0b71255626584f68abf157c2cdc5e10b35154e29985528aff16cc2df857e92a7165c2d5c5fb0b5525462d585fb0bb5168e2fd85a2929f140c120824303e605d24a6c00f002210a24a5c4e1129302ec1c94947837e05ca2ddc1bd02e90d7e2ef85e10b750d5e1ab806906bd2516267836306ed250e004801105892506120824502620bfe0df817480830bfc020493f85220c2a49ec34305220c3a49dc5650bce15ca122c503048924e6034806d023d24de043803c926b079c0ff4133826604d4264493386860b72498c087020a0472497c087007524b620a8402824b025c05b4121824a0194090492b8932145a494c1bb094d0c2e1a1830a88071ee41e487bc8803100c0368400882b042420a833f08090bde19e82f705bd249e1b78371098e07fc492c155029e0052491c3f30a2d24861ed830509160f3428585ab123f17ec2f5491d899613d4217891b8bba17162f785c49233126448bc3ed0a2d24561ed830507a5244e1eb83ce92231474487c5db121b17ec2fc490b8996135c27b4909814a0362483c4cb0e6b136427b463f8c7e091c12786348c7f18fc1258734920b1d3412686f49207093c12886e48c5318fc126862892030dac1b6801491ff12340a9867091fb078c12a8247047123ee1eb83f706ce0f32279c4cb09e5) (ReplayFast.packedGroup 6 0x37c04c87d506960244250415d8cca095c3314091869600e43e48409071e01f4230897b0a62140c06f8099094a07040488187089a1fa4417812d0ad61fb42da855102ba1fc410680bc82bb0cbc20a815c8f9301f41a5846112f600e428180df01321f243eac7e701921f523e4c07d069611844bd80390a62140c06f8099094a07040c387e909421f7409687ed066a1fd406487e088c3061c00c80390ff625f400c84610ffa04b43ff807b020220242a089c08a73006401c897d020114c601c80e90f91114e281803901be02644bd87e882bb1fcc06487de80fb14ac03e884502ba11fc298415d80fa114c0da882680fb14ac03e8039100e14e44be81b510320574412c5030072037c04c897b08fe1fa240cc5030072037c04c897b102d201e00c8039101606c44e2470b80321c3203ec01900fa01bc29580390a06206419e880680fb14ac00c80390a060d24080882513d21c2c03e897b01be02644f48989102e11fc0aec51902b9209600c8349020214ac254806f0072140c03e881992f6037c007809902f624f43f4881708fe1f763f880c90fb9205e3fb881381921f8a3f4c0370fad01f603e832d00de0064281880b127a264440289f502b605dc3fc87c302fa018c00d8315135601323d0c47f0fd115960d788168a73022c038452b837628421a0c34113f1114e00c80390a06200c413882501bd040607e81010fea25ec404445182f20f2e0be81ce878f0d2c40640fb81f203ec421434d836a01c219fc331065e057219cc80d10890c0e20a884084e71274366407581f201d2105c06900de07620e2c34d035906ce19f834d10ad006600c803903630d244be41ad838a12920c5c34d12f9061e0d281af1031033e1a689f880eb0254106892c803324f44d481ad10b2213400c807b00ea20d43e880cf02b706d40c54019935206b442c884d0032210c06780390a0627a40df8987103e05ec137826b02fa06c4093820904e205642b285e70ae607345044019935206b442c801913d2033a00cc9a9035a216400c80cf88fe20aa00cc1ad103e26a442c833701f206cc03183c70796006441a81b300c615242ec85690a8a179c2b987a10a0607440e7827302fa05e4093813102b60564409845308a2082c0c3891e8033151c2f4852b0a8a179c29c81ad0a0606d40c5817702f61f440be812700320ce40248303019e001a4bfc06903b921160ea8844835b24f40d64339803201320d6c3c913520ce407d8851035a284c4148a15107e070c0dc897f143928561e489a9142d284e0d689a90792286a4bfc07b142506b64d483c910a2285441481ad067203ec4bf806300f620cc4ca8a1892ff26a41e48851142a20a40d680390a0615242ec8569142e20fc137820912fe20744ca8344942b0f2450a807b00ea20cc0c587cc943b20740d38832943721440df8a198a3220fa50bc51910a128564d483c910a20ce407d80390a0627a40bd881d001e049c0d880630a9217642b48159041203041378a01041a20fa4d4c93d142a213450b89a9033e06ec0e281c7038220d440f8843105601ec09680f9060e0d044e049a99352285e50a884d10a601f41978a1100de067c0e281c70382207c421882b025a03e44e04a1594220f2407d893d14291f2603d80750f9128560e081c50376067c03788291066207403d812d094211341ff815a938327040ad4a13932a20ca508c34b0949283e0bf86709413265441a4a07810601c23f6c44d02b511860e084a484cf280c4284039807201b40358267127a11843f649d59312209a133c03913d2041c08489d504ce281449e896f08fe280e28c884c94031fd41e487f092df25bc42c49d59412210a133c26713a70f2441549898e0a20b24b8c389078520ee03581d88fdb00e44f481030e1b2644405470b835625c2382c5191055150619a87ec8a6324f441f44a9895206c40d9881a895320840d7884482bb24f44264039820a00e20adc53102b500e601c806d00d6274c01c81090fea01ac28c89770fdd00e626084b50172280c385870d04a608ac4ea8989021208342a08095041a06bc036806b0a0600e411b870502ba05642268127095205ec500470581ea15ac2da855107fa02f22a0c503107620d414085410e092626501870b0e1a083405c84c1096a094c11589d500f628144c4810910b206bc2818a071056283611b8674940f03d4036806b0a0605ec0bb801302fa0c3c4bc8337109926260d7820d00f628144ea810301ea01ac01c85190a0626244fd817d02ed2756081870780da01ac4ea87068e1b040c5038803017201ac0848a090e191c2e05c810300d61c2c0848a0d12ee200a506c06b01721c2c3868a071411282e059838c8baf17bc2eb84b2941324f41e4883e940f02e403589768e1b25dc421470b940602e426084b504a60834115870a8a8306bc0358503046e0344415817b02ee062c093817d0fa2056403a8019009215042b5470b8a06095c33a47078212202201cc09501ea140c1ff83f907fa24b4386870b075a00e43834a0380d601b45018109103e01ac05c89770a32206a502c06d00d61292230c4610951280e252882092e306cc4164339867225c2500c519105927fe032806b03b926ee28181b91375265e0038063132e14aa4fec0970401152e2a5816f0ae316d42b849fb93f6202a4fac13113e927ee11b882c8317)) (q (ReplayFast.packedGroup 6 0xde04380368103061c07c88371042215c197807f00c6151c2f485570ada020400c80230f8100f601e82e506a9020600c87c1010e03e441689fb025a05bc0be81810fa626844b980e101261f8a030c415030e03e41388061066e033c03e80f50072011c043850f0a06020207ac9a300c615142f3857303a1033e07c818700c2113420a80bd008e0cdc13880f9007214a44c687cf0122204205ec01908fe1eba030c271082a042400c87c1106e215c0438047065e01fc40a80bd12f21f4c0be817f134220b408c80610809017e01f8267007e0064067805f0a321ef4011c0870a06011c011803a819f0f2442c4081833a02040bc40bd902a024603b818512f101f600c85030f62021c023807d0047002c01189ed02f101f600c803b0f61017e01f805f0072033a02fc00700be00fc07a89d480bf00643d8805f01790186281806f036605dc0be8974807f018401f81c10f8901862878007007e0704281817702f604c40ce808300f900fe5028007030e03e400c803f0f722074414812d046e00e4414883300321ee4288850f0a0606643e6818100ee05bc2b685e90a8e018c1ff884d082a212419386d706a20c6436a82f5108d00fe003803f082a018402f80f50072105404840f5846e001c0c380f901ea060403b83c9060e207c031812d0a95017e20a805e80c300643d7808d00c2106408f403f800e00fc0c580bc81f70cbc4d940bd807202f2049c09301a502f6288850f03320c9c4e9823701ea02f41e4885281eb0f243e840bd8a060c5436b818100bf0f2441a4047804e24ba01fc18701f200643d687bb0f5e1ec403f832f046e04b403185470bd2155c2b6816f02fa06040bf87a30f5600b44b980830f4a015c04980e101a5001e003803f0e0e200a01fc007007e00643da8065098200ec4b689d6807f001c0358019098212f425a850302be011c3dc881d10a2017c11587f1041a02f4414817b007e1194427844f0e5d02f62818a0c80bf057c023885101f6001a023c0070212130425a80bd0456057c00380f500d612f428181a713ea056c0bb817b02fa004c02380cf007e119417b4047897a12d402f803f08ca011a0d3c98908fe25ba0afca05000d044628183050e1103ee0888a02817b0414003c007003203ec3d44007800e006407d87b4800f02f42818007036a05dc0be815b13ea03e40d380fb0355011e2878511064e25bc023849d02bd00fe044800b05f600fa0d5c01900be1ee20d3c08f067a01c207dc0070a0606d407d817a80bf00643e0833700bd057e182871a81f7022404040cf80321f0428c87bc817b001c1a581b509490206005803a80bf00643d687bb0f561e8c0d7801f062a01e44fb804c800f001c02f870d01f203dc07d8075874a1fba02fc05f1006033c080405f819e03ea003c01900be06ac38681ad000e1ed441c8089050200de0d3811c800f00dc003881d0fe221440968095041a146424e884d02be0d24204856b071e16d42a880bc800f00dc0408089000e01d40408089000e25f402340758692011e1e48a01041a207a003c237060e0f24230847f061202544108859069204b4204838f00ea02f42a7854d0ba21764297856f0ab2001c0b780d3002e011c0be80e100ae1f4a040c019010106b60d58827105a06c438241ab869606c40dd8091011201c2048c019080501f61a5807080bf017c295809100fa0184498407d898212d403e41a7927600ea048c0190f72020623f87c080fb0a04111852d0181018649d892e80bf14ac1d289d48073008c0404037806e06ac0d4881a806f15944134019806e265401c801900fa00da01cc037003200e428181c304de084c3e38037003200e428181c304de08744f481a7134e07143854019927a00dc01c85030032037c00787cb003200e4048803700be075422680e9133219c4229847f03021f3202fc03712f6071c4bb40198122069c02f8061006e006401c85030ff61ffc0d68987037e05ec0be826b04de049c41e41ad806e0f1c385407d80fa0d120d3c93d006e069c0d68345078e00da0d6c995006d069e01b84c1096a069c0d6897b0a6227bc4dd8279044d06b603d8037003227820d3c037034e067c0d6897b12ed06b628180370072067c13580190ff6068c4e187fe834f069c01b81ad093e07520d6c1a7065a203401b41a7812200dc0d68339037e071c22681d508a611fc0d3881c867325ec4bb8036835b024401b825300321ffc40287fb035a0cb419b8338835b006401b80390a06018c4ce85490e161ff42ec81c70ad226bc1374091806e006401c84c1096a140c0dc826b04de09e44008226806f006401b89cb1006140c01c80df013203243ed407d868e06b201bc93d012201f44f4870b0a0600e406f809912f61f74048807d13d21c2c281803901be02644bd89e908c200dc409847f0fad01f600c803900fa06c4080407d80fa024425484510a0600e406f809912f61f7404884a900fa114429c83cb066a0cdc197898310ad0f2e13485030072037c04c853112f60f2c3f580c90fb114e6281803901be02644bd8825102d114600c803910161c2c3ff88050ff60cdc22880fd02020e943f2445180f6006428180630a9217642b485390fca08340ac812708a114e600c8039074a2712230c7a10fed1136419882308fe20da048c34b035a0d2c29c807d069611844bd80390a06) (ReplayFast.packedGroup 6 0x282a2adc3df081d14fe17480c9113d08c627382310bc108de24b851682df125c0a980d38a7207fa024c4c3098e0502002c34b05bd000e09d8162800308dc0c0800301a60004002816e800715742ad85710a7e27cc001804882df06840b7470984f6056a383c36f0e0b0a6426446d58862273235bc0c304551a7e28185168c530da42fdc4ed099117d624785f48bef0a8417dc41b05f517d614f846f05f5174e20f85d28a77111422180350a7517ce0f580af040917c61eb83f9079917be15482b90029158e12c85628bdb00bc02e45eb88f217822f4c8bf118211fc46145e789c6178629185008bb3132c1f185b28bab0f9c055854a8ba711cc221458387be133c2c145d1888a13140ff45cf898e08022e3c559081d160e0f185828b7f09242cfc4cb0b3d160e12d85828b7b0f942d9432787e60c9a2dac1ad04cf17744e641b18362099c4dc45b38812068a2d4c41b05ed169e0d185df0899167e4ec87348b2b0d941964593839e120a2c1c2490b0514d62628204841f136410789550a6a17922c7c3f9079d113e22781a289eb132c27a41bd837a04dc0b2458d836e258a2c5c6b70b131a9c14f869e8b0712340b681ab0af208e209ec13d027e13222c0c4c9027e09122bec5ad0ae716e4207451d89b614722b7c10700e115b60088555120202da2b5c46f0edd15a623684690ed5159648d84f28ac7093413b433588360cd22b0c4cb120e09344ec416f830201244f2816e8ab309040d74557806a00522aac425068713ac264429186860a422a8c48304a605ac0ad41df810a016a0ebc1df00ce075a2a7c0f10a2d153612e81ed02b5152e1b1832c8a93103c12086008a8f148c28b454587d6100a165c253137d06fe0df826c85230a4416f42c3858600341654541805e0c6c29dc28b058914e626284488a630fe4297c3d7081d14b62cc85c505f612c4184452b82a60812294c1e70409142e15d838c896713b411244a985761122253c59b0af9127e129818688c3108c00a43d187f20f42229c1d508a3178c4aa444f8b360cb2226c4d312a91036211842100290d3e1a7840c88670c2414d832b069e10421ffc3d907fd10c62c48276885f02cc102442d83ce056a20ac13102e9102e4f885af0813177c4aa440588361212201c5250a2d0ffe1b283d287970a2417982dc878f00bc02c43a5813e01821c7c499065101a6034806709490df60ab81e904010dee0ec806f06b50a561f8851683b706e40ed4293852a0a4c2644025804a236a1bcc28d05890dde0f281fe86b3023c0ee411d80d604721aac3ef0a2d0d460dc81dc869302dc04d81fe868f0a34164426b867a0b72032c06700ca09aa1a2c013058d0d060998156851f071c25340c181820284100428d851e0a342644193805a064c18f805a867302341ac422989fe11ea110c221097608a219bc50312810cd626684308667133c1bd432f899e0df2196c4cf06f10c262678376860f240c3144303899a10ca17dc4cd08590bde266842e85eb17842d342e58bc2171a0d6c5ef035909e62ec856284d316342c542678b1a1602121c58d0aa909062df85bc847f16fc2d9420d8b7e16a20eac5bf0b3d07462df8592839f174c2e7418b8bf6062a0e2c5830b1d06ce2f48560836317dc28541af8bea142a0d6c5ed0a1506ae2f5850a834f17cc28541a38be2142a0c5c5d50965061e281824082bf140c121415b8a0608fa088c2911265006600c87ba820300643db40fd80321ec207dc0190f5d03de00c87ac81eb00643d540e980321e9a067c0190f4902f600c87a2812700643d4409180321ed2040c0190f7d01f6082898e80eb0a0c28b849502ad018e292891680c30414060405f8932065a01fc01105bd00ee046835a804b230410688a0803b00e40038503037209e4135806503b9001e01280070032140c08180df001224bc3dc87b50206264c07380e101d225ec00c87b10f4e26d43d187a5034a03f400e803b009214ec2f4854701f6018c3dd8335082a1ef201dc01902fa060413487ae804b0094003897b098212d4281810301be003c4ed82250502278a012c0070a06040c06f800f004a140c4f540258a06001c08180df0012022c4bd84c1096a08ac00c802500761ed2012c5030206037c004899301ce03a44bd84c1004a080201cc0190f650096045828100760064288850f0f5a1ee43d387af041a0c1423f80250f820d041934025819e1c3a003c007010e1304023803b004a0812003c00713d200e400c81c5080500e600c87b9017a1f0201bc08b036e0762011c12f02ad001e01b8007007e1c3400c80230f51001e01b80071006061c01c87ff00321ea42878503008e008c3fc87fd032e00f60bf815c8073200c08087ff1012150400c87a904e2011c3fc809100721f0a01bc007006e20fc40d883100be26f401e8109060601fc03080f700e9018600c87b5008e203c0d181cf02fe008c413405f807a00fe084818a807b0f244214037800e006407c8187007e017c0848415006e1ee4419885110920ccc03f80630a8a179c2b9859500c2021c08e81231276102c01e4061936e20ca01bc0f9000e061c01f805f082a01840848081066e024c03e80f5006e105408880830212104c091411180321eec288850f0a061e8c193831504ae1cea07ac02301e9033e12b81108127001c01f805f00c210540848081017a))) (q (q (ReplayFast.packedGroup 6 0xdce1f9880105fe004c00780b306e515ce281858105fd13f640a853c834f069c20d8592880b02a419743ff860a0a8c3d483ff0b3a03340e78405048913de388874909b70d9c26d44b18a060bfc122800f0961136e1fb87f313e112c60098373027906be24681ae881724444aa434f83aa178c22641f389ae102a0afc36f1249035e129816b085901460f9849500a21ec40af80d70ff2134c0f384090b9a17fc2a886c283e7057c40586b501ae134c0af81e70efa13dc20480a90b5e0814403853282bf035c40584fd0d71035e36280511016035c0af84b10a461aec25885230e0612543d883f307f20f5c3cf84db0c0207cc120834e82bf202c2b9815f0f1915ce06b852783ce08cc0ff820101ce0cda06bc0510ae60acc25884950a4e11dc3e884430896035c21089248ae7202c35c815f83ce0fe41eb815f0ae517f61b784c880a3014440583c289fb0fe41ef84d3081216bc2ff82bf12be13e6066832984a614f20f9c4db090217f4180859910320c820afc3650b3216b4184832d057e0a6c05480cd0ee503b612685c681d7172c486855080a3014407585230a06079c11981ff04020cdc21e80ed0a2d03ae028850303ce207c0af83f30962125427e84f903fe080421b814f087e0cdc07584c90f760ca20afc80b02be1e14028815f0ece11c43cc86a902be202c3b780cd03ce207c028847102921b9c182829d10420c2c16288f482bf01441ab880b08e207cc3fe814907f21d743c586a706a62154482815e8ebb1d543fd875c83e7202c028847106861dbc06681e703e61fb415f823f0c021e0a0f9c1f3057d1dbe0f3853d066e24d4117881483e71ff411f86010b62073c2a8876e80a307cc0288817055a12543d981e7048a035c49284608e8b16ac1e741f3901607cc1dd46e7899e0d94373829d060a0ffa373c7450ec61b9c1fe824d124107ce0f3881f1016203c06b81f310420b14401482186de20823f6c3f90fd9208628184e503e6132240fc0b1103b055410247ed853a0d4c4ac87a88f071fb43c1481b86a61d7a40cc29b0f51203e40782ff066e002c00982c5088d205e028849503e6110a40ac107037f09140df818690270ae42234811883e111a1a1c3d906851dce407833705fe112400585150b1f03cc041805a8a670d9448a434387ae0f6c3b9432b883e0d0a15fc3650b1d01461f98495001a014415f832a866714cc19941f3884610840f9480f898a108c17f43ff87b20ffa3d9c7b303e503563e4825d01aa030c110480b900a0b0415781e7016608140a781f28b67132c2d9480581662012404c951120d057e182815e900f033419b480587e20e34263836b06da24941024803924a111a400c123020e061a0f9c1f3002a1ffe06b82fe83e707cc0fa8014824703cc041812286570cac19447fd891612343784551883a12742a8851c8e07123438147fb860a12023e8c4430fa2112a3fcc48d0df91fde12986b68fab05841a5c46506960b722fcc4950f6112c624a87d482bf0f5c0d585ab034e073c1fc81670be2033425884af090a17e40b5815e8d6f139c0f6815b030e04dc06a80d70d6d1fd61fd89608fe716bc17a894a8fe30a2c18547ef85ea16ba165c90d059518a628186288fdb0fe426d47eb89d6109c26440578056021402b47e987f21f923f3c13702b50bfe12282ff030d18a60f6862882bf094c0af47e5939e25523f1c29b0719169e26585a68fc313a426447df83da098c0ad45378a6e09da3edc7db07c20f8c32247dd87d2183a3edc77b07d2195224fc95f019a127a3ecc50303da139c26445658912159417d44818902262c26d47d7892206b23eac5031245136e24e84db0a351f4e151852c835f09340d7440582d610123e0c7c10b9111862258445057e11823e8c4c5066d1f3e275822680bb00b402e4705852e1c123e6c4890f8d120620e849d09011f260f6825d030d1f1e246848b0ddd1f161b0832c8f8700b402c41cb8396065a3e0c1d5065d1efe28181ed0aa91ef624e851c8f770a5c0528014867713741fe85f886570c3c19d832a8f7309642dd423d8afe08f23dbc4d70b651ed6129851e880b1224202443387e617742f18599048210ca3d9c13f026211123d8c2b30ba51ebe085809f01b10236046835c8f3312743cc478b893a1e2a3d6c37109910ffe1b283ff12a60c223b4c0ab09ed114e229832e86bf0d7c4e645f7856611222ddc431120d07760da81dc834b17742794001834a0002043c0870085039612580e4809b007c026456b891217da1e8c4690ad5059e1eb83d0827304e40b3457187e615c22b4c10501850cd624483348acf09644ad406d8a06037400880db00da0c3c0868006842307b411141678422059a29ec1e7030d128e24584890efd128615182a10d3906ce3b685690ed103961ee80e482b3109c00a400588b2001209bc1370b750526250806f094504a60948159029206cc2b34279891e24720a3c53d04f2051a3d5c3ef07191ea61ec83650611156628d890f12a910462ac84108f4f125449147a5876a11f23d1c8f111d211fc465445189ae0e4410684508f43110c39dc4c307191cd61e183c10e370fbc1b4838c809b061402645338a6627322bac1b30ae91c3e50780fa8b2b0f642ca42f78836122417b470d883e1112385c47d08f6107c224450b86d20fbc285457189320154195455d87e2) (ReplayFast.packedGroup 6 0xcc44bc43cf8afe0f3a335c16b030619aa0d3c4cd034d1c0e381844c8e63122c357427f84fe145a394c0d113e11c661ef87e48e27131425b82268e2307840c5470f89920e0410247038bba16644a244b1856a174a254c05509610bee24482fa80ef1254254404d80ee01320a6c497029915a604b85688adb24f40034325802615b2191c3250a2a0c8a378c4cd0fad1bbe0198943016d1bb601982c48abf07ac1004431886213ca072c3dd06ca02ac196855f01c91b9e0ce819b03a605ea2c9c3f912b50e8e1d185928da310841578442800301dc00046c7898a12dc1124549858215220a6c423029a111206fc10301bd1b0e1cf82928bfb13b42fe45a582aa1692360c0e709f9180607e860101791aee15786b786d60e32349c4e90f5919ae43c88b1030222b2208c49306a60f84208451991b2238428c88e48b9b03f400385cd01e905ce0da8172805300a449b410b8216030a10bc217030d076e03281da8c03261c338818101f517fe09881788bf7079c10045f5851600522f8c30b08420a2c22445cd930a1c3a2e3c30f000d16be1138223021e030a0afc5af0b26057a02dc06500b516f60e181648b6b132c2da45bb848e095c13b45b1848e26e22d7c1e50bf5169649285590b4916a627583a30991169605682008b370a242ac40a3814613222c9c4ed0f5915f622284c50842108c1028567815a00522acc1e903d600522a4c2af0a910e8e0f7855887370e8c1cd84c88ab307c400a440b89a6102a2aac4d30ab1152605985278be608140f4801489ff095412385ba89f702cc10344f7840e08140f2823489c3054c0ce432780aa0c9a26dc033058a0794146409b8136027426444b187e60e3a24fc4ff11bd0cee1ed833a890b132c2de441589d211921e6c415085906ae2708367060a0f6c1fe81ab0fde0f32240c41b0be90c060b58301090911ae45588b708fe22d21ffc28905c10d06235879e85eb11bc35141ab87fa0d9c4a440d5854603520b3c7450355035e11a81fe81ab0a843ab405181aa0bd41eb816701aa035c02886ca81ab079c06a433589d213240acc42502b1035606a86c485cb0f641b281af87fa06ba15fc2ab071908fe009815683e7137405d856713920e4a0d7c5dd0bb616b4486849f079d035606a805101660fc41008205047e06bc11683f903e60da417241f3866e03341fc81f307ae0b941b083cf101219e20d7c23f0166081419b80cd0402035c028850307f20fc40598143046a0afc0f981af0cd50b2e2448480835f07cc1eb8491035e1a4a15fc369057d08fe0598205040208fc11683f9066e03341f8805105ca0da416542e58286140c1c6829b006a0cd40ab85c3026204cc486815b09a21ed2165c0d70cfa136c35f423f8166081406b8337019a050c1f883f907ae122434d8673035f133412681af034608fc17283cf066a0d843f142bf871a13b401a834081ab0354108c3d702cf134c3f440d580a2035c3ce80d70d8e059c10881e705960352108c0d70962079c1088337019a0f7c15f83f90af908460f383df040a02a410880cd057e16bc2cd85948423079c10280a90a7a094c1fc85950b2e24344ad873082cf12c41ef81e701ae08441fc83ff081e1bcc2dc83f30b3216b42ca8167057d08461ef81e7099a13dc0d781d5047e0afc066821089f30dbc2aa44f781ae1a6a108c3370b3a081206ac54d04ba08b409b821109da0352258c0d70d751206279891b0b51073e2e285990b52073c1964401846a24d2106c22f04190bd602886c0842307b43f382108597003c3ff40d781ae1b1214bc3d90f09059e05480cd09f5035e29380d681db152428f40d780a20bd406b80ed02ce1f341d582cb099e1e1a0b3c753049a1bfa076c05105ea1f3406b83d701da10043a981e707f2059c25884ad0a060c1424085f1109608fc18582970532180426487d90ace138c39444b180a20bd43e680ed0595059e0f3877906ce059c4a585c70e32133c117820d0ee903b602880d705ea1d4c12684b10ddd035e02882f50f9a035c07683ab07f213dc0f384cd059609341ff86f489ef0f5c26685c7049a1bc2076c4cd01da0b2c12684b187f20c1437c83d70afa23ea165c3f907ae171a076c3f907ae03b4376836702ce252c20786d1059616da106c0b30401073e05489de81af0bd406b83ab03ce1d1c1ff874c82cf13741fc85a5041a16b430089f109f2147a06bc2f503ce014420d868f060a0ffc06b871309ce1adc117826503fe080401880ad0186008c11340d787f2014417a87cd0902079c10484df09620fc405984fb019a059c2d8823f039e180424280d70a3d12c627b874b019a138c2584581895e244a2adc4dd0b010bd6028837305ea156c3a986ff07f20f5c12683ab0f0e133c2e3455b87e601441b982f507f20f5c0f383ab0b26156c37a459380a20fcc1b982f50756079c1eb84cd0d3206bc0ea823f0b261ae22cec0a90b29156e2ad85b90b3216b42c9c595057e02a4066880086e7123424486fe85eb0dcc066805105ea0fe43a9879109ba27c411f86010ace147c3fb872a85eb0dcc06682f507f21be44f883d70af90bd62668373019a0bd41eb859285970b2c35b4593849a0fe42e342f587f21d441b389f10b5e08fc17a8601129626fc3fb87128b03152428d437383ce0dca27dc12300d6041c4a7437386e615cc19b84fb03fd)) (q (ReplayFast.packedGroup 6 0x186a12ec553071906060c084f104ba0eb4320425d89e2060432086c507521c6435c418189e2013440e84f10c8220a417284eb03021a2c0f6825d0f92027c4f341818d921af41b1881d05ca046430a824b09120602172c4f10c822074172882987661ae2172c69903ca1af4485858905ca1a2a413c5fb0d15207635e86c51216178c12083f68ee302bc00a471989a60fe438c476584ae102a3b1c097044d0dbe1278146866b0dbc19a4759813202da3aac7590ea91d6e083896b023d1a9612886f08d030924378467787f20ff43b1423d847a1a920d8c0d107ba06c211ec6410cee08f4340825b139a083c2ed8765121a0e9c2c98766847b19043b8876b0e2e1ce43af875b139a177426c83650836048a0b6c16d04791ebe1c3820087a71ebc115423d860a0d9c068823d07a50c5e40e8336862b0da419a4105871a203c1b6836b02a2052c00a40c7820a031a079c0f306270c5c18a831311010c5e46e8319110503ce44288e7062e237a06fc0df01e5209605985fa904707dc1be410b874a042a404c4c7101120863508204903b03643cd87ff0a51129e04f82248813135c204423b82860bda0d2c32d034903e606880f9094e08ea40dc49900aa066a3b6c4d909e91d86054895c8eb3206c3ac4267865a099a06ac76101aa1db22b3c0b10acd077604581dc9033025c06140a18142030a2e8c153092e174240bc49500c5203e4078204902b02cc21784c70a35204e05b8204901f131c1c647a180aa12640ce4345891e0d123cfc0b30b9e146a0e7c489039d190e1ee857e8c570924125862a86fb00d41be426f80de09ba2c7c49505760fbc3d040a5814a163a320c6cf05eb0bd436445fd92020e32095c5fd0255133e32086490c860f642674791863a0f1a07fc79707f61e4203fc0ff00fd1dce3b988648efb1e7c32383e30ef9202e2c588e2808f011c40587f6808f011c103480b840225740f58060900f023c1ae47018976131423246f38de61e0424987008de7124424786f28ff3123c33347ed88e61c323f5c2570da91f760b281bd036e06521e7c3cf047514de12c85368f6f038c000479f87c21f720e0c4bb0982131c3e8413d898a12ec26084c7027a27740e0846487230d9c1fe8390865b123c3cf40f987b20cb203dc50300f5000607c80008c0302d43fc42bf87de0afa2dbc9990c01040e07785b681cf039c08144cf899e1eda2e6c5030b991f8e1ec87ec83df07bc3f546b785121ada3e9c083078d154e0188584868b0f84151834486bf0d7c4b044758176154a203c4750bcd0426084840682cf0f740688166880b0a6c202479f87ca1f4a0c0c4cf030115561fe85548f0712743cf475b899a133c3ad4631884e05ea2ebc15309ed0a9624984308387089411381c30fc5057e0f2815e8247078c2eb404b80420a94091804a8b1311343c185e4894312842c4461d8566160230dc6310c3a091c30d4631849a092431846dd84a2092c36e458b900e162c355480985260b72350c00b001e02da08ec0670239162e2c58807053a1a82403c4a10b15200e18783229003149434f47e7881a054c3f2479d82a6149a3cdc09901b1040e04c810301b116de04180598056016229cc15308d314543f385390409103e2ac85c709910d061eb83f908d216dc20741b383660d04237846d0f350d061a0879c8fff003c0048156804f009c49b4415881a111a14cc2990615069e24481a684ab095420a47fb8ab2081229ac535088d1fe6263881c857b0af43d54757883e11cc40944af8eae0cc2227c4af07ce113a2a9c9cd0196154c2f1403783ca08b41428037044506061f380ab089d05fe0c0887f10f605fc43e45138a260a123fbc8a3112a032443444079272101a3f9c4b9098e08923f7c06b02c91fa621082930512143c22447e7855e0b041c585268fcb125c22441af86ce06ba179c7e509d2138c1e080b309720bcc28d420f84b6078c05d820e847305b40f1825b049208e23f2c4e909c60ef22b7c151016a08121e8c49900a10c9e24c8326838f071c2b7431b86361fc20c0c181118a060c4594181830a060445741b383660f443b847e186b61f841ae849908051f8e09d81648fc30d6c1f6835c8faf061c0bd446388be118c26447d1827a05ea051c29305bd028605080a28aaf0a342ab47bb83fe25743dac031016d1ece12b86848f630e7c1cc84c8821b0914086815a8f5b0f7c1f1860a81130224021478d86d21f82196c36501560cb23c1c2690b751dce064889288c31254230476f897607fa39dc495088516ae1f782bb0e7601da2bac19b0a5b021402c443184a20f8c0d6441589b210c21d1c4eb045509d620a82d308f9072e123825511fa09d40b581ca868b14b40d241cd80160d120d0c49702a61c320a2c497088904ae1d1801480f7143c0cb85cc803701ec0d0812b003605fc0e6857502890a2e2e3828b000d160624a844a8a370fc41c641c1838205ea19ec33d05c511a61fc890d0b56160428d4147899e0f9c0d6404d8d9e1b2423486cc803f007c0c281470099150e278847c838b00240e2423b83c608ea0e2c011058d048e0e2854282170414091409f813e042a3aec0230eaf07941168031040108a617e82288ea7025c062474b821e031a297c3e70b650fde1fb852e8e9302cc4ae420d83ca08323a2c22d12b915fe12581ac866308b41bb407f80fe) (ReplayFast.packedGroup 6 0x12f4210806305a103fe07f852f00b60ad409d814f02aa24041d982f500120ea421685730b650bd61ea877d092a0bd2297c61509a603fc2b9852f0d7115ce02d84670e6209740a9861c81ff18542b980ff07c70ecc02d40ff89b6136402d86c507c6241c2d985e3091209041d480ff12c1083e31a820f0ca1059e1b383fd02cd15ce26986150d720f9c2d9856989121b222b0c90b120e19e22aac1550ead15361678558899f0f7428483db099d146e30883e90d55138612581b089b7002433d44d789ae136438f442d89ae1364391426d885a0434136419b8336186a208c41109b50db626a836c89b71dd432542f585ea0e32259c4b30c4e093431e44b3849e0944371446f8c0a09443304317926a079c18b446d80260044006815710250ade059879f04020a9e15b82a70ab111960ff820701621562228c5670409110e2b38559040110461f383e50c89102e0ff840b0401097e035817504bd102e3ff87b4881307a4410425f84be10b208ec3d90239078e0f187ad0d69016e02d81f0879b184c1f486ac86db135c26c872085eb02bc41c42ad906a065a0b1c06f02c506ae08c83c080b71a8c1b682ad0012119c17a83a700b619ec35781ab0d790f1e1ee83db0c8d016e20f805a86db119c17a81a106da014423382f5055a107c02d84cb0d8a1abc33882cd08210db623382f5055a107c02d87fd001219ec36286af0ce21a2c1f085be869f0abc0f4871885eb11bc36442ad88ce0bd40d082ad0d710b4611a85a4855b0bd4004846705a20ab434c86710cf60d061ec85608433028410c86e4855b0ab408c83a3055a014423382f505a20024183c6710cf616fc34542ad87b2119c17a82ad05a3121c47f870c855b0ab4166c61504a219c2156c0090b3e19ea0f1c3e707be183a0b6c1e302d90996035825f0799086e12486028337091c12686d883030a743bf416585b215620b0c3eb0781057e156873a810b066c0cb808500b104e60de880c826f026c05b40a1849a091c331405b85761cea004c009026e016c1d981f080b706040048137074e107c23381390a1e0794195836b0c020db4132892502c2028402d41398302107c275846709621b44221882f06960aec0b0869d108504de09b813904e6155435e4139826e07c41d68008826f04e40f2818109e2143c0af82d308ce02840d08495026e121c26586710d721af435783e50812068c12682490d321534345415f88ce107c26d815f077d04e609c82d302ca1acc1fe836708a105960c08467083e110c14d834f0f5104e60c084670e1a107c221829b034220bc09c815f0d721af41ec87028273140c2ff80fb133e19c2050c41f09d6119416880a0823b1a9c1f4860a817f125c2704009801207c40c084cb08ce02fc15a813b02a6053c0aa890109a6047411681fd12aa163c2fe851b0bba1ff41ea8307035904764ae80bf001207c41d4811d001204e42b4411d830202fc00481f1056a04ec0a78155015e20dc3a4858d02ca16f4289811c8277119c2238535025f108437040bf827604bc00484f1077a07c40c0813902aa053c0f284ed045602fc416850f106d04ee004813b0273094c09c413b830200240f8813b057204bc19884670c3a0e8c1668341043604e21a0c5290a7a01443ac42cd83ca119c24b814d028a14ac41b84b7012e08aa10dc7fd02ba169c1268219849219fa09dc181001207c4097833103ca119c30e83a3088e112c29a84c3096e108421184970ace086c2b9813904a60f4a09cc273081504be0978219001204e40c0813b03e213c40fe83bd059a0e6449280a7019a1b14139834084371ff4236412f801204ec09785bd09e207941de83a1096504ee00481bd074607c40c084670c3a0ddc10d813904261dc414d82b9055208b4216813b092e05343ee857d02ca0c2603383c68277119c0f8861d0ffa169c17282050afa159c287813b06c220c41a78308901b05940db81968ee30ddc10980090272060423381f1037a0e8c278844708960ef41668423090e125c0ad822d040a159c236c2e50b4d0e8e1eb86c484bb123433841f18d4611b43664009830200243b884b10a1e119c20f82b5088e0b4c27582d1059e0e8c23280a1098e07c412e43a3801206043b882b508ce0b3c20f84470962143c0b0815504c902862758a05101a02841d1477180120b4c27883bc8d3b0c2c3b8400988ce06040d084f100120f02314c0f30d39016e20f84eb08ce1114408850f05820abc3ea82648013060420f84f108ce07941e186290f1a143c2888443105e002436882bb10660c2c0eb800700b616da26dc41f09d6111440883310a1e125426d84f684bb119c221850f0a2a0972421c41f05820992420c2bb078520c634282490cd11e7638c879c801300241608839106120fe04c8186907b1c641c6483988ce1b4422184c3097a12dc12e45a98b52001a41bc4670bde103422148358f860662419c3310e8a02bc492483188ce112c22282c1081920be0138029089520b6492842102bd1b8621187188da7253404d461b8dc2092439945d9849e1762172c61b05ca092c12886d29057004c00681568eeb0fa43ba45698ad2088240ec1e513cd1d763ae87c9842a089a2d4c01d0b6d099648085a884c7098c1328070864b0034192421583ca08544fe80c28ee3001c10980388e3302d43b844a783da129c0c342e5849e)))) (q (q (q (ReplayFast.packedGroup 6 0x79c2fd84250951091e27182330bce11c4123875b06621d140f2832502961c62258c3f90961091e11984db048e1d6a26dc33103ca09843ae4425898a109421384d98e32080204ec09d077d133e33e80bb0d7d0c1618286b0813702dc22a809a848716642ea40cb87ce02ac065409d813a1af2065c2a10f8215aa04ec615013a1ae42ea80ab0b42090c06540419302010410340cb819602ec33d44b187fa1e3a255c75f0e2e1ce42c186e888bf01bc4d8412583fe0804018812486bb117c11343178bf624d40f3879b09560c5a180c2b508e6155425888110a2a07f4180426f84de0d72255c18d04890cde0b7847c811b24e4046426591da21a417588de848f079c49a85fb066e099405780d882df05bc1c4824689530e0426442e392720b8a230c16f02a60af615e8206813b08cc198874503ca139c169823100821a8404e80970072207411384c90867115c2de440587ba19321bac3db07ba187a1a0c3dd0c1d0bce17984f48603053c2fe42cb8836159421982f6857f141426742b78d76203c1608526854f019c3eb42478a72054c1de852b0d760b042ac41e1848a04343cd415f82be24941ba41dd892a1c2c2c041cb80b608020cdc153056a0ef20c5c4f10801028633d86990142015426c84f30bca09a42b186708217107c3c640a1821602842788235033613c40c5419b82a6175c15e816e8317054c2eb816f069e07fa085c6990216062c35c867104ba0d020c5c6990216028402a84d909e6179413485dd0b3215ec2788235092e054c2eb816f126a072c054829b0e7a0f6419741238f42077440d410b814213c411a80c78f3e0abc16740a1818e028434b84050cb5031e02a84d909e617742e282f7028613c411a8699126a0c0434540a18142048c085805509b213cc2ee859909e21e1c06385890e81031e11a859d0bf5028605084f1046a015427d80b3056e0e9c013847d018e066a091c0550216136427985dd0b8a0bdc0a184f1046a13ec20081ff03c2122426c84f30bba172c09185b304320b2c123412389b213cc20d81230bb5042e34b805509b213cc2ee85c505ee050c278823509f610040ff81e109e617742e282fb05360bdc0a1841b0912172c2ed84610d2219fc15f818b0951028609084f100aa042c0504247848e136c153410b846a0fc427d80b3056e009c085847d033721b445280c9112d028625584f100aa136427985dd0b8a176c283837300a2066c050841b05ee1db40a180d703c2048e0c581230d09141e26c86c909e617742e585c509e2122417b82cb02860d0c20085b3048e1a1426dc1a50d0512ae278805509b208d427985dd0b96171427886970d2a0bdc0a184fb08021a44230867f07be0b2c254c6810cc90956157855883370154028819b04aa1a22193c5710bea0c9a1bec4fb01660df43cf41c18382065a230c691034a1a3a227c2570f790f1636980b68247241c2ee857b09b2132c2d883c502450b2e24482ca885b125c22284c508590b2e165841b0aca10ce0a1829b057d10be127824d0c4110b640f857c825f1ff403bc077025e16aa202c24f0f710ef62f987e70fca13142b7414d892e1b440a6844b05821e7202dc4c700b50e4626e839086eb057c23043658a9220120afc42102bd0c06123825485e712ac22742d383ca1eea022c0450cd50b3e2d28464857f206c18084a8857b00cc1a440c58ea6157c06241cf88360d8c38881ce85631b7c1288638854f1cf4123874c814b131c0fc80a4851b132414683830dd9062e265841b0aca0dd40c540ff81fe1c7211cc6fd0e4e08e439f413b902a0a9c21740a5857e016e0f48719057a156202ac05b00aa0d94052849708ce054c222844b098a0a6c15a852b0152136c35c84d90859029602a8507014a19c412484db09b21a2c0f389550bba176c2e5890d0aa21b32052c43305620464158800900b60d942aa854d00aa14242338051027620c416789070bba1664052814f1022101410240a5814a0ac2167c67504921982052c05b00aa0d9409d8051106200242aa854d0bf2107c16983bd0ba60b3c00a82f301490ef614d87a903aa178c2b042b180aa086c004805b06ca15542a683bd07660ac417f80cd090a11bc26c85f912aa17742d687690a6618221dec05b06ca13c409d82d30779121630582510cd104ee2aa82b5096204ec28a814f0bfa114e167871888670d94004846709e208d42e880550d32093433840a58a2a143c264809b014910b6284845287c71934127874c87ab0d340ad4395921617742cc85d510510d9626d836509a6016c1d986b912aa176c2d183d5072a1af21eac4f100b60b4c026436586ca136a1d1c65504a21bea168c2d10c66093c39943658d8a13644aa85e3048214c217ac7c50991066e028819a84370bd410d863485eb092c12886da85a3091c125863a8563053c20440ff8dea08e439e405580b6002402a83a9085a0d9407f805507e2016c05982d109460dcc158810485a30b4417a436581fe015402d82b510090b461f1805581fe0b4435c84db09b20e8c36283df120e0f542d9848706e601541b284328747016c1d183ad0d790f5626d84d90946121435743a389b6241c2ed85a3072b13641b180bb0729077e0c781de85a31ae426d84d90ae60b4417ac3a30b650b4626d84d901fe016c004846709e215cc2d983e50d5e0acc39d861d092a) (ReplayFast.packedGroup 6 0x27c102852903d60f0c074823d1272018401d810988fa1904080c0a310ea226c06488a881d311a415b40a38d8a0d4c357409f8466002c0fc827b12720f0c4b885f3016a027c083847b0e16143c18a409f8be60da404ac47d012a02760d98081004d025627482d902b2103a041c17f0ce60dd40e04027873e028a005c00b004e08cc041809502320eea04ac1090f3d020e00581190016009c291823307760fc4059879f09f6031c4128201038a130428b81170326037a013c1ab001500661f982831255002e04e80190466002c0b080268087039c29e400f83ce0bfc12f879a80170274021800b029e003c14d8019046611f4320808106fe04cc17384d109e6190409e400f801600641198043029e11f4041400b813a010c009800b0a4e0e2404e8019046603a404a80430016003c20a86410102004c293809f002609ac24c810081d3010c074801305c103a604a80190466010c005800f082a1904040809d0026149c1c081e908c6027402181e9012a0064119800b001e10543208081084e1c3c26880130a4e050400c804304661904040809f090e126c0b882e709e604442ee4095803208cc23e809d008611ec385850f086a07a422d870e808702740b18019008600d404a8233025a190404080e90332055a0b1c09d003208b40218095071208140b7800d07fe131425d834b02c60f2a0b7c59b040904f62ee85c505f61b22096c12d00aa0b9a096c043013a006415782c10e32149c2208095010203a600c8233013a0f041c28402812b08cc23e82c1087e0abc38c85268087025400c8233013a010c2f981070c8208b407483c107d6203c0fc812d0e3104460888614825b02042778292820f14d405a841481d3027400c8043018a025411988110c82020435180e90f560f04083809e8223132c321868a820f126420c8101822225cc19140f787d21a92074c095003208cc02188110c82020404e85f307820fac40780b503f2056438784d105ce13cc2ee85c510221b2424086ae818b131c1b587190409027e00c8233013a0f041c38402812b0064119847b013a11f4021870b0a2a0adc0fc850f016a17cc28240438086020e04e801904660f041f5822d05b9010e00c8233013a11f425c83c08033010c00c4041813e088200cc019040e027404181ff012a0d3c02083eb0982100c05a81e9020a0aac24d40958082027400c81ff0832020c1038973076a13141f580c5088e0252062c0830082006449a809d03fe0ed423e807708ce13041f58403090e086c1e380218b6a1b3a00cc09d0106010400c803507d60e2410084c10ab2042420182af0935006601080190951025632080810806126c088832280f325942c68284804310640204019813a01041da80830a4a0fac2838973015e02d420c8107018a1e940a7843d05ea200420185ff01ba024c0808019017a03a407b80fb020a104c4d2802100f20cfc04a81a9025a0a1c4cb410788f611741304083813a020c19881ff126a081c2608107027a14941f5823708f214bc11e83890832099209ec16f078211e42974107813a020c10381ff03d2130449a83310082149448c83b5066e04f408381030329041e26284bb03a6276c16b834a80830f04020809c8107041c041815307fe11e420c84a8820f0444041815308f20b1c04e83c1055a08c42898107062e1d6a156c3c1055a12d42f042c7813a054c041847903220074156c3c10bc2151c25d87ae8107044404141058ab21362041c53302a2054c04181050333126414482c6820b052c04e81990a4a151414284c1133608043e982ab0e31020e29981510296054c04e80830a1e1454082809d0a2a141c28981070a1e0ed420c847d062e0ab2283c5cf07190ab605782ad09c7099411e42ad89d6141a082c15102961094082890103f6132427183c0810714cc0a5809d0a7214941f58545050a20044cd80830f960ab420c83208a7314cc0ccc14b033112a613286a2833302741e0852309c60a1408f8939020e281c0cc899b09521f2a299c153013a064429985e70c8202042a283c08a67054c2a182e68a5f08cc3b785e088db00cc09b42c983f200cc23682c88a5b00cc16440cb8cde180c065866886f324e440183f486db00c409984c90aa610840ab423f887e08fa18ec36d09e908fe11f82c885eb27444b48284805f1f9424b802f0805070610d85b480cf02a40fc82f4805f1b9c017831d0f2214b41bc80670381047e033806b023d129610d84f485af1c0416b84a484c30794275822304c2079427587c88a57022c41d811e8a0b116c282450783ca1416149801481cb1b5c30f80e50dd5136e2db828485db00cc01a820685d70bac17482ed11190bae44882eb111512fe3ad828486f7023c1bd44b987d607f421e838d097e100a173c09d00821b3a171c4ef0e1d0b760fe838d0d6e12e426182e105ba0d2c0378966804f26040138029101d099613282e305da0b9c43342e390da0ba4471424787fa1e4a0e5c06910de0ba4472410987120aac0e5406991de239c23f88c880872604013820680830ed402183b5008201a4502811e80830ed411982e30bce148c020803909c612a4123828512720424045811f00d620243e881110cee1e8a021c2470a4608cc14289390212022c403811f00862814258886b11d60ba41e58518848f08cc17184e30bce010401c82470953)) (q (ReplayFast.packedGroup 6 0x6ec1d38137001a005c16f8275102e0dec215800103fe006c0058935040e01f449e8027074e18a42f4806908d60c4c0728025118e0ba44304025835204a4012818308fe222200dc0010072006a01ac47d0089006e000800b00b613941d585e100361d1425781e50d4204dc09286c70866089a00dc0010016016c27285e10756006c230803505da08fc15e40358002016c291801b00160eac2308927006a125427285e101a610dc03f84c88037000402d800b003613942f5401b8002002c02d84e50bc20eac0418053040207fc0a8801a80a700d402d800b0002020c24c81e703d202340a880530dcd02360b2800a810713942f084710a460eac205807f83ce14ac25f407b8c561b7431b40758cba1d0c270872c80c3082c403405b878600d4000800b00b611ec148807500c20804013871a80c3002c02d8291015e057c030893905bd01861f782ab10560b54030838f009e1f8203ac3ef040e07fc013808d00c30c84191849912e5016e16c842500b61e3201ac001001600d41988745095e079427680610a460eac1188137024a089c22b807880c3002c01a84af0e8a0cc403083c280db079409b812506b901860f284ed05260da40578584806b0004005803509ca0eac2f0806d00c2002c29184e50bc20eac1ab8471005e0b6416181e70eb60a144d6852b03220de42a3406d8016000427285e10756081c1a4800d12720b7c238800b000213941d582bd0bc21a8c1ab858b0146127a030c479087a0fd42a34047841601fa01ac3c312720d5c0008035040e17ec0308153047a028c0234061800208040f5820700c211ec03f89250da2145435d4061800208040f585fb040e002c1ab806105b2009c49284e280c30804103800b08fa05540b24035806a07ec0f481e7015e0d5c000800b0e320b6423d8289020e138a01ac001001607fc01a814b0d861c6201ac00103fe02bc005836906da12dc3d8402785da166a00cc07d0181000601380010232018400082330032210403a4019800201841f9823300da25c401a80190ffe01ec1e8831f01bd01ee00080610506248a01dc03b078501d640283c280db002c000803b00e90186000811900da0184000823300f6110404183c280f70184000823306ca0f0a03ac233078501b60008061100a08cc0364061800208cc116800b00ea0b0c0e283a706ae01ec030823d05860e9c059810881070a0c14a407b800201d416181c5001602cc0e681e70a520e7c2ab4075800208cc005803b00db04641e1403b86d21572000c281000100d64b8809e800706dc001402f88aa1ec200dc4e901350006119800b003607f4000802f006a140c25e806d012603f4067827b000e024402281530a161cec2ff854101f61edc05e40358002006c0fe8233001600ec11982830002006c0fe81f7001601ec1f68919083201d401a802d127a0c8a03ac075010304d43d8407b850624e439a83c3006a0aac1aa84990ffe0c5416f403b8a16205c1e1402f805e009e13d856c8003002c01383a704f6000401d807b0a1e12f429d800680f7006c01d8027001607dc20b840308721ec201dc001046600ec022c641010100ee00d81fd0016009c08a81f7073e105c1cc84030266126c14983a102a2063400a870901b6029a000c01b004e046c3e1827b03fa01140a9802f0a0601b404980fd019e024405e85ff01c6000407d402f803601140a78155001607dc01d802e804f08cc01383c280e3053c01dc41f0075009e00d81fd03ee002c13d8283127201ec038802708820a2c1c28516804f0da41c68511004d01c603d801b127201c40fb8233013a002a03fc82b05bd01ee00d8939067209ec005807103fa07dc11982d90b8e042c32083a102021a8a038c2330786006c0228155087e10dc0a781fd03ee08cc00585fd0a221e3423d4045846611f201dc693066a0052017c23308f5006e01d8525003600bc1f68817092a01dc34f8409127a001c3e5807a805f006c01d8233001601c402283a7040a14a429a8409098212ec262802f0ffa05e42f6808300aa1b3a022c01b00e200ec119800b074e1024377844b1022111c2438497023a040c0a48299001e05e403f81f1060a1e0c339888f008a233a03fc17f012901c600d803b0466002c1d3840908f613a420f807f040a14a4260802f02f209ec08d811508b2117416d807080ff006c119803b08f6107c00583a703f21bbc224850f0f61010e33486030cc2086c07c8662803700ec2928233045a002c138847d0c820204021806312320e9c204807f040a14a40f5823d02f2104c20c80dd127a032400d80a5063e05fc06540c990ba21cc1e4887680370ba445d88d50036234203fc00b00760e9c119847d0c820204292804312320b2420c89730c8211f435180cb00fe0bac06482e91172061446940c99176061446a407f90be218c0c2885a808708cc23e8641007608b400583a7008608140f580610586162c43888a701922262021c00b00760e9c1618409046611f43208081045a09c40fc841300fa040c20c84170806010c1cf87b10526126c214817d032a18c40cf858b11a6229c47c807f11ed010e13d8042814b21c445c88d300362332038c1c900e102560e08672807708cc01d809500ee0f0a04ac03b0466025404fc205014a0f0a04ac233078607e4119800b06d217cc05a827b1272025201dc233045a) (ReplayFast.packedGroup 6 0xe403c89350a52079c28184f1080217cc05a8001081a0c041d482e280f313c402a803f00ee028400085f900fe12f440b821b03c601d612e85b480bb0fe41af404189a6273427a85dd0f8e1bc43fc403f807e02840228040809b15542878137040901161d48000807f1b3c01f805d007e0134050403f807e028426281eb03d200042f782f9088d00fe36780410be61b3c0228205007e02dc06b80010aaa017608e87cd0436169a022c04500f201ec379868d00ba01d432e862f0ca61924266825b067501d603a84cd0362059c392407580ea1cb412384ad04b603441e74079808a035c026c00104361f342d3804987661df2022c03f01ae000418081fe80831ff42698055023a129201fc03f00f21f343be804d043616d4020403f80f20814277803f016a035c2068001056a112428784c9008a2404024811f02ed01e603c803f807e010203cc07901ad020e24686648057125c350802b010a1f2c0da87d680571a8405f802b00b21f2c1534081892a107c23684488057065c0ca849700560f1203fc495088a17dc23d407d85fe005c484400380061b54348407987660002038c6850d0e0d1434140698e7e0d7c31a406182a6066c23d814c80bb0f741ed864880b711cc0d040578e7e092c32b40538aaa1532021c0550996010a023c23508c1011608f816880871b2435c81cf0d79010603d86730c2e0f7430b86bf0cfa1a340b686b0807f0afc3fe805504360c7201dc0b50629001600280d480731a8400c4037855e1c6201ac02b016d00be0208186805b00242da40278bb6243401283e70c6a113c32f40258f161d9439e402187b2101200dc1e1027e006617f879b002f01ac0ba810c80270e940df810f030d003e3d883be801b0b0412a400b8aea065a002c0050f120a741508780800b0a7c1508776800710bc1584001810e000c08c80050662002c00180010e9200341e182310e8a003c28680ad09da0794257801308e201e413e8222802711e4009814b05b20052009c20b10560c3c00e400f8a1a03bc26d400d800a0cc400584ed000600043a481e5095e00340a98347007608c423c81e5005d003600180050e8a002c27680010e920cc400683c30a4608c401b843d01e209fa006c005095e079400584ed000600043a280ad06620db401184c30736089a002c00302320004001800509820804077893d0b5100160018001000a00340638153092e081c1e180f10a8d0036001800b001a00140008021001e0b6423c400d8002000c002800d001f11940a581510885003600183c307e202cc35b4005800a000c00082cf0842002c49380c7001a079c26484e5078500360018001000a0b3c00785230f4e00340098285128e002c1ab802108e2117c14786a3127e028c034400d8006001400785230f4e0d5c005800100420b3c00680c70416009c103843f03be044c00c827d061a009400d8016804f0014007820b00060004167801302e6148c3d3800b004211c406389290a9e10ec49f86a306ae006c3cc81ca804b03cc354401b8d721f8c357400f8006000400280c70785001600180510006000400782010166002c01280030002003c10080b1016602b40ff8005001611f429184e5050a0d1c089811701e203bc137854700360e642a9401b8e0e0c8c24d400f8002002c00d800f004b00841e1400f8036079c00180010016119c23c81130032059400682ed08ca050c00784ab0ecd003e0078373004a0c0c2e185c90af207440ea82ef004e0bc2012c2a10d71005e0798038800b005c00180010016001410080b10102055a010c4e50bc1001600b801b0002002c25d81e703d207ec0ab882b00c2208c016893d06461f34010823d0bc20e741d0800504fa00d2010c01b00c207ec41181e902ae00b419184bb03ce050c00083c30bc2119c01080250b221714181800e806b146401a803905461daa01cc7370e2a096c3b9889c806b1d543fb400f8dfe003c3cb4027847203fc1ef853f065d003e007872a804b028c1774021894206043c3401b800600041be40178002000c0ff84bb040e02c427d800b078617840b28478801f1e1c2c1874080070004005801b075e000c26081ff001e000400184c10402006c292897309b624f400e400f82a600d2001c01b0002002c0018745095e13b40f283a705a604941b8806d0385000e00d85250002002c1d78003001e24640a9847d0c820e9c00b400f8006006c292800100160ebc01c82850236003c2fd8201098a009c22f893d0042205c0aa805d06b6010a010c52508be0bd441582df02360ebc22f81c704e9003e000801b007214941428003001607ec0188021029e01c4007803108be009201cc0390002080426280030036002c4d689d1075e022c0ec81bb004e24f401f881702aa0dec021c16508f60994314403f84ea011a01cc20b000600c40fd801b0002002c0108071004b0e9c01f80b680430e9c20540178586202a001c0030002081c00d8525002e08dc230838b0779005e00d800103fe12ec292800b040e000c48c84c5075e11f432083a708da202a001c00103fe07a42628207126a006c292800b075e000c1428253128e25cc01383a7002e205c2248447090e119c00d800b074e0ebc10d811d0041005e23e864102fe010a001c27d0002081c02b893503fe07a40b984bb098e000c10584c50036002c1d7808b03b2))) (q (q (ReplayFast.packedGroup 6 0x1ffc2d7896512c6089403580c2804707941bb895d016202b401185ae805b1a84015c02b0b7a1d8c2d7402b844a088c3f78818804f1c14185402183ca049422e87ce803f028402a801f09a627342ee85db0b8a172c486802d09120bdc2b281430536000401083ef0752203c054802703ce00ca013c00100420ecc1d489cd0bba12242668027005612c42bf8068804f083c3164021803e00b44e685dd0b8a0bdc0a184990b32185401085030a52018c054859500ba1e12010c9cd0bba122426680210afe009a016c671000218542158373139a177426682510862051c35c83b30d8900ae1eb8340803f1abc02a800d0286007a014c0110669007e269841b04f1003600180290d56007c0068003005200ac28482d103ce134c02a84f3005a093c0d7864e805b015426984f303ce06bc3a7401f800600a428d802d0052000c28d8003005200ac00f84d70b6500b6004801f0b6900ae015848b006e000c014800d014200b40f28055040a17cc2da82d1049e140c4e6803b0bba176c0758658806f00a400184110916015401585b5049e1842016c3a70fb500ae00680030d2e00a6014802b001a1d1c1278646805300a4015802d0072079401b824f0a1200244e681af0ca100e60068029001200ac01681e5006e14244e681af0ea100de015800d0c7d00b6006802d074e0482016c02b0052002400689cd0bba0cb41f1402b803e00a401580090b6a0f74304402b80520f1c247802c80530034050401d821e0072012c1f5107d007610a874a801b01540008025001a04ec014400d8006128c198802b001a00740f38025005214a40548003094627342ed890d0bba172c0008331008a00ce2a8803303c205c422940338f2a11d4397402b80020ecc4e685db0bba134c001811d00020eb4021402989a61ae40d286ae801b27342ed890d0bba132c3be85b500ae00a42bf800d0c5900a61fc8068804f134c39e87690c69009600186c8803f000c251401d8662015400f8001004a04ec1d484f1007e007426984cb139a17740138491005210c430489cd0bba132c24884310a5202a41f085b508de11d430640298d5203dc3074027800204ec1d4866d139a176c2d180270c32188c05d83fb072d009e4e685e304821fd437c401d89a6000c26584f30bba178c1208027003a00a41528610805319143fa8778803b1f6c3bd83a30039009e37d86250fea1bda012c01f00520d0c00184d300820094124802700a201c2014c01f0686000c33780410492094434480510c21007e00083b3003d009e4e685dd09a6047402086a5090a069430440258cce099c334401f8232000c3e6811d059a16d200ec4930b69003612d85928007000c003842d00721f9400682fd0001003600180a103ca001c40f80390fca10b41b28123001a11cc27587e905890036001800701420ddc01c87e5045210b2005c3d3030d001e2788003000e125c22582f90e15001e00180550536001c000819b00b60ae415982a90ab21fec05487590016061c08e8253003d002e00180070002066c204849705720acc00586e7061205ea003c4f10536000c02a84f70066001c28181e7126a062c00e8759001a061c20f8253139a17742cc85770f521e2a00fc9cd0bba1664197878b0aed00760308037070607ba006c50300661d6410b846c800f13c400184f70066125c00384bd098a12dc20f840d0846018404b8099014204e4015822b00ca1f2c1a8805e800f13c400184f7028a007c2398981004a01dc006838301421fc41958007003a019402c85b6804b13dc4c0804708121bbc275808113da150400387cb003a017a00fc003028a13c417e847a8007000c1b28055003e14a44e685dd0b32167435c401f80060d9402a8025083e00a40f2837709d6081400f84490a1e12544e685dd0b321ae401e8066803f0a6c001802903ca081405680a9004a0cc40eb881f06ca0154215802706c20cac28787ed130201ec07e80f50be20c6c2fa8311017a049c00f4029804a000c1b28055014200040298205015227342ee857b0b32165407f402589e2000c1b2805500520cc4012803900fd0096012803d0ffa08642da403d87ca1aba014c00309e200e403f802880731314210842308a100a6001836500aa27342ee857b01fe1ff41ec8306804b00943a6402786661ae2001c027083e01e4275802903ca000c02687ec800701e4013802903ca000c281832b081201f2001c02900f20cc402a84f10006077401e4003853601e4198802900aa000c4e685dd0b3202440548021065d009e014807903ca009c01c8528807b0b9408e80830b69009e01480790662015417284cb139a177412e81ad004e1a440a3860680071a443d98002805301e40f28029007a13ac20f84490a1e1c3a01ec07700f20cc40f28055025e00f44e685dd0bb6172c48680490b6a154425940498aa20f3201ec02909e201e401e812f066201dc02a82e5009216d201ec1e5040a02d4057840d010d00a601483890a5100a603c82b5005201dc19881e509e200f4275841f0fe201ec042403d856a00f2041c2e50106023436a403d80aa27342ed890d0bba172c03c833105ca01dc27881d7025e11ec0a485b5079a107424e851d090622f401e88d6812301e419884f109ed02360ae84930d06095c347408788f6111a042c28d09ed01ee00381db0b9901e603c81e70a52) (ReplayFast.packedGroup 5 0x2426986150ad20bdc0a18331074e1a642ec86c4800b1b3c22680470ce2001c0a78155099618542ee85df00a61abc1f782bb000a17f400881fb11fe005c08840198c2a1b2400f80090e8a002c34c85dd049e17143f5868b047614a200ac61507ce011c02a82cd04ba0bca009c04d0d9e1af430a83950001003e00780130d89003e00786bd002a0e9c35c4015801e1af41388209075e1b3c11a89c7015213fc413401387f2096426f85370a1203b2007c36707fa07ca006c0490d7a014400082730772010c362400b80122732002c2bb07de240441e4003802607f4002800308f900160098045002a13ac0fe800503ce140c00787bf03de0cac26487190ace14b4320801b077e003424c8019033a013c00582130049002e275800b05b6098a006c1e70a06162c013800d060a23ca007c013008a005427581fd0986003c062836b06d21f52007c4c303ce140c007401989321e8401a819c802b004c0fe86cd00061904367856903ce135427985dd01d6176a009c1e7000224d4018803f003a004c3ac84fc8027007401f8935002a04c401881e70a06041401580290026054c00c401383ce0004009847d0c82229405084ce805724d400a81310002079c00e803f02d6006405081530c2e1b2c3c1802b07ba069a00ec03f126a0054098803103ce00bc092801d020900be49a8015026200c401e802f0712079c01e87cf08f624d401880150262140c389812b1302015c351403d807e24d400a81310062079c281803d09d60c9438c806c807f24d400a8131006202cc221803f003a012a017c1e70a06010200ec9350262079c2818059003a13b4149401d83ce0074017405983ce140c01e821d043e13e4253404b926a04c401881e70a06010401e84f9077d0106389812b077d00fe0f380010d8100560f380e7048900160f380010112075c4ff804100b617ec49a80a90062063c0c481530296056c122803f08fa1904131809900b2221c039801511da0a1c02e879b01c21d2416188e304ca00144e3804a80bb17ec0f38245013224d40a58031064e078202dc001008227fc0f380450116098c1ea4059808227fc0478359069a1f7a029c25100a5015e19e8264801707b4005405387d2124c0d1400380061b3a025c319009501461198407000101361d68000804708bc27380010092101c1db802280930ec4000403f83ce00fa023c15300050116000823480870fec1ef855a808301bc4bf403f82b606e41364017802e036417f403d837a16f40ad403b88ee08c201cc53112ae165201bc4e70a421402015c69b049e185a011c1e500462574015814b06ed00ce1eb829680470794011802d0406)) (q (ReplayFast.packedGroup 4 0x1b3c000800d076e1ae2001c0050d9e000c000803b0045000e00286cf0d32001c35e83ab000a1b3c117895d01521ae400180390d89001e003861500061b1412783f70b7217042d6826913e21ca413b80cd06521a2a003c0030d8a0014367822f041a257435c80330152152c2cc85b907ed001600182110d89000e00480050d32001c30a800300160ebc34586bd0b760ed42c382430d71002e0f6800709ce08bc4ae83af076a00dc010802c800f001434c800700161ae4007867b00221b3c1d786bd09ba0d8c0098597121a168c1fe851f0726094c12b80b90fe61b1c3ec868a8027001c002869900161ae4007867b0ec21652008c00700161ae40028699001e19ec3b089c68017001c0028699001e1d2433d4007800e002633d8005001e1a62003c00b000e1ae411786cf07b2002400286990ce2093403a400b845e1b3c023822f0d9e002400386b90d92002c13386ae80171b2411786cf0012134c22685dd0b8a172c2b482ca800f08bc1d386cf0d7a242c2ed85a3074e0e4435e40058232000c1dc800080071b3c30a80030d7202ac22685dd0b8a0054364801f001215a417b836f02860cc434c40038d9e185400286c90032007c004800b0bc6090400386bd0fea1b140098699049e1fac34583b30005001e36780050d92007c00585dd0b8a) (ReplayFast.packedGroup 0 0x86990006003c33d4001800a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17293 : (runProg 6 (evenMask 217) (s17293,get4 s17293 0) p17293).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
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
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6661 := (m.poolC false [36, 46] [57] 0 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6685 := (m.poolC false [39, 54] [57] 0 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h56 h63 h64 h76 h80 h84 h90 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u35 := (R u99 Z1765 99)
  have u44 := (R u108 Z2242 108)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4177 u20 20) u56 56) u84 84) u120 120)
  have u67 := (R (R (R (R Z4178 u20 20) u56 56) u84 84) u120 120)
  have u5 := (R (R (R (R Z4179 u20 20) u56 56) u84 84) u120 120)
  have u69 := (R (R (R (R Z4180 u20 20) u56 56) u84 84) u120 120)
  have u12 := (R (R (R (R (R Z4765 u20 20) u56 56) u76 76) u84 84) u120 120)
  have u45 := (R (R (R (R (R Z5169 u20 20) u56 56) u84 84) u109 109) u120 120)
  have u53 := (R (R (R (R (R Z5187 u20 20) u56 56) u84 84) u117 117) u120 120)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s17293 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6256 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R Z2448 u109 109) u127 127),Z3885⟩,⟨⟨(R u71 Z361 71),(R Z6993 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,(R u80 Z1649 80),(R (R u53 Z2740 53) u61 61),(R (R Z5103 u20 20) u84 84)⟩,⟨(R u7 Z725 7),Z1871,(R Z3119 u122 122),Z5301⟩,⟨Z1079,(R u108 Z2166 108),Z3596,Z5741⟩⟩,⟨⟨⟨(R u1 Z42 1),Z6448,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1388,(R u121 Z2541 121),Z4927⟩,⟨⟨(R u65 Z427 65),(R Z7251 u28 28),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1726,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R Z5132 u20 20) u84 84)⟩,⟨(R u80 (R Z807 u76 76) 80),Z1971,(R u126 Z3302 126),Z5476⟩,⟨(R u7 Z1132 7),(R u108 (R u99 Z2224 99) 108),Z3715,Z5942⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),Z6584,(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,(R Z1496 u94 94),Z2605,Z5002⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z7591 u28 28),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,Z1758,(R u121 Z2960 121),(R (R Z5172 u20 20) u84 84)⟩,⟨Z859,(R u71 Z2013 71),Z3378,(R (R Z5574 u56 56) u120 120)⟩,⟨(R u71 Z1171 71),(R u108 (R Z2293 u76 76) 108),Z3764,Z6028⟩⟩,⟨⟨⟨(R u7 Z314 7),(R Z6819 u28 28),(R u7 Z314 7),(R u7 Z314 7)⟩,Z1585,(R u99 Z2658 99),(R (R Z5058 u20 20) u84 84)⟩,⟨⟨Z652,(R Z7745 u28 28),Z652,Z652⟩,(R u99 (R Z1815 u67 67) 99),(R u57 Z3034 57),Z5241⟩,⟨Z958,Z2083,Z3489,Z5670⟩,⟨Z1235,(R u62 Z2362 62),Z3861,Z6160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6284,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1341,(R (R Z2453 u109 109) u127 127),(R (R Z4910 u20 20) u84 84)⟩,⟨⟨(R u71 Z366 71),(R Z7000 u28 28),(R u71 Z366 71),(R u71 Z366 71)⟩,(R u99 (R u65 Z1689 65) 99),(R u62 (R u53 Z2777 53) 62),(R (R Z5109 u20 20) u84 84)⟩,⟨(R u80 (R u71 Z740 71) 80),(R u53 (R u45 Z1888 45) 53),(R u62 Z3193 62),Z5420⟩,⟨Z1103,(R u108 Z2177 108),Z3616,Z5777⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6472,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1392,(R Z2556 u117 117),(R (R Z4934 u56 56) u120 120)⟩,⟨⟨Z440,Z7285,Z440,Z440⟩,Z1741,(R (R Z2877 u117 117) u127 127),(R (R Z5141 u20 20) u84 84)⟩,⟨(R u1 Z814 1),Z1975,Z3318,Z5494⟩,⟨(R u7 Z1141 7),(R u108 Z2270 108),Z3722,Z5968⟩⟩,⟨⟨⟨(R Z268 u5 5),Z6656,(R Z268 u5 5),(R Z268 u5 5)⟩,(R u62 Z1509 62),(R Z2611 u122 122),Z5010⟩,⟨⟨(R u12 Z548 12),(R Z7647 u28 28),(R u12 Z548 12),(R u12 Z548 12)⟩,Z1762,(R (R u121 Z2964 121) u122 122),(R (R (R (R Z5180 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R (R Z888 u20 20) u26 26),(R u99 (R u71 Z2021 71) 99),Z3385,Z5608⟩,⟨Z1177,(R u45 Z2310 45),Z3782,Z6060⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z6843 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,(R Z1602 u127 127),Z2668,(R (R Z5063 u20 20) u84 84)⟩,⟨⟨(R u80 Z680 80),(R Z7756 u28 28),(R u80 Z680 80),(R u80 Z680 80)⟩,Z1831,(R u121 Z3058 121),(R (R Z5255 u56 56) u120 120)⟩,⟨(R (R Z968 u67 67) u84 84),(R u121 Z2112 121),Z3501,Z5693⟩,⟨(R u121 (R u90 Z1270 90) 121),(R u62 Z2368 62),Z3868,Z6188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z6384,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1369,(R (R (R Z2480 u16 16) u44 44) u64 64),(R (R Z4915 u20 20) u84 84)⟩,⟨⟨Z387,Z7029,Z387,Z387⟩,(R u99 (R u65 Z1698 65) 99),(R u62 Z2790 62),(R (R Z5117 u20 20) u84 84)⟩,⟨(R u71 Z749 71),Z1924,(R u126 Z3198 126),Z5433⟩,⟨Z1115,(R (R Z2210 u35 35) u44 44),Z3653,(R (R Z5804 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6500,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1427,Z2585,Z4966⟩,⟨⟨(R u90 Z483 90),Z7516,(R u90 Z483 90),(R u90 Z483 90)⟩,Z1749,(R u57 Z2945 57),(R (R Z5146 u20 20) u84 84)⟩,⟨(R u65 Z843 65),(R u7 Z1986 7),Z3326,(R (R Z5506 u56 56) u120 120)⟩,⟨(R u7 Z1148 7),(R u108 Z2276 108),Z3738,Z5988⟩⟩,⟨⟨⟨Z291,Z6672,Z291,Z291⟩,(R u62 Z1520 62),Z2626,(R (R Z5026 u56 56) u120 120)⟩,⟨⟨(R u45 Z609 45),Z7680,(R u45 Z609 45),(R u45 Z609 45)⟩,(R u99 Z1797 99),Z3018,Z5211⟩,⟨(R u90 Z907 90),Z2031,Z3428,(R (R Z5622 u56 56) u120 120)⟩,⟨(R (R Z1207 u20 20) u56 56),(R (R u45 Z2319 45) u61 61),Z3823,Z6092⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z6861,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,Z1606,Z2694,(R (R (R (R Z5070 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R u80 Z691 80),(R Z7767 u28 28),(R u80 Z691 80),(R u80 Z691 80)⟩,(R (R Z1842 u35 35) u44 44),Z3071,(R (R Z5265 u56 56) u120 120)⟩,⟨Z1054,(R u121 Z2125 121),Z3524,(R (R Z5705 u56 56) u120 120)⟩,⟨(R u121 Z1277 121),(R u126 Z2393 126),Z3876,Z6212⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z6408,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1375,(R u108 (R u80 Z2498 80) 108),Z4922⟩,⟨⟨(R u65 Z418 65),Z7150,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1704 65),(R u126 Z2818 126),(R (R (R (R Z5124 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u80 Z800 80),Z1937,(R u63 Z3231 63),Z5458⟩,⟨(R Z1126 u94 94),(R u108 (R u99 Z2217 99) 108),Z3708,(R (R Z5844 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u12 Z159 12),(R Z6536 u28 28),(R u12 Z159 12),(R u12 Z159 12)⟩,(R Z1469 u61 61),Z2593,Z4981⟩,⟨⟨Z493,Z7544,Z493,Z493⟩,Z1754,(R u121 Z2956 121),(R (R (R (R Z5154 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u65 Z851 65),(R u7 Z1997 7),Z3372,(R (R Z5529 u56 56) u120 120)⟩,⟨(R u71 Z1163 71),(R u108 Z2285 108),Z3759,Z6008⟩⟩,⟨⟨⟨(R Z295 u69 69),Z6708,(R Z295 u69 69),(R Z295 u69 69)⟩,(R u63 Z1560 63),(R u99 Z2645 99),Z5042⟩,⟨⟨(R (R Z647 u69 69) u109 109),(R Z7733 u28 28),(R (R Z647 u69 69) u109 109),(R (R Z647 u69 69) u109 109)⟩,(R u99 Z1805 99),(R u57 Z3022 57),Z5229⟩,⟨(R (R Z938 u3 3) u20 20),Z2078,Z3445,Z5665⟩,⟨(R (R Z1231 u84 84) u120 120),(R u62 (R u45 Z2354 45) 62),Z3854,Z6128⟩⟩,⟨⟨⟨(R u7 Z338 7),Z6953,(R u7 Z338 7),(R u7 Z338 7)⟩,Z1637,(R (R Z2715 u84 84) u120 120),(R (R Z5093 u20 20) u84 84)⟩,⟨⟨(R u7 Z719 7),Z7815,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u108 (R u99 Z1852 99) 108),Z3102,(R (R Z5282 u56 56) u120 120)⟩,⟨(R (R Z1074 u69 69) u117 117),(R Z2159 u44 44),Z3589,Z5719⟩,⟨(R u90 Z1317 90),(R u63 (R u45 Z2404 45) 63),Z3880,Z6240⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6260,(R u1 Z6 1),(R u1 Z6 1)⟩,(R (R u90 Z1338 90) u122 122),(R (R Z2450 u109 109) u127 127),(R (R Z4904 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z6995 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u80 Z1651 80),(R (R u53 Z2741 53) u61 61),(R (R Z5104 u20 20) u84 84)⟩,⟨(R u80 (R u71 Z733 71) 80),(R u45 Z1876 45),(R u126 (R u121 Z3157 121) 126),(R (R Z5310 u56 56) u120 120)⟩,⟨Z1082,Z2171,Z3613,(R (R Z5744 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6452,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1389,(R u121 Z2542 121),Z4928⟩,⟨⟨(R u65 Z428 65),(R Z7252 u28 28),(R u65 Z428 65),(R u65 Z428 65)⟩,Z1729,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R (R Z5135 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u80 (R Z809 u76 76) 80),Z1972,(R u126 Z3303 126),(R (R Z5478 u56 56) u120 120)⟩,⟨(R u7 Z1135 7),(R u108 Z2225 108),Z3716,Z5956⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),Z6592,(R (R (R Z192 u67 67) u76 76) u84 84),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,(R Z1497 u94 94),(R Z2607 u122 122),Z5003⟩,⟨⟨(R (R Z541 u67 67) u76 76),(R Z7596 u28 28),(R (R Z541 u67 67) u76 76),(R (R Z541 u67 67) u76 76)⟩,Z1759,(R u121 Z2961 121),(R (R Z5173 u20 20) u84 84)⟩,⟨Z864,(R u99 (R u71 Z2016 71) 99),Z3380,Z5575⟩,⟨(R u71 Z1172 71),(R u108 (R Z2294 u76 76) 108),Z3775,Z6040⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),Z6837,(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1590,(R u99 Z2659 99),(R (R Z5059 u20 20) u84 84)⟩,⟨⟨Z657,(R Z7746 u28 28),Z657,Z657⟩,(R u99 (R Z1816 u67 67) 99),(R u121 Z3046 121),Z5242⟩,⟨(R (R Z964 u67 67) u84 84),(R u57 Z2086 57),Z3491,Z5673⟩,⟨(R u57 Z1248 57),(R u62 Z2364 62),Z3863,Z6168⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6292,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1352,Z2454,(R (R Z4911 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z7011,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u65 Z1692 65),(R u62 (R u53 Z2780 53) 62),(R (R (R (R Z5112 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u71 Z742 71),(R (R Z1919 u69 69) u109 109),(R (R u62 (R Z3194 u61 61) 62) u64 64),Z5422⟩,⟨Z1105,Z2180,Z3619,(R (R Z5780 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z6484,(R u65 Z66 65),(R u65 Z66 65)⟩,Z1393,Z2560,Z4935⟩,⟨⟨(R u12 Z453 12),(R Z7502 u28 28),(R u12 Z453 12),(R u12 Z453 12)⟩,Z1743,(R u57 Z2933 57),(R (R Z5142 u20 20) u84 84)⟩,⟨(R u1 Z817 1),Z1976,Z3319,(R (R Z5496 u56 56) u120 120)⟩,⟨(R u7 Z1143 7),(R u108 Z2271 108),Z3733,Z5976⟩⟩,⟨⟨⟨(R Z269 u5 5),Z6661,(R Z269 u5 5),(R Z269 u5 5)⟩,(R u62 Z1510 62),(R Z2612 u122 122),Z5015⟩,⟨⟨(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R Z7649 u28 28),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44),(R (R (R (R u12 Z569 12) u16 16) u28 28) u44 44)⟩,Z1764,(R u62 (R u57 Z2966 57) 62),(R (R Z5181 u20 20) u84 84)⟩,⟨(R u90 Z895 90),(R u99 (R u71 Z2022 71) 99),Z3388,Z5612⟩,⟨Z1182,(R u45 Z2313 45),Z3803,(R Z6064 u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z6845 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,(R Z1603 u127 127),Z2669,(R (R Z5064 u20 20) u84 84)⟩,⟨⟨Z683,(R Z7760 u28 28),Z683,Z683⟩,Z1834,(R u121 Z3059 121),Z5258⟩,⟨Z1023,(R u121 Z2117 121),Z3505,(R (R Z5695 u56 56) u120 120)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R u126 Z2386 126),Z3873,Z6192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z6392,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1372,(R u108 (R u80 Z2487 80) 108),(R (R Z4916 u20 20) u84 84)⟩,⟨⟨(R u1 Z392 1),(R Z7128 u28 28),(R u1 Z392 1),(R u1 Z392 1)⟩,(R u99 (R u65 Z1700 65) 99),(R u62 Z2792 62),(R (R Z5118 u20 20) u84 84)⟩,⟨(R u80 Z787 80),Z1925,(R u126 Z3201 126),(R (R Z5440 u56 56) u120 120)⟩,⟨Z1121,(R Z2212 u44 44),Z3658,Z5805⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6512,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u90 Z1433 90),Z2586,Z4973⟩,⟨⟨(R u90 Z485 90),Z7520,(R u90 Z485 90),(R u90 Z485 90)⟩,Z1750,(R (R u57 Z2948 57) u61 61),(R (R Z5148 u20 20) u84 84)⟩,⟨(R u65 Z845 65),(R u7 Z1987 7),Z3337,Z5515⟩,⟨(R u7 Z1149 7),(R u108 Z2279 108),Z3739,(R Z5992 u28 28)⟩⟩,⟨⟨⟨Z292,Z6680,Z292,Z292⟩,Z1553,Z2631,Z5027⟩,⟨⟨(R Z620 u5 5),Z7710,(R Z620 u5 5),(R Z620 u5 5)⟩,(R u99 Z1799 99),(R u63 (R u57 Z3019 57) 63),Z5222⟩,⟨(R u90 Z908 90),Z2041,Z3437,(R (R Z5640 u56 56) u120 120)⟩,⟨Z1210,(R (R u45 Z2320 45) u61 61),Z3830,Z6100⟩⟩,⟨⟨⟨Z334,Z6872,Z334,Z334⟩,Z1608,Z2695,(R (R Z5071 u20 20) u84 84)⟩,⟨⟨(R Z703 u94 94),Z7806,(R Z703 u94 94),(R Z703 u94 94)⟩,(R u108 (R u99 Z1846 99) 108),(R (R Z3092 u44 44) u64 64),Z5266⟩,⟨(R Z1070 u69 69),(R Z2131 u109 109),Z3545,Z5710⟩,⟨(R u121 Z1279 121),(R u126 Z2394 126),Z3877,Z6216⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6416,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1376,(R u57 (R u53 Z2512 53) 57),Z4923⟩,⟨⟨(R u65 Z421 65),Z7165,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1712,(R (R Z2821 u117 117) u120 120),(R (R Z5125 u20 20) u84 84)⟩,⟨(R u80 Z804 80),Z1957,(R (R u63 (R Z3232 u61 61) 63) u64 64),Z5459⟩,⟨(R Z1127 u94 94),(R u108 Z2219 108),Z3710,(R (R Z5854 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z6560 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R Z1470 u61 61),Z2598,Z4985⟩,⟨⟨(R u12 Z503 12),Z7559,(R u12 Z503 12),(R u12 Z503 12)⟩,Z1755,(R u121 Z2957 121),(R (R Z5155 u20 20) u84 84)⟩,⟨(R u65 Z853 65),(R u71 Z2007 71),Z3373,(R (R Z5539 u56 56) u120 120)⟩,⟨(R u71 Z1165 71),(R u108 (R Z2290 u76 76) 108),Z3760,Z6012⟩⟩,⟨⟨⟨(R Z296 u69 69),Z6729,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u63 Z1566 63),(R u99 Z2647 99),(R (R Z5044 u56 56) u120 120)⟩,⟨⟨(R (R Z649 u69 69) u109 109),(R Z7735 u28 28),(R (R Z649 u69 69) u109 109),(R (R Z649 u69 69) u109 109)⟩,(R u99 Z1808 99),(R u63 (R u57 Z3029 57) 63),(R (R Z5232 u56 56) u120 120)⟩,⟨(R (R Z940 u3 3) u20 20),(R Z2079 u120 120),Z3446,Z5666⟩,⟨(R Z1232 u120 120),(R u62 (R u45 Z2356 45) 62),Z3858,Z6136⟩⟩,⟨⟨⟨(R u7 Z340 7),Z6957,(R u7 Z340 7),(R u7 Z340 7)⟩,(R u80 Z1638 80),(R (R Z2717 u84 84) u120 120),(R (R (R (R Z5099 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u7 Z720 7),(R u99 Z1854 99),(R u108 Z3107 108),Z5292⟩,⟨(R (R Z1075 u69 69) u117 117),(R Z2160 u44 44),Z3591,Z5732⟩,⟨(R u90 Z1322 90),(R u63 Z2407 63),Z3881,Z6244⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z6272,(R u1 Z15 1),(R u1 Z15 1)⟩,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R Z2451 u109 109) u127 127),(R (R Z4906 u20 20) u84 84)⟩,⟨⟨(R u71 Z363 71),(R Z6996 u28 28),(R u71 Z363 71),(R u71 Z363 71)⟩,(R Z1654 u94 94),(R (R u53 Z2744 53) u61 61),(R (R Z5105 u20 20) u84 84)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u53 (R u45 Z1879 45) 53),(R u62 Z3191 62),Z5418⟩,⟨Z1088,(R u108 Z2173 108),Z3614,(R (R Z5771 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6456 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,Z1390,(R u121 Z2547 121),Z4931⟩,⟨⟨(R u65 Z431 65),(R Z7255 u28 28),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1734,(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z5136 u20 20) u84 84)⟩,⟨(R u80 (R Z810 u76 76) 80),Z1973,(R u126 Z3306 126),Z5479⟩,⟨(R u7 Z1137 7),(R u99 Z2233 99),Z3718,Z5960⟩⟩,⟨⟨⟨Z247,Z6600,Z247,Z247⟩,(R Z1498 u94 94),(R Z2608 u122 122),Z5006⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z7641,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,Z1760,(R u121 Z2962 121),(R (R (R (R Z5175 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R (R Z885 u20 20) u26 26),(R u71 Z2018 71),Z3382,Z5591⟩,⟨(R u71 Z1174 71),(R u45 Z2302 45),Z3776,Z6048⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z6839 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1591,Z2661,(R (R Z5060 u20 20) u84 84)⟩,⟨⟨(R Z675 u16 16),(R Z7747 u28 28),(R Z675 u16 16),(R Z675 u16 16)⟩,Z1818,(R u121 Z3047 121),(R (R Z5244 u56 56) u120 120)⟩,⟨(R (R Z966 u67 67) u84 84),(R u57 (R u45 Z2089 45) 57),Z3498,(R (R Z5677 u56 56) u120 120)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R u62 Z2365 62),Z3864,Z6172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6356,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1358,(R (R Z2475 u44 44) u64 64),(R (R Z4912 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z7014,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u65 Z1694 65),(R u62 (R u53 Z2781 53) 62),(R (R Z5113 u20 20) u84 84)⟩,⟨(R u71 Z745 71),(R (R (R Z1921 u69 69) u109 109) u117 117),(R u126 Z3195 126),Z5424⟩,⟨Z1109,(R Z2187 u122 122),Z3620,(R (R Z5786 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6492,(R u65 Z67 65),(R u65 Z67 65)⟩,(R u90 Z1421 90),Z2581,(R (R Z4963 u56 56) u120 120)⟩,⟨⟨(R u90 Z472 90),Z7506,(R u90 Z472 90),(R u90 Z472 90)⟩,Z1744,(R u57 Z2936 57),(R (R Z5143 u20 20) u84 84)⟩,⟨(R u1 Z823 1),Z1977,Z3322,Z5497⟩,⟨(R u7 Z1145 7),(R u108 Z2273 108),Z3735,Z5980⟩⟩,⟨⟨⟨(R Z270 u5 5),Z6664,(R Z270 u5 5),(R Z270 u5 5)⟩,(R u62 Z1515 62),Z2613,(R (R Z5018 u56 56) u120 120)⟩,⟨⟨Z599,Z7665,Z599,Z599⟩,(R u99 Z1793 99),(R u62 (R u57 Z2970 57) 62),(R (R (R (R Z5184 u20 20) u56 56) u84 84) u120 120)⟩,⟨Z897,(R u71 Z2023 71),Z3425,(R (R Z5614 u56 56) u120 120)⟩,⟨(R Z1203 u20 20),(R (R u45 Z2316 45) u61 61),Z3805,Z6080⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z6846 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,(R Z1604 u127 127),Z2674,(R (R Z5066 u20 20) u84 84)⟩,⟨⟨Z685,(R Z7761 u28 28),Z685,Z685⟩,Z1837,(R u121 Z3060 121),Z5259⟩,⟨(R u53 Z1032 53),(R u121 Z2119 121),Z3519,Z5696⟩,⟨(R u121 Z1274 121),(R u126 Z2388 126),Z3874,(R Z6196 u28 28)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z6400,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1373,(R u80 Z2489 80),(R (R (R (R Z4918 u20 20) u56 56) u84 84) u120 120)⟩,⟨⟨(R u1 Z398 1),(R Z7132 u28 28),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u99 (R u65 Z1701 65) 99),(R u126 Z2815 126),(R (R Z5120 u20 20) u84 84)⟩,⟨(R u80 Z794 80),Z1928,(R u126 Z3207 126),Z5443⟩,⟨(R Z1123 u94 94),(R (R Z2213 u35 35) u44 44),Z3689,(R (R Z5808 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6524,(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1445 u76 76) u84 84),Z2587,(R (R Z4976 u56 56) u120 120)⟩,⟨⟨(R u90 Z486 90),(R Z7525 u28 28),(R u90 Z486 90),(R u90 Z486 90)⟩,Z1752,(R u121 Z2954 121),(R (R Z5150 u20 20) u84 84)⟩,⟨(R u65 Z847 65),(R u7 Z1992 7),Z3339,(R (R Z5518 u56 56) u120 120)⟩,⟨(R u71 Z1158 71),(R u108 Z2280 108),Z3756,Z5996⟩⟩,⟨⟨⟨Z293,Z6685,Z293,Z293⟩,Z1554,(R u99 Z2642 99),Z5036⟩,⟨⟨Z628,Z7725,Z628,Z628⟩,(R u99 Z1802 99),(R u57 Z3020 57),Z5223⟩,⟨(R u90 Z910 90),(R Z2055 u56 56),Z3439,Z5653⟩,⟨Z1222,Z2348,Z3833,Z6120⟩⟩,⟨⟨⟨(R u7 Z335 7),Z6876,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1628 u28 28) u64 64),Z2700,(R (R Z5088 u20 20) u84 84)⟩,⟨⟨Z705,Z7807,Z705,Z705⟩,(R u99 Z1848 99),(R (R Z3093 u28 28) u64 64),(R (R Z5274 u56 56) u120 120)⟩,⟨(R (R Z1072 u69 69) u117 117),Z2141,Z3546,Z5711⟩,⟨(R u121 Z1280 121),(R Z2396 u109 109),Z3878,Z6224⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z6428,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1384,(R u57 (R u53 Z2518 53) 57),Z4924⟩,⟨⟨(R u65 Z422 65),(R Z7248 u28 28),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1723,(R u63 (R u53 Z2836 53) 63),(R (R Z5127 u20 20) u84 84)⟩,⟨(R u80 (R Z805 u76 76) 80),Z1968,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R Z5470 u56 56) u120 120)⟩,⟨(R Z1128 u94 94),(R u108 (R u99 Z2220 99) 108),Z3712,(R (R Z5860 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z6568 u28 28),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,(R Z1472 u61 61),Z2599,Z4986⟩,⟨⟨(R Z519 u3 3),Z7566,(R Z519 u3 3),(R Z519 u3 3)⟩,Z1756,(R u121 Z2958 121),(R (R (R (R Z5162 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u65 Z854 65),(R u99 (R u71 Z2010 71) 99),Z3375,(R (R Z5548 u56 56) u120 120)⟩,⟨(R u71 Z1167 71),(R u108 (R Z2291 u76 76) 108),Z3762,Z6020⟩⟩,⟨⟨⟨(R Z298 u69 69),Z6777,(R Z298 u69 69),(R Z298 u69 69)⟩,Z1580,(R u99 Z2649 99),Z5045⟩,⟨⟨(R (R Z650 u69 69) u109 109),(R Z7742 u28 28),(R (R Z650 u69 69) u109 109),(R (R Z650 u69 69) u109 109)⟩,(R u99 (R Z1813 u67 67) 99),(R u63 (R u57 Z3030 57) 63),Z5233⟩,⟨(R (R Z942 u3 3) u20 20),(R Z2081 u120 120),Z3447,Z5667⟩,⟨(R (R Z1233 u84 84) u120 120),(R u62 (R u45 Z2358 45) 62),Z3859,Z6148⟩⟩,⟨⟨⟨(R u7 Z341 7),Z6980,(R u7 Z341 7),(R u7 Z341 7)⟩,(R u80 Z1640 80),(R (R Z2718 u84 84) u120 120),(R (R Z5100 u20 20) u84 84)⟩,⟨(R u7 Z722 7),(R u108 Z1858 108),Z3115,(R (R Z5295 u56 56) u120 120)⟩,⟨Z1076,(R Z2162 u44 44),Z3593,(R (R Z5735 u56 56) u120 120)⟩,⟨(R u90 Z1328 90),(R u63 (R u45 Z2413 45) 63),Z3882,Z6248⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6276,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z2452 u127 127),(R (R Z4908 u20 20) u84 84)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R Z6999 u28 28),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,Z1659,Z2772,(R (R Z5108 u20 20) u84 84)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u53 (R u45 Z1885 45) 53),(R u62 Z3192 62),Z5419⟩,⟨Z1089,(R u108 Z2175 108),Z3615,(R (R Z5776 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6460,(R u65 Z64 65),(R u65 Z64 65)⟩,Z1391,(R u121 Z2548 121),Z4932⟩,⟨⟨Z436,Z7270,Z436,Z436⟩,Z1740,(R (R Z2876 u120 120) u127 127),(R (R Z5138 u20 20) u84 84)⟩,⟨Z811,Z1974,(R (R Z3315 u120 120) u127 127),(R (R Z5491 u56 56) u120 120)⟩,⟨(R u7 Z1139 7),(R u108 Z2269 108),Z3719,Z5964⟩⟩,⟨⟨⟨Z259,Z6608,Z259,Z259⟩,(R u62 Z1504 62),(R Z2610 u122 122),(R (R Z5009 u56 56) u120 120)⟩,⟨⟨(R (R Z544 u67 67) u76 76),(R Z7644 u28 28),(R (R Z544 u67 67) u76 76),(R (R Z544 u67 67) u76 76)⟩,Z1761,(R u121 Z2963 121),(R (R Z5176 u20 20) u84 84)⟩,⟨(R Z887 u20 20),(R u71 Z2019 71),Z3384,(R (R Z5605 u56 56) u120 120)⟩,⟨(R u71 Z1175 71),(R u45 Z2304 45),Z3778,Z6056⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z6840 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,(R Z1601 u127 127),Z2666,(R (R Z5062 u20 20) u84 84)⟩,⟨⟨(R u80 Z679 80),(R Z7754 u28 28),(R u80 Z679 80),(R u80 Z679 80)⟩,Z1830,(R u121 Z3048 121),Z5251⟩,⟨(R (R Z967 u67 67) u84 84),(R u57 (R u45 Z2095 45) 57),Z3500,(R (R Z5690 u56 56) u120 120)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R u62 Z2367 62),Z3866,Z6184⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z6368,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1364 u28 28),(R (R (R Z2477 u16 16) u44 44) u64 64),(R (R Z4914 u20 20) u84 84)⟩,⟨⟨(R u71 Z370 71),Z7026,(R u71 Z370 71),(R u71 Z370 71)⟩,(R u65 Z1695 65),(R u62 Z2789 62),(R (R Z5116 u20 20) u84 84)⟩,⟨(R u71 Z748 71),(R (R (R Z1923 u69 69) u109 109) u117 117),(R u126 Z3197 126),Z5432⟩,⟨Z1114,Z2189,Z3641,(R (R Z5799 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z6496 u28 28),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u90 Z1424 90),Z2582,Z4964⟩,⟨⟨(R u90 Z476 90),Z7510,(R u90 Z476 90),(R u90 Z476 90)⟩,Z1746,(R u57 Z2940 57),(R (R (R (R Z5145 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u65 Z840 65),(R u7 Z1981 7),Z3323,(R (R Z5500 u56 56) u120 120)⟩,⟨(R u7 Z1146 7),(R u108 Z2274 108),Z3737,Z5984⟩⟩,⟨⟨⟨Z289,Z6668,Z289,Z289⟩,(R u62 Z1516 62),Z2620,Z5023⟩,⟨⟨(R u45 Z606 45),Z7677,(R u45 Z606 45),(R u45 Z606 45)⟩,(R u99 Z1794 99),(R u62 (R u57 Z2971 57) 62),(R (R (R (R Z5190 u20 20) u56 56) u84 84) u120 120)⟩,⟨(R u90 Z899 90),Z2030,Z3427,Z5619⟩,⟨(R (R Z1205 u20 20) u56 56),(R (R u45 Z2318 45) u61 61),Z3806,Z6084⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z6847 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1605 u127 127),Z2680,(R (R Z5067 u20 20) u84 84)⟩,⟨⟨(R u80 Z689 80),(R Z7762 u28 28),(R u80 Z689 80),(R u80 Z689 80)⟩,(R (R Z1839 u35 35) u44 44),(R Z3069 u127 127),Z5262⟩,⟨(R Z1044 u5 5),(R u121 Z2123 121),Z3522,(R (R Z5699 u56 56) u120 120)⟩,⟨(R u121 Z1276 121),(R u126 Z2391 126),Z3875,Z6200⟩⟩⟩,⟨⟨⟨⟨Z35,Z6404,Z35,Z35⟩,Z1374,(R u108 (R u80 Z2493 80) 108),(R (R Z4919 u20 20) u84 84)⟩,⟨⟨(R u65 Z415 65),(R Z7135 u28 28),(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1703 65),(R u126 Z2816 126),(R (R Z5121 u20 20) u84 84)⟩,⟨(R u80 Z798 80),Z1931,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z5451 u56 56) u120 120)⟩,⟨(R Z1124 u94 94),(R (R Z2214 u35 35) u44 44),Z3707,(R (R Z5840 u56 56) u120 120)⟩⟩,⟨⟨⟨Z141,Z6532,Z141,Z141⟩,Z1461,Z2590,Z4977⟩,⟨⟨(R Z488 u76 76),(R Z7530 u28 28),(R Z488 u76 76),(R Z488 u76 76)⟩,Z1753,(R u121 Z2955 121),(R (R Z5151 u20 20) u84 84)⟩,⟨(R u65 Z849 65),(R u7 Z1993 7),Z3341,Z5521⟩,⟨(R u71 Z1161 71),(R u108 Z2282 108),Z3758,Z6000⟩⟩,⟨⟨⟨(R Z294 u69 69),Z6688,(R Z294 u69 69),(R Z294 u69 69)⟩,(R u63 Z1557 63),Z2643,(R (R Z5039 u56 56) u120 120)⟩,⟨⟨Z631,Z7732,Z631,Z631⟩,(R u99 Z1803 99),(R u57 Z3021 57),Z5224⟩,⟨(R Z913 u84 84),(R Z2077 u120 120),Z3443,Z5661⟩,⟨(R (R Z1230 u84 84) u120 120),(R u62 (R u45 Z2351 45) 62),Z3835,Z6124⟩⟩,⟨⟨⟨(R u7 Z337 7),Z6881,(R u7 Z337 7),(R u7 Z337 7)⟩,(R (R (R Z1629 u16 16) u28 28) u64 64),Z2706,(R (R Z5090 u20 20) u84 84)⟩,⟨⟨(R u7 Z716 7),Z7810,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u99 Z1851 99),(R (R (R Z3094 u28 28) u44 44) u64 64),Z5279⟩,⟨(R (R Z1073 u69 69) u117 117),(R Z2157 u44 44),Z3579,Z5715⟩,⟨(R u90 Z1316 90),(R u45 Z2402 45),Z3879,Z6232⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6440,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1387,(R u121 Z2535 121),Z4926⟩,⟨⟨(R u65 Z424 65),(R Z7249 u28 28),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1724,(R u63 (R u53 Z2839 53) 63),(R (R Z5128 u20 20) u84 84)⟩,⟨(R u80 (R Z806 u76 76) 80),Z1969,(R (R u63 (R Z3234 u61 61) 63) u64 64),Z5475⟩,⟨Z1129,(R u108 (R u99 Z2223 99) 108),Z3713,(R (R Z5866 u56 56) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),Z6580,(R (R Z190 u67 67) u84 84),(R (R Z190 u67 67) u84 84)⟩,(R Z1495 u94 94),Z2602,(R (R Z4988 u56 56) u120 120)⟩,⟨⟨Z535,(R Z7568 u28 28),Z535,Z535⟩,Z1757,(R u121 Z2959 121),(R (R Z5163 u20 20) u84 84)⟩,⟨(R u65 Z856 65),(R u71 Z2012 71),Z3376,(R (R Z5569 u56 56) u120 120)⟩,⟨(R u71 Z1169 71),(R u108 (R Z2292 u76 76) 108),Z3763,Z6024⟩⟩,⟨⟨⟨(R u7 Z304 7),Z6804,(R u7 Z304 7),(R u7 Z304 7)⟩,Z1582,(R u99 Z2655 99),(R (R Z5048 u56 56) u120 120)⟩,⟨⟨(R (R Z651 u69 69) u109 109),(R Z7743 u28 28),(R (R Z651 u69 69) u109 109),(R (R Z651 u69 69) u109 109)⟩,(R u99 (R Z1814 u67 67) 99),(R u63 (R u57 Z3031 57) 63),Z5237⟩,⟨(R Z943 u3 3),(R Z2082 u120 120),Z3454,(R (R Z5669 u56 56) u120 120)⟩,⟨(R (R Z1234 u84 84) u120 120),(R u62 Z2360 62),Z3860,Z6152⟩⟩,⟨⟨⟨(R u7 Z344 7),Z6990,(R u7 Z344 7),(R u7 Z344 7)⟩,(R u80 Z1642 80),(R u53 Z2735 53),(R (R Z5102 u20 20) u84 84)⟩,⟨(R u7 Z723 7),(R u108 Z1864 108),(R u108 Z3117 108),(R (R Z5300 u56 56) u120 120)⟩,⟨Z1077,(R u108 Z2164 108),Z3595,(R (R Z5740 u56 56) u120 120)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R u63 (R u45 Z2415 45) 63),Z3883,Z6252⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17293 ok17293)
