import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1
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
private def s25995 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008923970718318620) (lf 57349) (lf 57349)) (node (lf 3288703017) (lf 1130500272620437512) (lf 3288703017) (lf 3288703017)) (node (lf 66526426882121) (lf 107763280150566) (lf 66526426882121) (lf 66526426882121)) (lf 3277079)) (node (node (lf 1695889) (lf 7379535393577343860780) (lf 1695889) (lf 1695889)) (node (lf 864796144299327646) (lf 1130511269750145062) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 53332287299617) (lf 1044949475510779984) (lf 53332287299617) (lf 53332287299617)) (lf 3375445)) (node (node (lf 33537319477275) (lf 7896107285733515526202) (lf 33537319477275) (lf 33537319477275)) (node (lf 40136939708425) (lf 127552476479496) (lf 40136939708425) (lf 40136939708425)) (lf 8121032805) (lf 102263641554972)) (node (node (lf 10846928731713944436742) (lf 1035951073020084296) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 990906280788394124) (lf 7674737329858134196246) (lf 990906280788394124) (lf 990906280788394124)) (lf 16577650871) (lf 14362001419))) (node (node (node (lf 1597603) (lf 900814488306286632) (lf 1597603) (lf 1597603)) (node (lf 1466531) (lf 138001461116940) (lf 1466531) (lf 1466531)) (node (lf 1117015867454570696) (lf 7969876238833885413418) (lf 1117015867454570696) (lf 1117015867454570696)) (lf 3178789)) (node (node (lf 2214731785) (lf 1035937877001306156) (lf 2214731785) (lf 2214731785)) (node (lf 140750441808032) (lf 1130514568956166192) (lf 140750441808032) (lf 140750441808032)) (node (lf 141302345441489) (lf 8560226107782356140102) (lf 141302345441489) (lf 141302345441489)) (lf 3277151)) (node (node (lf 12819112095) (lf 1035951072080560186) (lf 12819112095) (lf 12819112095)) (node (lf 57730333745161) (lf 7674566187574735667212) (lf 57730333745161) (lf 57730333745161)) (lf 1941613) (lf 1138728)) (node (node (lf 57727112241161) (lf 1117012562409111636) (lf 57727112241161) (lf 57727112241161)) (node (lf 123709085573321) (lf 114359544709146) (lf 123709085573321) (lf 123709085573321)) (lf 893021) (lf 1884171))) (node (node (node (lf 1122313) (lf 13422362664) (lf 1122313) (lf 1122313)) (node (lf 855784546461073558) (lf 1130517865746268182) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 6241869909) (lf 8191327243009885143088) (lf 6241869909) (lf 6241869909)) (lf 3359031)) (node (node (lf 1812127763) (lf 1035953270164324396) (lf 1812127763) (lf 1812127763)) (node (lf 8338874188302428700867) (lf 138001998397510) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 59930430972003) (lf 3539313)) (node (node (lf 12953329823) (lf 1116998268757901376) (lf 12953329823) (lf 12953329823)) (node (lf 128106595131529) (lf 8560226075896518934540) (lf 128106595131529) (lf 128106595131529)) (lf 974947) (lf 981890277923356683)) (node (node (lf 783720904639398026) (lf 123159664394326) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 12544308438262509879364) (lf 7969786161343779700768) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3162371) (lf 900814488306286620))) (node (node (node (lf 1269899) (lf 126458467663912) (lf 1269899) (lf 1269899)) (node (lf 1126002723126591642) (lf 16845635616) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 123710025195727) (lf 118760544075846) (lf 123710025195727) (lf 123710025195727)) (lf 3162439)) (node (node (lf 1777801) (lf 126456051695670) (lf 1777801) (lf 1777801)) (node (lf 118210990497987) (lf 82472499068936) (lf 118210990497987) (lf 118210990497987)) (lf 1062975421309026468) (lf 3416479)) (node (node (lf 12013854883) (lf 981894675970031688) (lf 12013854883) (lf 12013854883)) (node (lf 120410416439491) (lf 8191147084731138834454) (lf 120410416439491) (lf 120410416439491)) (lf 1126035161941164210) (lf 1117002667811340360)) (node (node (lf 130303739125925) (lf 125359358771296) (lf 130303739125925) (lf 130303739125925)) (node (lf 118211661586583) (lf 7674737335355692335136) (lf 118211661586583) (lf 118211661586583)) (lf 3293449) (lf 126456722620444)))) (node (node (node (node (lf 548869) (lf 1008926169741606940) (lf 548869) (lf 548869)) (node (lf 4362477585) (lf 1130512367248523272) (lf 4362477585) (lf 4362477585)) (node (lf 66526963769417) (lf 118758396592166) (lf 66526963769417) (lf 66526963769417)) (lf 3195163)) (node (node (lf 1302663) (lf 102266124582956) (lf 1302663) (lf 1302663)) (node (lf 1581121) (lf 1130522264866586662) (lf 1581121) (lf 1581121)) (node (lf 12986944727638820388896) (lf 7969885260326791331908) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3490133)) (node (node (lf 85837127663781805736280076) (lf 109963645616186) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 57730333745223) (lf 8560172030501967134728) (lf 57730333745223) (lf 57730333745223)) (lf 8121032777) (lf 9060384796)) (node (node (lf 127005875298467) (lf 125357748158536) (lf 127005875298467) (lf 127005875298467)) (node (lf 1062970472298741900) (lf 6493974574551758274586) (lf 1062970472298741900) (lf 1062970472298741900)) (lf 1693419988264583256) (lf 1008926172627337306))) (node (node (node (lf 4630585349) (lf 11543085096) (lf 4630585349) (lf 4630585349)) (node (lf 1466533) (lf 1130517865075179532) (lf 1466533) (lf 1466533)) (node (lf 12765570287955624935450) (lf 108863462883376) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3227943)) (node (node (lf 5436088337) (lf 981879282807242796) (lf 5436088337) (lf 5436088337)) (node (lf 5033746499) (lf 1130531061630828592) (lf 5033746499) (lf 5033746499)) (node (lf 8302034753247350751392) (lf 7969930299621600002122) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3490145)) (node (node (lf 14966579355) (lf 136351925076026) (lf 14966579355) (lf 14966579355)) (node (lf 128106595147973) (lf 7305703363693911605260) (lf 128106595147973) (lf 128106595147973)) (lf 1941733) (lf 981879282806915083)) (node (node (lf 10920940892388331929636) (lf 15301640276) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1008921229322158224) (lf 999903581216423962) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 2105595) (lf 16643981323))) (node (node (node (lf 9740205138888510980100) (lf 123151745450024) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1107989974220062870) (lf 1130500273828397082) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 6241820701) (lf 13557547082) (lf 6241820701) (lf 6241820701)) (lf 3522875)) (node (node (lf 10256777044239291965446) (lf 1035930181090885686) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11953940559313576148996) (lf 138003609010270) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 57731139018789) (lf 3252619)) (node (node (lf 15101075617) (lf 8265123235300205346880) (lf 15101075617) (lf 15101075617)) (node (lf 8560262142083443769540) (lf 8559982887014198624278) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 679987) (lf 12886040640)) (node (node (lf 1417261) (lf 15436791894) (lf 1417261) (lf 1417261)) (node (lf 52232775721031) (lf 108862389141536) (lf 52232775721031) (lf 52232775721031)) (lf 3252619) (lf 11543085084))) (node (node (node (lf 80999653353768227677749252) (lf 126458870366248) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4362575917) (lf 1130514567882424352) (lf 4362575917) (lf 4362575917)) (node (lf 122610245099727) (lf 127556905664586) (lf 122610245099727) (lf 122610245099727)) (lf 3293511)) (node (node (lf 50029725442067) (lf 1035947773277192246) (lf 50029725442067) (lf 50029725442067)) (node (lf 118211393151171) (lf 91268592222216) (lf 118211393151171) (lf 118211393151171)) (lf 135805324288199) (lf 3539325)) (node (node (lf 8338730055520019054755) (lf 13422461000) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906513099) (lf 114359276273686) (lf 15906513099) (lf 15906513099)) (lf 2023543) (lf 123154362794068)) (node (node (lf 1062946280693907596) (lf 136354475212896) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 9076798002144061571270) (lf 91270471270436) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3244301) (lf 981894675969933340)))) (node (node (node (node (lf 286739) (lf 1117012562409111580) (lf 286739) (lf 286739)) (node (lf 864788446912544912) (lf 1130525561388253192) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272279) (lf 8191327237512327004198) (lf 15101272279) (lf 15101272279)) (lf 3391773)) (node (node (lf 1695903) (lf 8412580083304722071596) (lf 1695903) (lf 1695903)) (node (lf 175926222913568) (lf 1130512369530224682) (lf 175926222913568) (lf 175926222913568)) (node (lf 123710025179345) (lf 7969930296323065118788) (lf 123710025179345) (lf 123710025179345)) (lf 3277145)) (node (node (lf 2214846491) (lf 126456320131130) (lf 2214846491) (lf 2214846491)) (node (lf 57729796874309) (lf 8560181037701221892104) (lf 57729796874309) (lf 57729796874309)) (lf 128108608659657) (lf 229387)) (node (node (lf 1035927981061849222) (lf 136352864600136) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893198023) (lf 91269800181786) (lf 13893198023) (lf 13893198023)) (lf 141303956185305) (lf 126458870685792))) (node (node (node (lf 73735) (lf 12482723880) (lf 73735) (lf 73735)) (node (lf 65424633159703) (lf 1130493676490096662) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245001371) (lf 127555160834096) (lf 122610245001371) (lf 122610245001371)) (lf 3162411)) (node (node (lf 11879456909) (lf 11543412780) (lf 11879456909) (lf 11879456909)) (node (lf 13624713411) (lf 16845946950) (lf 13624713411) (lf 13624713411)) (node (lf 9445746396616225063072) (lf 8560289168072744091736) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3457381)) (node (node (lf 8191210140627843104918) (lf 8265042170506912530496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 114912455614601) (lf 114358605185036) (lf 114912455614601) (lf 114912455614601)) (lf 893009) (lf 900819990092513334)) (node (node (lf 10994520700901422022666) (lf 16643981396) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 6107619411) (lf 7969930273233320935450) (lf 6107619411) (lf 6107619411)) (lf 2105565) (lf 105557411561500))) (node (node (node (lf 13490069641) (lf 136347495596072) (lf 13490069641) (lf 13490069641)) (node (lf 1414163272302936090) (lf 1130514567479771162) (lf 1414163272302936090) (lf 1414163272302936090)) (node (lf 1826911) (lf 15570813032) (lf 1826911) (lf 1826911)) (lf 3408193)) (node (node (lf 14429905047) (lf 7896107283534492270646) (lf 14429905047) (lf 14429905047)) (node (lf 15369543875) (lf 1130531063107223622) (lf 15369543875) (lf 15369543875)) (lf 128108474425541) (lf 3449251)) (node (node (lf 2885984291) (lf 9150566950839874437184) (lf 2885984291) (lf 2885984291)) (node (lf 8560262142083443769480) (lf 7969714098252183502870) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 2023635) (lf 981894679258415176)) (node (node (lf 33538393350157) (lf 1035951074228043866) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232641372183) (lf 127554087092256) (lf 52232641372183) (lf 52232641372183)) (lf 3482023) (lf 900822184887795740))) (node (node (node (lf 11611021453) (lf 15301640232) (lf 11611021453) (lf 11611021453)) (node (lf 106115691405495) (lf 1130500274499485732) (lf 106115691405495) (lf 106115691405495)) (node (lf 1008928926708908190) (lf 122060286967896) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195211)) (node (node (lf 85231410240267290920763402) (lf 125356540198966) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 8486430125394151096454) (lf 8560081958509419560968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 135805189808295) (lf 3441023)) (node (node (lf 10773348921001831055364) (lf 117661166649416) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624713357) (lf 891817189890899990) (lf 13624713357) (lf 13624713357)) (lf 974935) (lf 1138772)) (node (node (lf 11879702695) (lf 16644882552) (lf 11879702695) (lf 11879702695)) (node (lf 9076798002144061472918) (lf 108862657576996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3211535) (lf 13422362652)))) (node (node (node (node (lf 1335431) (lf 15301640220) (lf 1335431) (lf 1335431)) (node (lf 105564995944592) (lf 1130493675819008012) (lf 105564995944592) (lf 105564995944592)) (node (lf 136904298930377) (lf 108863060230186) (lf 136904298930377) (lf 136904298930377)) (lf 3211553)) (node (node (lf 1140957193) (lf 7896107278036934131756) (lf 1140957193) (lf 1140957193)) (node (lf 141300197630113) (lf 11812118576) (lf 141300197630113) (lf 141300197630113)) (node (lf 123710025113761) (lf 8560262135479863541828) (lf 123710025113761) (lf 123710025113761)) (lf 3490139)) (node (node (lf 6375596059) (lf 117660227125306) (lf 6375596059) (lf 6375596059)) (node (lf 57729259970569) (lf 8560289124092278980616) (lf 57729259970569) (lf 57729259970569)) (lf 128108541542600) (lf 117656804573224)) (node (node (lf 22542605918217) (lf 1008926169741606996) (lf 22542605918217) (lf 22542605918217)) (node (lf 1712209) (lf 12751945754) (lf 1712209) (lf 1712209)) (lf 136905708339416) (lf 1117015861950873696))) (node (node (node (lf 1122439) (lf 12885426216) (lf 1122439) (lf 1122439)) (node (lf 105015642841239) (lf 138001461198870) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224362949183415074970) (lf 7969885249331675054128) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3391789)) (node (node (lf 14026940553) (lf 117659287601196) (lf 14026940553) (lf 14026940553)) (node (lf 14161600707) (lf 16846094424) (lf 14161600707) (lf 14161600707)) (lf 15369789603) (lf 3408241)) (node (node (lf 10625612834976808796176) (lf 9150485886046581620800) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 128107132035269) (lf 7305793435686459179020) (lf 128107132035269) (lf 128107132035269)) (lf 663601) (lf 12483387450)) (node (node (lf 102816082665643) (lf 119861129461846) (lf 102816082665643) (lf 102816082665643)) (node (lf 119861130453186) (lf 7674593220167616217120) (lf 119861130453186) (lf 119861130453186)) (lf 17249018081) (lf 15435366428))) (node (node (node (lf 221195) (lf 126458199195688) (lf 221195) (lf 221195)) (node (lf 102816351084699) (lf 1130493677161185312) (lf 102816351084699) (lf 102816351084699)) (node (lf 6376087639) (lf 122058944790596) (lf 6376087639) (lf 6376087639)) (lf 3522881)) (node (node (lf 1777815) (lf 1035937877672394806) (lf 1777815) (lf 1777815)) (node (lf 12027664485213765386246) (lf 1130525566220091472) (lf 12027664485213765386246) (lf 12027664485213765386246)) (lf 128108474179749) (lf 3187075)) (node (node (lf 11476967587) (lf 125357211287616) (lf 11476967587) (lf 11476967587)) (node (lf 1486237360089219082) (lf 8560054944608236683286) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 2056371) (lf 126457260073032)) (node (node (lf 90673421238059478307602444) (lf 125358956118106) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 122610110881943) (lf 7305793446681575456800) (lf 122610110881943) (lf 122610110881943)) (lf 3178761) (lf 12482723868))) (node (node (node (lf 1187979) (lf 16643981352) (lf 1187979) (lf 1187979)) (node (lf 106115691372703) (lf 1130500274633703462) (lf 106115691372703) (lf 106115691372703)) (node (lf 53332690051105) (lf 972886383914582086) (lf 53332690051105) (lf 53332690051105)) (lf 3211601)) (node (node (lf 119857371897994) (lf 8043645209526441345082) (lf 119857371897994) (lf 119857371897994)) (node (lf 1646665) (lf 111059801817096) (lf 1646665) (lf 1646665)) (lf 9076843046387410583718) (lf 1138695)) (node (node (lf 15369347237) (lf 1035947774485151816) (lf 15369347237) (lf 15369347237)) (node (lf 14832771213) (lf 1044939577221775382) (lf 14832771213) (lf 14832771213)) (lf 16712130775) (lf 1008923973335646294)) (node (node (lf 12819226791) (lf 1130491476527284232) (lf 12819226791) (lf 12819226791)) (node (lf 48934106603593) (lf 7969930278730879074340) (lf 48934106603593) (lf 48934106603593)) (lf 3326223) (lf 123151745450012))))) (node (node (node (node (node (lf 90117) (lf 126458199195676) (lf 90117) (lf 90117)) (node (lf 4362477613) (lf 9127763976) (lf 4362477613) (lf 4362477613)) (node (lf 53332287332425) (lf 108862791794726) (lf 53332287332425) (lf 53332287332425)) (lf 3293463)) (node (node (lf 1302667) (lf 837764094328520748) (lf 1302667) (lf 1302667)) (node (lf 864796144299262110) (lf 1130512369261789222) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 12986944728738600517712) (lf 999917877283504216) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3391829)) (node (node (lf 33537319477261) (lf 8265042167208377647162) (lf 33537319477261) (lf 33537319477261)) (node (lf 48933703852103) (lf 7305793433487435923464) (lf 48933703852103) (lf 48933703852103)) (lf 7047258185) (lf 105557411463179)) (node (node (lf 1324080283297005574) (lf 123158724870216) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1062963874826322060) (lf 7969885235038023893014) (lf 1062963874826322060) (lf 1062963874826322060)) (lf 2039929) (lf 14362435670))) (node (node (node (lf 106663500660870) (lf 94563637493800) (lf 106663500660870) (lf 106663500660870)) (node (lf 12550856883) (lf 1130511268005314572) (lf 12550856883) (lf 12550856883)) (node (lf 1794139) (lf 8560226092389193351210) (lf 1794139) (lf 1794139)) (lf 3195173)) (node (node (lf 3288473609) (lf 109962706092076) (lf 3288473609) (lf 3288473609)) (node (lf 1597507) (lf 1130517867491098672) (lf 1597507) (lf 1597507)) (node (lf 123709622460577) (lf 8191327255104513048646) (lf 123709622460577) (lf 123709622460577)) (lf 3318163)) (node (node (lf 14966595743) (lf 123157785346106) (lf 14966595743) (lf 14966595743)) (node (lf 99135754527527676485877828) (lf 8191075021639542636556) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 893029) (lf 900814492534374444)) (node (node (lf 26940786647049) (lf 1026943867054456916) (lf 26940786647049) (lf 26940786647049)) (node (lf 15101206729) (lf 118757591285786) (lf 15101206729) (lf 15101206729)) (lf 892989) (lf 1884299))) (node (node (node (lf 40134925950981) (lf 1117002666804314152) (lf 40134925950981) (lf 40134925950981)) (node (lf 1107989974220161190) (lf 1130525562327777302) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6241869853) (lf 8560262124484747264048) (lf 6241869853) (lf 6241869853)) (lf 3522871)) (node (node (lf 1237015) (lf 125355869110316) (lf 1237015) (lf 1237015)) (node (lf 1613893) (lf 138002266832970) (lf 1613893) (lf 1613893)) (lf 57731139264581) (lf 3359091)) (node (node (lf 15100813471) (lf 8265105220901695832128) (lf 15100813471) (lf 15100813471)) (node (lf 128107668971721) (lf 8560262104693537964044) (lf 128107668971721) (lf 128107668971721)) (lf 974931) (lf 1008911878707740736)) (node (node (lf 837765199746654346) (lf 9150593984532266614870) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 12544308438262711230532) (lf 8191147090228696973344) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3187075) (lf 981879282806915100))) (node (node (node (lf 1400971) (lf 14630469672) (lf 1400971) (lf 1400971)) (node (lf 4362575931) (lf 138001461280800) (lf 4362575931) (lf 4362575931)) (node (lf 123710025195679) (lf 122059079008326) (lf 123710025195679) (lf 123710025195679)) (lf 3211591)) (node (node (lf 118757994446984) (lf 12214501430) (lf 118757994446984) (lf 118757994446984)) (node (lf 127007083520195) (lf 84671522357256) (lf 127007083520195) (lf 127007083520195)) (lf 1062977070777794724) (lf 3441021)) (node (node (lf 15235080355) (lf 1008916274136907848) (lf 15235080355) (lf 15235080355)) (node (lf 981897982089117834) (lf 12751912982) (lf 981897982089117834) (lf 981897982089117834)) (lf 991349) (lf 1117002668079775816)) (node (node (lf 97318390243469) (lf 9150612004428334268512) (lf 97318390243469) (lf 97318390243469)) (node (lf 135804653068487) (lf 7969930276531855818784) (lf 135804653068487) (lf 135804653068487)) (lf 3326217) (lf 12885426204)))) (node (node (node (node (lf 286727) (lf 1026940568519524380) (lf 286727) (lf 286727)) (node (lf 11215908654132547092496) (lf 1130514566271811592) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 12691900407449987498056) (lf 122056931524646) (lf 12691900407449987498056) (lf 12691900407449987498056)) (lf 3244315)) (node (node (lf 1433735) (lf 7379562415175108132908) (lf 1433735) (lf 1433735)) (node (lf 175926223011888) (lf 1130500274902138922) (lf 175926223011888) (lf 175926223011888)) (node (lf 123710025212121) (lf 8191246189211708604484) (lf 123710025212121) (lf 123710025212121)) (lf 3539285)) (node (node (lf 10478164998020038606860) (lf 9150485882748046737466) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 48933166964745) (lf 7674737322161552801800) (lf 48933166964745) (lf 48933166964745)) (lf 8121032745) (lf 117656804573212)) (node (node (lf 127005875364007) (lf 9150611991234194735176) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027448523) (lf 855771900465643546) (lf 14027448523) (lf 14027448523)) (lf 1693419988130267224) (lf 14630871130))) (node (node (node (lf 2483134469) (lf 12214255656) (lf 2483134469) (lf 2483134469)) (node (lf 1458340) (lf 1130525561656688652) (lf 1458340) (lf 1458340)) (node (lf 122610379350171) (lf 114361021104176) (lf 122610379350171) (lf 122610379350171)) (lf 3309863)) (node (node (lf 5436219409) (lf 1008900880974118956) (lf 5436219409) (lf 5436219409)) (node (lf 5570617411) (lf 1556597) (lf 5570617411) (lf 5570617411)) (node (lf 9445746397716005191840) (lf 8560262138778398425162) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3514795)) (node (node (lf 12819095703) (lf 900825484228100160) (lf 12819095703) (lf 12819095703)) (node (lf 110514274869385) (lf 12751831052) (lf 110514274869385) (lf 110514274869385)) (lf 15906676909) (lf 1008900880973791243)) (node (node (lf 10920940892388331929608) (lf 1117018059967332436) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 1728595) (lf 7674728324857902694426) (lf 1728595) (lf 1728595)) (lf 2056429) (lf 16644137080))) (node (node (node (lf 79791760605864921497911300) (lf 125351037141032) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1531963) (lf 16845586458) (lf 1531963) (lf 1531963)) (node (lf 15101305051) (lf 13960200272) (lf 15101305051) (lf 15101305051)) (lf 3195197)) (node (node (lf 84023517546408279781031942) (lf 102266795671606) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11953940565910847266820) (lf 138004280098920) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 107598678076773038304280644) (lf 3375481)) (node (node (lf 1008911880453079184) (lf 8412697187890150195264) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7969930299079227113608) (lf 87970996813846) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13651122103079349665842) (lf 1116998269764829248)) (node (node (lf 26941055131661) (lf 1117019165787357270) (lf 26941055131661) (lf 26941055131661)) (node (lf 52232775720983) (lf 114359947362336) (lf 52232775720983) (lf 52232775720983)) (lf 3285391) (lf 900819985864507420))) (node (node (node (lf 9887580933094851559428) (lf 15033172008) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4362575901) (lf 1130517866417356832) (lf 4362575901) (lf 4362575901)) (node (lf 1008928926708973774) (lf 118761215164496) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3342663)) (node (node (lf 50031738724379) (lf 1035951071812124726) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023044291) (lf 8560054936911655288840) (lf 127008023044291) (lf 127008023044291)) (lf 135805324288167) (lf 3359103)) (node (node (lf 1351717) (lf 1117002666804412488) (lf 1351717) (lf 1351717)) (node (lf 14027415693) (lf 118757322850326) (lf 14027415693) (lf 14027415693)) (lf 991351) (lf 123154631229524)) (node (node (lf 1062944631225090188) (lf 15436906596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8191327264458147414166) (lf 93469494558756) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3260685) (lf 1008916274136809500)))) (node (node (node (node (lf 548883) (lf 126458870366236) (lf 548883) (lf 548883)) (node (lf 105564995961004) (lf 1130531058946473992) (lf 105564995961004) (lf 105564995961004)) (node (lf 136903762043081) (lf 8560262118987189125158) (lf 136903762043081) (lf 136903762043081)) (lf 3490077)) (node (node (lf 1695919) (lf 1035933478954729516) (lf 1695919) (lf 1695919)) (node (lf 1441187618913386528) (lf 1130514568553513002) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 141302345490649) (lf 8191291225207982391364) (lf 141302345490649) (lf 141302345490649)) (lf 3342681)) (node (node (lf 2214846487) (lf 12482936890) (lf 2214846487) (lf 2214846487)) (node (lf 44535120437257) (lf 7969930263337716285448) (lf 44535120437257) (lf 44535120437257)) (lf 136904835915977) (lf 1138716)) (node (node (lf 1035927981531652230) (lf 1008923970718318676) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14966972619) (lf 7305676349792728727578) (lf 14966972619) (lf 14966972619)) (lf 1153058410315186392) (lf 15033491552))) (node (node (node (lf 188423) (lf 963875879145439272) (lf 188423) (lf 188423)) (node (lf 1396180759362289702) (lf 1130496975025029142) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 9224371956933029675210) (lf 7305793455477668479024) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3195179)) (node (node (lf 14026940557) (lf 1116987273641623596) (lf 14026940557) (lf 14026940557)) (node (lf 14161584323) (lf 16845979722) (lf 14161584323) (lf 14161584323)) (lf 1859683) (lf 3506533)) (node (node (lf 1318945) (lf 8412616123096857378880) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 118756651761676) (lf 128107668906183) (lf 128107668906183)) (lf 892977) (lf 963870384875814966)) (node (node (lf 1342096881098178570) (lf 8265123247394833252438) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 14698602707) (lf 8191291202118238208026) (lf 14698602707) (lf 14698602707)) (lf 1941725) (lf 5637472284))) (node (node (node (lf 109960827576454) (lf 981902372551442472) (lf 109960827576454) (lf 109960827576454)) (node (lf 105015911276715) (lf 1130517866014703642) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690034775) (lf 108864805060676) (lf 53332690034775) (lf 53332690034775)) (lf 3440961)) (node (node (lf 963870386419851398) (lf 8043681236124437119030) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 15369576645) (lf 1130517869235929162) (lf 15369576645) (lf 15369576645)) (lf 128108474425509) (lf 3473785)) (node (node (lf 2886000675) (lf 1035951072483213376) (lf 2886000675) (lf 2886000675)) (node (lf 1486237360089219082) (lf 8191075027137100775446) (lf 1486237360089219082) (lf 1486237360089219082)) (lf 2023603) (lf 1008916276754251848)) (node (node (lf 90673421184014633310388236) (lf 123159932829786) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 103367511432038939215151174) (lf 936853186835775520) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3514795) (lf 102260219002908))) (node (node (node (lf 94567664820362) (lf 1117018059967332392) (lf 94567664820362) (lf 94567664820362)) (node (lf 106115691405487) (lf 16845668388) (lf 106115691405487) (lf 106115691405487)) (node (lf 1008928926440472734) (lf 127557845188696) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3244363)) (node (node (lf 85232590831888008332066826) (lf 15436529718) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8486466154191170060422) (lf 12751798280) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1108013067185963206) (lf 3506559)) (node (node (lf 11611185315) (lf 9150548940839411433544) (lf 11611185315) (lf 11611185315)) (node (lf 14832771269) (lf 936853186164686870) (lf 14832771269) (lf 14832771269)) (lf 974903) (lf 136348502523988)) (node (node (lf 12819243183) (lf 1130480481410842632) (lf 12819243183) (lf 12819243183)) (node (lf 9076798001593970114710) (lf 114360215797796) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244303) (lf 1117002666804314140)))) (node (node (node (node (lf 1597575) (lf 1884188) (lf 1597575) (lf 1597575)) (node (lf 3959873587) (lf 1130494775330652172) (lf 3959873587) (lf 3959873587)) (node (lf 15101272265) (lf 118758665027626) (lf 15101272265) (lf 15101272265)) (lf 3244321)) (node (node (lf 2214731789) (lf 8043681230626878980140) (lf 2214731789) (lf 2214731789)) (node (lf 106115624206496) (lf 16845766704) (lf 106115624206496) (lf 106115624206496)) (node (lf 141302345490593) (lf 7674755370644922777670) (lf 141302345490593) (lf 141302345490593)) (lf 3539291)) (node (node (lf 6375596055) (lf 1035947773545627706) (lf 6375596055) (lf 6375596055)) (node (lf 57730333810761) (lf 6493929530858903093260) (lf 57730333810761) (lf 57730333810761)) (lf 1117020816129425608) (lf 123154362794024)) (node (node (lf 57727112241189) (lf 1026940568519524436) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510223433) (lf 107762474844186) (lf 6510223433) (lf 6510223433)) (lf 140754200363224) (lf 1117015862219309152))) (node (node (node (lf 1237127) (lf 109956800512040) (lf 1237127) (lf 1237127)) (node (lf 105015642742935) (lf 1130511268676403222) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224371956382669815962) (lf 8191246178216592326704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3457325)) (node (node (lf 11879587985) (lf 119858310889516) (lf 11879587985) (lf 11879587985)) (node (lf 15235342531) (lf 16846143582) (lf 15235342531) (lf 15235342531)) (lf 15504007363) (lf 3441009)) (node (node (lf 10625756950164884652048) (lf 963875879145603136) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 114912455598217) (lf 7969876222341210996748) (lf 114912455598217) (lf 114912455598217)) (lf 7315529777) (lf 900825487650652224)) (node (node (lf 102815948431523) (lf 9150566962934502342742) (lf 102815948431523) (lf 102815948431523)) (node (lf 102762974726248130400632900) (lf 96767761055776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17249018049) (lf 327708))) (node (node (node (lf 352267) (lf 14362001448) (lf 352267) (lf 352267)) (node (lf 1126004372998078634) (lf 1130494776672829472) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087583) (lf 127556503011396) (lf 6376087583) (lf 6376087583)) (lf 3547567)) (node (node (lf 14563942551) (lf 109963377180726) (lf 14563942551) (lf 14563942551)) (node (lf 1468213065706651654) (lf 76974940848136) (lf 1468213065706651654) (lf 1468213065706651654)) (lf 1062977070778040516) (lf 3219847)) (node (node (lf 12013838499) (lf 15436611648) (lf 12013838499) (lf 12013838499)) (node (lf 13893198019) (lf 96767089967126) (lf 13893198019) (lf 13893198019)) (lf 1859795) (lf 126457260105800)) (node (node (lf 97318390292645) (lf 9150612001129799385178) (lf 97318390292645) (lf 97318390292645)) (node (lf 135804250415303) (lf 7674728328156437577760) (lf 135804250415303) (lf 135804250415303)) (lf 3211529) (lf 900825483422728220))) (node (node (node (lf 1187975) (lf 819749695819005996) (lf 1187975) (lf 1187975)) (node (lf 105015911309487) (lf 11141029926) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018385) (lf 999907981678854214) (lf 53332690018385) (lf 53332690018385)) (lf 3244369)) (node (node (lf 119859250946186) (lf 1035933479894253626) (lf 119859250946186) (lf 119859250946186)) (node (lf 44535120453701) (lf 114358336749576) (lf 44535120453701) (lf 44535120453701)) (lf 1108013067185733798) (lf 2684583947)) (node (node (lf 125355869642914) (lf 119860189937736) (lf 125355869642914) (lf 125355869642914)) (node (lf 15906513037) (lf 7305793441184017317910) (lf 15906513037) (lf 15906513037)) (lf 16712130743) (lf 1008923970718318603)) (node (node (lf 855780697969082534) (lf 1130493675550572552) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 66526426882133) (lf 93469628776486) (lf 66526426882133) (lf 66526426882133)) (lf 3162391) (lf 125351037141020))))) (node (node (node (node (node (lf 155653) (lf 14362001436) (lf 155653) (lf 155653)) (node (lf 4362477609) (lf 16845438984) (lf 4362477609) (lf 4362477609)) (node (lf 66526963769429) (lf 111061815083046) (lf 66526963769429) (lf 66526963769429)) (lf 3326231)) (node (node (lf 1433739) (lf 8043618180232095678508) (lf 1433739) (lf 1433739)) (node (lf 864796144030826654) (lf 1130514568285077542) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 12986944728738600517664) (lf 1044953873557291096) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3424597)) (node (node (lf 51129505521677) (lf 8412616119798322495546) (lf 51129505521677) (lf 51129505521677)) (node (lf 57729796874311) (lf 7674728314962298044424) (lf 57729796874311) (lf 57729796874311)) (lf 7047258153) (lf 109960223064092)) (node (node (lf 1324087979945549830) (lf 9150593976835685220424) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1062970472298791052) (lf 7969930271034297679894) (lf 1062970472298791052) (lf 1062970472298791052)) (lf 13872496543863466164312) (lf 1117010364392734806))) (node (node (node (lf 872488965) (lf 981879282806915112) (lf 872488965) (lf 872488965)) (node (lf 12282388643) (lf 1130512367516958732) (lf 12282388643) (lf 12282388643)) (node (lf 52232909840411) (lf 12752126000) (lf 52232909840411) (lf 52232909840411)) (lf 3162407)) (node (node (lf 5435957257) (lf 9150485875051465343020) (lf 5435957257) (lf 5435957257)) (node (lf 4765294659) (lf 1130525564072607792) (lf 4765294659) (lf 4765294659)) (node (lf 141302345375905) (lf 8560262136579375169606) (lf 141302345375905) (lf 141302345375905)) (lf 3408225)) (node (node (lf 10671579287) (lf 15436562490) (lf 10671579287) (lf 10671579287)) (node (lf 114912455614661) (lf 91268860657676) (lf 114912455614661) (lf 114912455614661)) (lf 892973) (lf 900814492802809900)) (node (node (lf 57727112224777) (lf 15033172052) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027399313) (lf 122056126218266) (lf 14027399313) (lf 14027399313)) (lf 761917) (lf 136354877988984))) (node (node (node (lf 40134926016521) (lf 117653516222504) (lf 40134926016521) (lf 40134926016521)) (node (lf 1107989974220161174) (lf 1130491477735243802) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 6510321749) (lf 13154893892) (lf 6510321749) (lf 6510321749)) (lf 3359035)) (node (node (lf 10256632915856606773254) (lf 15436447788) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 55531042054213) (lf 138002669486160) (lf 55531042054213) (lf 55531042054213)) (lf 59930162520133) (lf 3391859)) (node (node (lf 12953329809) (lf 1035945574924992576) (lf 12953329809) (lf 12953329809)) (node (lf 128107132035209) (lf 855768601662275606) (lf 128107132035209) (lf 128107132035209)) (lf 974899) (lf 12886007872)) (node (node (lf 837764100167843978) (lf 125358687682646) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 1761367) (lf 12751994912) (lf 1761367) (lf 1761367)) (lf 3195139) (lf 1026915279751708700))) (node (node (node (lf 1663115) (lf 1117012562409111592) (lf 1663115) (lf 1663115)) (node (lf 4094124077) (lf 1130511269347491872) (lf 4094124077) (lf 4094124077)) (node (lf 123710025162959) (lf 127556637229126) (lf 123710025162959) (lf 123710025162959)) (lf 3227975)) (node (node (lf 1269787) (lf 1116992771199762486) (lf 1269787) (lf 1269787)) (node (lf 127007486189767) (lf 87970057289736) (lf 127007486189767) (lf 127007486189767)) (lf 128108608643271) (lf 3473789)) (node (node (lf 12013887651) (lf 1026930672914825288) (lf 12013887651) (lf 12013887651)) (node (lf 14027415749) (lf 107762206408726) (lf 14027415749) (lf 14027415749)) (lf 958565) (lf 117656804573268)) (node (node (lf 130304007577765) (lf 15436873824) (lf 130304007577765) (lf 130304007577765)) (node (lf 122609976533143) (lf 8191291205416773091360) (lf 122609976533143) (lf 122609976533143)) (lf 3178765) (lf 109956800512028)))) (node (node (node (node (lf 155659) (lf 126458467663900) (lf 155659) (lf 155659)) (node (lf 106114751783085) (lf 1130517864806744072) (lf 106114751783085) (lf 106114751783085)) (node (lf 123709622509769) (lf 127554489745446) (lf 123709622509769) (lf 123709622509769)) (lf 3277083)) (node (node (lf 1695879) (lf 864785692092792876) (lf 1695879) (lf 1695879)) (node (lf 175926223011872) (lf 16845717546) (lf 175926223011872) (lf 175926223011872)) (node (lf 123710025212113) (lf 8560181070686570725444) (lf 123710025212113) (lf 123710025212113)) (lf 3359063)) (node (node (lf 10478164998020239958028) (lf 963872580610719802) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 57729259986953) (lf 7969885227341442498568) (lf 57729259986953) (lf 57729259986953)) (lf 7047028777) (lf 117657073008668)) (node (node (lf 819750800901554310) (lf 15436677192) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14027448519) (lf 7674566195271317061658) (lf 14027448519) (lf 14027448519)) (lf 141303956299993) (lf 1117012563415990362))) (node (node (node (lf 4630618117) (lf 1008908577555300392) (lf 4630618117) (lf 4630618117)) (node (lf 1499191) (lf 1130488178931875862) (lf 1499191) (lf 1499191)) (node (lf 122610245066955) (lf 118759067680816) (lf 122610245066955) (lf 122610245066955)) (lf 3424553)) (node (node (lf 9731940489) (lf 1026915279752036396) (lf 9731940489) (lf 9731940489)) (node (lf 6644359235) (lf 2056382) (lf 6644359235) (lf 6644359235)) (node (lf 9445746397716005126304) (lf 8191327260602071187536) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3539297)) (node (node (lf 14966579351) (lf 7896107289032050409536) (lf 14966579351) (lf 14966579351)) (node (lf 119311039013063) (lf 107761535320076) (lf 119311039013063) (lf 119311039013063)) (lf 1941677) (lf 11543085067)) (node (node (lf 10920940892388331913224) (lf 1884244) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 5839167571) (lf 7674737332057157451802) (lf 5839167571) (lf 5839167571)) (lf 2056413) (lf 94560953106460))) (node (node (node (lf 9740205152082650513412) (lf 15435726888) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1414163272303001642) (lf 138001461231642) (lf 1414163272303001642) (lf 1414163272303001642)) (node (lf 1810651) (lf 14497071192) (lf 1810651) (lf 1810651)) (lf 3350935)) (node (node (lf 12282224791) (lf 105565330604086) (lf 12282224791) (lf 12282224791)) (node (lf 13490495683) (lf 1130517868967493702) (lf 13490495683) (lf 13490495683)) (lf 107598678076773038304280612) (lf 3408249)) (node (node (lf 1335331) (lf 1035947773948280896) (lf 1335331) (lf 1335331)) (node (lf 8560226109437932765320) (lf 855771900197208086) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 2056439) (lf 109960223162440)) (node (node (lf 24741897609229) (lf 136353804124246) (lf 24741897609229) (lf 24741897609229)) (node (lf 65426915254343) (lf 118757993938976) (lf 65426915254343) (lf 65426915254343)) (lf 3318163) (lf 12214255644))) (node (node (node (lf 9887652990688889487364) (lf 1117015860944044072) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 4094009373) (lf 1130525562998865952) (lf 4094009373) (lf 4094009373)) (node (lf 8265145767599913156766) (lf 122059750096976) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3408201)) (node (node (lf 50031738740763) (lf 123157516910646) (lf 50031738740763) (lf 50031738740763)) (node (lf 127008023109831) (lf 96766150443016) (lf 127008023109831) (lf 127008023109831)) (lf 128108608413863) (lf 3383707)) (node (node (lf 55528357437477) (lf 8043744296414825070664) (lf 55528357437477) (lf 55528357437477)) (node (lf 14832722117) (lf 122055857782806) (lf 14832722117) (lf 14832722117)) (lf 8121147479) (lf 15436144724)) (node (node (lf 1062946280693858444) (lf 1117019166726881380) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571222) (lf 96768029491236) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3326221) (lf 1026930672914726940)))) (node (node (node (node (lf 548899) (lf 15033171996) (lf 548899) (lf 548899)) (node (lf 97318457409680) (lf 1130485979237498892) (lf 97318457409680) (lf 97318457409680)) (node (lf 14564384969) (lf 96768432144426) (lf 14564384969) (lf 14564384969)) (lf 3522845)) (node (node (lf 7600842271574581133446) (lf 105564659515436) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 106115691323553) (lf 1130517867088445482) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025179297) (lf 8560226106682844512324) (lf 123710025179297) (lf 123710025179297)) (lf 3359067)) (node (node (lf 6375612447) (lf 8265105217603160948794) (lf 6375612447) (lf 6375612447)) (node (lf 57730333745221) (lf 8560226073697495678984) (lf 57730333745221) (lf 57730333745221)) (lf 136904835899593) (lf 136348502523932)) (node (node (lf 8486322024707295297670) (lf 14362001492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966972615) (lf 7305703371390492999706) (lf 14966972615) (lf 14966972615)) (lf 140754200477928) (lf 15033171979))) (node (node (node (lf 319495) (lf 981890277923356712) (lf 319495) (lf 319495)) (node (lf 1396180759362289686) (lf 1130500273559961622) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 9224371956933029675162) (lf 7969876242132420296752) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3244331)) (node (node (lf 10805715081) (lf 8265105209906579554348) (lf 10805715081) (lf 10805715081)) (node (lf 15235326147) (lf 16846028880) (lf 15235326147) (lf 15235326147)) (lf 15504023779) (lf 3285391)) (node (node (lf 35736342749213) (lf 1035937878343483456) (lf 35736342749213) (lf 35736342749213)) (node (lf 128106595147913) (lf 122055186694156) (lf 128106595147913) (lf 128106595147913)) (lf 860241) (lf 12214951990)) (node (node (lf 1342104577746755594) (lf 8412697199984778100822) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 14430134467) (lf 8560262112390119358490) (lf 14430134467) (lf 14430134467)) (lf 140754267504860) (lf 117653515862044))) (node (node (node (lf 1138699) (lf 1008923970718318632) (lf 1138699) (lf 1138699)) (node (lf 105015911276699) (lf 1130522264061280282) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510338139) (lf 114362363281476) (lf 6510338139) (lf 6510338139)) (lf 3473729)) (node (node (lf 1319063) (lf 8265042165009354391606) (lf 1319063) (lf 1319063)) (node (lf 125357748953282) (lf 1130522267282505802) (lf 125357748953282) (lf 125357748953282)) (lf 130307766132933) (lf 3506553)) (node (node (lf 3422904355) (lf 123158187999296) (lf 3422904355) (lf 3422904355)) (node (lf 181424452288522) (lf 8560009908611962896406) (lf 181424452288522) (lf 181424452288522)) (lf 2056419) (lf 1008916277022687304)) (node (node (lf 90673421238059478307651596) (lf 9150593986731289870426) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 119311441748167) (lf 972881983854805024) (lf 119311441748167) (lf 119311441748167)) (lf 3547567) (lf 981886979388424220))) (node (node (node (lf 139275) (lf 1884200) (lf 139275) (lf 139275)) (node (lf 106115691405471) (lf 138001461313572) (lf 106115691405471) (lf 106115691405471)) (node (lf 1004422578034032798) (lf 127558247841886) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3342667)) (node (node (lf 120409073901723) (lf 136351656640566) (lf 120409073901723) (lf 120409073901723)) (node (lf 8486466157489772093574) (lf 107761266884616) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1108013067185963174) (lf 3539327)) (node (node (lf 125905692565667) (lf 8265123239698251857992) (lf 125905692565667) (lf 125905692565667)) (node (lf 15906513093) (lf 972881983183716374) (lf 15906513093) (lf 15906513093)) (lf 7986667575) (lf 981902375571374166)) (node (node (lf 11745452199) (lf 1130485978969063432) (lf 11745452199) (lf 11745452199)) (node (lf 1777753) (lf 122056797306916) (lf 1777753) (lf 1777753)) (lf 3260687) (lf 117653516222492)))) (node (node (node (node (lf 1335435) (lf 16643981340) (lf 1335435) (lf 1335435)) (node (lf 1499315) (lf 1130496974353940492) (lf 1499315) (lf 1499315)) (node (lf 16711950553) (lf 127554758180906) (lf 16711950553) (lf 16711950553)) (lf 3277089)) (node (node (lf 3288473613) (lf 8265042159511796252716) (lf 3288473613) (lf 3288473613)) (node (lf 140750441922736) (lf 138001461411888) (lf 140750441922736) (lf 140750441922736)) (node (lf 123709890961617) (lf 7969930297422576746566) (lf 123709890961617) (lf 123709890961617)) (lf 3162463)) (node (node (lf 10805829787) (lf 119859250413626) (lf 10805829787) (lf 10805829787)) (node (lf 48933703852041) (lf 7674521151578461880332) (lf 48933703852041) (lf 48933703852041)) (lf 136355080093896) (lf 1105960)) (node (node (lf 26940786663433) (lf 126458467663956) (lf 26940786663433) (lf 26940786663433)) (node (lf 1513262256791027728) (lf 108861986488346) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2056411) (lf 15301640203))) (node (node (node (lf 1368199) (lf 1026930672914726952) (lf 1368199) (lf 1368199)) (node (lf 135802505322663) (lf 1130512368188047382) (lf 135802505322663) (lf 135802505322663)) (node (lf 1810525) (lf 7969930285327948841008) (lf 1810525) (lf 1810525)) (lf 3178801)) (node (node (lf 14027071633) (lf 123156845821996) (lf 14027071633) (lf 14027071633)) (node (lf 14161633475) (lf 16846225512) (lf 14161633475) (lf 14161633475)) (lf 15504007331) (lf 3457393)) (node (node (lf 87046201075363972919820304) (lf 1008911876090396736) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128107668906181) (lf 7674737324360576057356) (lf 128107668906181) (lf 128107668906181)) (lf 7047094321) (lf 900825487919087680)) (node (node (lf 102816082649251) (lf 8412724221582542372950) (lf 102816082649251) (lf 102816082649251)) (node (lf 12544308438262711230546) (lf 7231916398394055458848) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 17248821441) (lf 837764092583575580))) (node (node (node (lf 614411) (lf 1117010363385823272) (lf 614411) (lf 614411)) (node (lf 1126004372998078618) (lf 1130496975696117792) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 12913153249393756520478) (lf 111063962566726) (lf 12913153249393756520478) (lf 12913153249393756520478)) (lf 3178821)) (node (node (lf 1319049) (lf 9150485880549023481910) (lf 1319049) (lf 1319049)) (node (lf 1468220762355195910) (lf 8559919828922833928200) (lf 1468220762355195910) (lf 1468220762355195910)) (lf 1062977070778040484) (lf 3375485)) (node (node (lf 15235063971) (lf 136352327729216) (lf 15235063971) (lf 15235063971)) (node (lf 14698537163) (lf 855780696290361366) (lf 14698537163) (lf 14698537163)) (lf 1859763) (lf 13422362635)) (node (node (lf 97318390292621) (lf 15436824666) (lf 97318390292621) (lf 97318390292621)) (node (lf 122609976631495) (lf 7969876233336327274528) (lf 122609976631495) (lf 122609976631495)) (lf 3227913) (lf 981890277923356700))) (node (node (node (lf 1302673) (lf 100067101294636) (lf 1302673) (lf 1302673)) (node (lf 105015911309471) (lf 16845684774) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018337) (lf 972891881472720976) (lf 53332690018337) (lf 53332690018337)) (lf 3260753)) (node (node (lf 981886983952621706) (lf 105565599039546) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 48933166964805) (lf 118756383326216) (lf 48933166964805) (lf 48933166964805)) (lf 1108012517094375590) (lf 94560953008139)) (node (node (lf 1368103) (lf 9150566955237920948296) (lf 1368103) (lf 1368103)) (node (lf 14832672909) (lf 7674728322658879438870) (lf 14832672909) (lf 14832672909)) (lf 16577781975) (lf 1008923973604081750)) (node (node (lf 1450033) (lf 1130494775062216712) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 96768163708966) (lf 53332287348809) (lf 53332287348809)) (lf 3211543) (lf 688156))))) (node (node (node (node (node (lf 286725) (lf 1117010363385823260) (lf 286725) (lf 286725)) (node (lf 3288670225) (lf 1130511267736879112) (lf 3288670225) (lf 3288670225)) (node (lf 66526426865737) (lf 114360350015526) (lf 66526426865737) (lf 66526426865737)) (lf 3162395)) (node (node (lf 1695883) (lf 1035930180419797036) (lf 1695883) (lf 1695883)) (node (lf 860289795624386718) (lf 1130517866820010022) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 12986944728738600452128) (lf 7674737355146901635140) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3473749)) (node (node (lf 10478020867438799962124) (lf 1035937877940830266) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 44535120453641) (lf 7969876220142187741192) (lf 44535120453641) (lf 44535120453641)) (lf 57731139051561) (lf 109960491499548)) (node (node (lf 1324087979878400006) (lf 1035953272043372616) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1062970471896088716) (lf 8191291199919214952470) (lf 1062970471896088716) (lf 1062970471896088716)) (lf 1693419988264583272) (lf 1008926172358901850))) (node (node (node (lf 2483101701) (lf 126455380279336) (lf 2483101701) (lf 2483101701)) (node (lf 12550824099) (lf 1130514566540247052) (lf 12550824099) (lf 12550824099)) (node (lf 12765570287955625000986) (lf 107763951239216) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3211559)) (node (node (lf 3288604689) (lf 963864884029325356) (lf 3288604689) (lf 3288604689)) (node (lf 5033730115) (lf 1044931878425788464) (lf 5033730115) (lf 5033730115)) (node (lf 9445746397716005191888) (lf 8560289158177139441734) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3440993)) (node (node (lf 12819095707) (lf 1117019163908309050) (lf 12819095707) (lf 12819095707)) (node (lf 119310502125765) (lf 93467883945996) (lf 119310502125765) (lf 119310502125765)) (lf 7315693613) (lf 963864884028997643)) (node (node (lf 57727649128457) (lf 1117015860944044116) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085524113) (lf 127553684439066) (lf 123709085524113) (lf 123709085524113)) (lf 1711431637323710524) (lf 16643981319))) (node (node (node (lf 9740061023700435124228) (lf 119852807913512) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1107986125593821334) (lf 1130496975293464602) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 6510321693) (lf 13289111622) (lf 6510321693) (lf 6510321693)) (lf 3391803)) (node (node (lf 10256777031044682629126) (lf 136350985551916) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11953868501719538221060) (lf 138003206357080) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 59930430971973) (lf 3506547)) (node (node (lf 15100813457) (lf 117660629778496) (lf 15100813457) (lf 15100813457)) (node (lf 128107668906121) (lf 7674539171474529533974) (lf 128107668906121) (lf 128107668906121)) (lf 811091) (lf 12885426187)) (node (node (lf 837765199679471754) (lf 9150611998930776129622) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48934106587207) (lf 107762877497376) (lf 48934106587207) (lf 48934106587207)) (lf 3219847) (lf 126455380279324))) (node (node (node (lf 1155085) (lf 1026943867054456872) (lf 1155085) (lf 1155085)) (node (lf 4094124061) (lf 1130512368859136032) (lf 4094124061) (lf 4094124061)) (node (lf 123710025162911) (lf 114362765934666) (lf 123710025162911) (lf 123710025162911)) (lf 3260743)) (node (node (lf 32437539397651) (lf 8412697182392592056374) (lf 32437539397651) (lf 32437539397651)) (node (lf 127008023060679) (lf 90169080578056) (lf 127008023060679) (lf 127008023060679)) (lf 128108608643239) (lf 3506557)) (node (node (lf 15235113123) (lf 126457259655240) (lf 15235113123) (lf 15235113123)) (node (lf 14832771275) (lf 108861718052886) (lf 14832771275) (lf 14832771275)) (lf 958549) (lf 117657073008724)) (node (node (lf 1062946280693907620) (lf 1117019166458445920) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 135804653068439) (lf 8560262115688654241824) (lf 135804653068439) (lf 135804653068439)) (lf 3195149) (lf 963880277192015900)))) (node (node (node (node (lf 548875) (lf 14630469660) (lf 548875) (lf 548875)) (node (lf 106114751766673) (lf 1130522262853320712) (lf 106114751766673) (lf 106114751766673)) (node (lf 136904298930391) (lf 7969930279830390702118) (lf 136904298930391) (lf 136904298930391)) (lf 3326235)) (node (node (lf 1433759) (lf 8043645201829859950636) (lf 1433759) (lf 1433759)) (node (lf 1441187618913386528) (lf 138001461362730) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 123710025212065) (lf 7969903274725300846660) (lf 123710025212065) (lf 123710025212065)) (lf 3178841)) (node (node (lf 1302559) (lf 1008908577555513402) (lf 1302559) (lf 1302559)) (node (lf 48933703852101) (lf 8191246156226359771144) (lf 48933703852101) (lf 48933703852101)) (lf 136904835916005) (lf 229383)) (node (node (lf 1035923583015338118) (lf 1117019164847833160) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14966989007) (lf 8191075029336124031002) (lf 14966989007) (lf 14966989007)) (lf 136905775456473) (lf 1026943869403299936))) (node (node (node (lf 1105927) (lf 126456319918120) (lf 1105927) (lf 1105927)) (node (lf 30239992635415) (lf 1130491477466808342) (lf 30239992635415) (lf 30239992635415)) (node (lf 122610245066907) (lf 122057602613296) (lf 122610245066907) (lf 122610245066907)) (lf 3457321)) (node (node (lf 10805715085) (lf 126455380607020) (lf 10805715085) (lf 10805715085)) (node (lf 13356277955) (lf 13154295876) (lf 13356277955) (lf 13356277955)) (node (lf 9445746397715736690848) (lf 8560262142076933308496) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3391845)) (node (node (lf 14966841503) (lf 8043681241621995257920) (lf 14966841503) (lf 14966841503)) (node (lf 128107132035271) (lf 108861046964236) (lf 128107132035271) (lf 128107132035271)) (lf 893033) (lf 11543863340)) (node (node (lf 1400875) (lf 136354877866068) (lf 1400875) (lf 1400875)) (node (lf 6107603027) (lf 7674755346455666966554) (lf 6107603027) (lf 6107603027)) (lf 2105581) (lf 102258474024988))) (node (node (node (lf 9740205152083120300038) (lf 688168) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1414163272303001626) (lf 1130512368456482842) (lf 1414163272303001626) (lf 1414163272303001626)) (node (lf 1843421) (lf 14899724382) (lf 1843421) (lf 1843421)) (lf 3375425)) (node (node (lf 14429708439) (lf 900819986669961270) (lf 14429708439) (lf 14429708439)) (node (lf 125907571876035) (lf 1130522267014070342) (lf 125907571876035) (lf 125907571876035)) (lf 107598678076773038304034852) (lf 3424633)) (node (node (lf 2617548835) (lf 119859653066816) (lf 2617548835) (lf 2617548835)) (node (lf 8560262138234951729288) (lf 7674566193072293806102) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 2023651) (lf 963880280480464968)) (node (node (lf 26941055082509) (lf 8412724223781565628506) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 122056528871456) (lf 48934106488855) (lf 48934106488855)) (lf 3449251) (lf 864793387331960860))) (node (node (node (lf 9887652997286160605194) (lf 126459138834472) (lf 9887652997286160605194) (lf 9887652997286160605194)) (node (lf 11658630518499585654812) (lf 1130494776941264932) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1008928926708973726) (lf 127557308317776) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3162443)) (node (node (lf 50031738707987) (lf 9150593966940080570422) (lf 50031738707987) (lf 50031738707987)) (node (lf 7896134315035445444742) (lf 7305703361494888349704) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 127008828350631) (lf 3408255)) (node (node (lf 10773096719422698307588) (lf 8265105225299742343240) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 15906463941) (lf 127553416003606) (lf 15906463941) (lf 15906463941)) (lf 8121147447) (lf 688139)) (node (node (lf 11879702699) (lf 136354743648356) (lf 11879702699) (lf 11879702699)) (node (lf 9076770979996205891734) (lf 12752027684) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3162383) (lf 126457259556892)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117015860944044060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 105564995960976) (lf 1130491476795719692) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711885015) (lf 12752076842) (lf 16711885015) (lf 16711885015)) (lf 3178785)) (node (node (lf 1187857) (lf 900814489111822380) (lf 1187857) (lf 1187857)) (node (lf 141300197744817) (lf 1130525563669954602) (lf 141300197744817) (lf 141300197744817)) (node (lf 141302345490641) (lf 8191327254005001420868) (lf 141302345490641) (lf 141302345490641)) (lf 3391835)) (node (node (lf 2080595991) (lf 1035945574522339386) (lf 2080595991) (lf 2080595991)) (node (lf 48933166948361) (lf 8560262102494514708488) (lf 48933166948361) (lf 48933166948361)) (lf 136355080093924) (lf 109960223064104)) (node (node (lf 26940786663461) (lf 1117010363385823316) (lf 26940786663461) (lf 26940786663461)) (node (lf 999913480378728646) (lf 7969786158045244817434) (lf 999913480378728646) (lf 999913480378728646)) (lf 140754200477912) (lf 15033524320))) (node (node (node (lf 581639) (lf 126456722620456) (lf 581639) (lf 581639)) (node (lf 105015642841255) (lf 16845553686) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029609626) (lf 7674737344151785357360) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3309867)) (node (node (lf 11879456905) (lf 1035945573582815276) (lf 11879456905) (lf 11879456905)) (node (lf 13624729795) (lf 14496473176) (lf 13624729795) (lf 13624729795)) (lf 15369789635) (lf 3375473)) (node (node (lf 53330676293661) (lf 109964048269376) (lf 53330676293661) (lf 53330676293661)) (node (lf 119311039013061) (lf 127552744914956) (lf 119311039013061) (lf 119311039013061)) (lf 860209) (lf 900822189384204346)) (node (node (lf 1342104577679573002) (lf 1035947775424675926) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 14698569923) (lf 91270202834976) (lf 14698569923) (lf 14698569923)) (lf 25636552798) (lf 125351036780572))) (node (node (node (lf 106507) (lf 1026938369496236072) (lf 106507) (lf 106507)) (node (lf 105015911211163) (lf 1130525562596212762) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338135) (lf 118760409858116) (lf 6510338135) (lf 6510338135)) (lf 3506497)) (node (node (lf 1237129) (lf 8412616117599299239990) (lf 1237129) (lf 1237129)) (node (lf 1630279) (lf 1130522267685158992) (lf 1630279) (lf 1630279)) (lf 130307766132901) (lf 3539321)) (node (node (lf 11208532131) (lf 9150593972437638709312) (lf 11208532131) (lf 11208532131)) (node (lf 181425458995210) (lf 91269531746326) (lf 181425458995210) (lf 181425458995210)) (lf 2056403) (lf 1026930675263766600)) (node (node (lf 90673421238057828838834188) (lf 1035953273251332186) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122610110881991) (lf 999903581619077152) (lf 122610110881991) (lf 122610110881991)) (lf 3383707) (lf 126456319918108))) (node (node (node (lf 1215988393138274310) (lf 136354877866024) (lf 1215988393138274310) (lf 1215988393138274310)) (node (lf 106115691372719) (lf 1130514568150859812) (lf 106115691372719) (lf 106115691372719)) (node (lf 1843297) (lf 936857586895552582) (lf 1843297) (lf 1843297)) (lf 3178833)) (node (node (lf 102265185853578) (lf 7379562422871689527354) (lf 102265185853578) (lf 102265185853578)) (node (lf 8486466157489704943750) (lf 108860778528776) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1044962122311188646) (lf 117656804573195)) (node (node (lf 15369281699) (lf 8412697192288196706376) (lf 15369281699) (lf 15369281699)) (node (lf 14027366541) (lf 999903580947988502) (lf 14027366541) (lf 14027366541)) (lf 16712130791) (lf 981902375839809622)) (node (node (lf 12819226795) (lf 1130488177992351752) (lf 12819226795) (lf 12819226795)) (node (lf 53332287348821) (lf 127554355527716) (lf 53332287348821) (lf 53332287348821)) (lf 3293455) (lf 119852807913500)))) (node (node (node (node (lf 1597579) (lf 864785690750451752) (lf 1597579) (lf 1597579)) (node (lf 1532083) (lf 16845471756) (lf 1532083) (lf 1532083)) (node (lf 16711885001) (lf 7305793452179133595690) (lf 16711885001) (lf 16711885001)) (lf 3326241)) (node (node (lf 5435957261) (lf 8412616112101741101100) (lf 5435957261) (lf 5435957261)) (node (lf 140750441922720) (lf 1130512369932877872) (lf 140750441922720) (lf 140750441922720)) (node (lf 123709890896033) (lf 8191291226307494019142) (lf 123709890896033) (lf 123709890896033)) (lf 3244383)) (node (node (lf 10805829783) (lf 9150566947541339553850) (lf 10805829783) (lf 10805829783)) (node (lf 57729796874249) (lf 8559964867118130970636) (lf 57729796874249) (lf 57729796874249)) (lf 136355080077512) (lf 327691)) (node (node (lf 57727649128487) (lf 14630469716) (lf 57727649128487) (lf 57727649128487)) (node (lf 14027448521) (lf 111061009776666) (lf 14027448521) (lf 14027448521)) (lf 2056379) (lf 15301959780))) (node (node (node (lf 1630343) (lf 126457259556904) (lf 1630343) (lf 1630343)) (node (lf 135802505322647) (lf 1130514567211335702) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510321755) (lf 8560226095687728234544) (lf 6510321755) (lf 6510321755)) (lf 3309873)) (node (node (lf 14027202705) (lf 9150593961442522431532) (lf 14027202705) (lf 14027202705)) (node (lf 15235375299) (lf 138001864179780) (lf 15235375299) (lf 15235375299)) (lf 1876069) (lf 3482023)) (node (node (lf 10625756967207516225552) (lf 12885590080) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 119310502109321) (lf 8191291194421656813580) (lf 119310502109321) (lf 119310502109321)) (lf 1657384043480219696) (lf 963875882433953856)) (node (node (lf 6862972516324592599178) (lf 1035951073959608406) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 12544308436063486623812) (lf 7305703374689027883040) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 141303889002688) (lf 864785690750451740))) (node (node (node (lf 1155211) (lf 1008926169741606952) (lf 1155211) (lf 1155211)) (node (lf 1126004372998013082) (lf 1130500274231050272) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123710025195735) (lf 114362497499206) (lf 123710025195735) (lf 123710025195735)) (lf 3195205)) (node (node (lf 1777825) (lf 1008906378532257846) (lf 1777825) (lf 1777825)) (node (lf 1468220762288046086) (lf 6493929528659879837704) (lf 1468220762288046086) (lf 1468220762288046086)) (lf 1044961022799544484) (lf 3391869)) (node (node (lf 11476983971) (lf 963880277192114248) (lf 11476983971) (lf 11476983971)) (node (lf 14698504387) (lf 7231916392896497319958) (lf 14698504387) (lf 14698504387)) (lf 1728691) (lf 13422911560)) (node (node (lf 95119232770189) (lf 136354072559706) (lf 95119232770189) (lf 95119232770189)) (node (lf 122609976631447) (lf 8191237162221244547104) (lf 122609976631447) (lf 122609976631447)) (lf 3260681) (lf 1026926274868150300))) (node (node (node (lf 1433745) (lf 7084387488397454164012) (lf 1433745) (lf 1433745)) (node (lf 864796144299327662) (lf 138001461329958) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 53332689952801) (lf 999913479236993104) (lf 53332689952801) (lf 53332689952801)) (lf 3342673)) (node (node (lf 18143888236557) (lf 900822185693216826) (lf 18143888236557) (lf 18143888236557)) (node (lf 57729259987013) (lf 122054918258696) (lf 57729259987013) (lf 57729259987013)) (lf 1908841) (lf 100064618266652)) (node (node (lf 30239321546787) (lf 8412724213885960978504) (lf 30239321546787) (lf 30239321546787)) (node (lf 1062970472298791108) (lf 7969876227838769135638) (lf 1062970472298791108) (lf 1062970472298791108)) (lf 16577781943) (lf 126458199597142)) (node (node (lf 35737416605737) (lf 1130496974085505032) (lf 35737416605737) (lf 35737416605737)) (node (lf 66526963769431) (lf 12752044070) (lf 66526963769431) (lf 66526963769431)) (lf 3227927) (lf 136347495596060))))))
set_option maxRecDepth 524288 in
private def p25995 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x67c5028abd1b22354603e80b51aa136466788d9099af335c4fb4dbf8182032a6dec0ad1b1d291603e808300e528be5228a2d022228ba6bbc1b300ee35dc3194a918b3a2a4c68f8a908b9300d403b85f30b9218a46ce4d8180c607dc2cf81c3038e07240a68d809b6336c46ddc02500d536e636486289b6f186c6dac6c90bb9032e01980770c7a032a322c6ed0c8936ce04882869b63167468f8a2506d62b326d7c0a7014627e2522c113022e29126d6c3cb137136ae2cf85590a9a048412382869b531b6c2f34cc98a96169c66486c28dd716dc2d38cc90dd5175e2eb86eb0b6d2b665668d8715b1369e36d86328b97172c3144d87872a361a318c11101fe01dc03586258bde1b642f245cd8b3e24922e1c6250c56170c2e685d90cd218c26d2c5f300ed368e29c8a948c6318c40254da180ee0b6c2f98d9f8d921992541c035006e2a0a6cec1530305366e2d4859f0ab2153412382a104fd361e2ce83e508e933de154842506b1002e0058d7b1ac62a340fc85a90b3e016c54d8d87054209fc141822d0476043c0938cf69b3303041724d879536002c6bd81f90b3e0484143822d0476361c50f4d97808e00140624d87946e00f46c38117018200cc04e81cb00b61cbc6cb809500ee17cc2e485ff019614e455a838f071a2aec1e88ab09b2f02f46c8c5391569361e1408a4a9a9f01941c58094801707e42d4859f0016043c095812702420a8413f822d1a9d361631e807685cb0b9403b4d838d9217fa6a7c05f1b06364c54d8cf7946e298452580330182029c0628d870c7b17fc2e5c6c90be50b962e585f4801707e46a78d8502ae017c6c1803d0b52167c1418287012a0a24150822d04760a046c781c91b26002c0c7863d14962a6c01e85550a9a33dc279838d05ca014c6c881a7157933de27680dd146e00cc0608cf7014601dc55885f30b9217fc065853907a22ad41c78aba99ef16742ab854d141236441c5838f19ee0fcc5088d9587a226e26c8c539141918fe2e6863e8c7b28dc08b8a4a801716740058a350c7a334c6c881170a7229026c8c53914a518f631e8a57023628b231ec1170232290a005c00b153518c600482da8017364c00580a30b3a03744fb8d91071633dc431400b8416358431e800b0066170c51986310365364e02c805b148d364605580a3141928d652481171469363e02f80729b1b1b642fd4d8b8066171a6c4c0471abf01dc6af85d89b0f28dc01980768c1b1ad43064d858ab208aa6a7c5a90b3e01f40578d4e9b07167c0af81c68b97172c30080c49b0300d42cf80771ac217cc14485c904fe18a411681809aff0a24116827e9afb045c0624d7b8b56167c0f481ed00c607dc6bcc159038d198636c86609aef1b6c2f84d758242167c0f98295050535ce30b813a9aa316a42cf8d509ae3357c30b4d6f8b52167c13f828703e60a826b6c5590a9a00ec01e82471ab9171e06080770bde17c42f985c30b8e172430b86090bfe04ec0798453018d35ae09382809ad3031402385fb0db217626b1c59f00c6358a6b3c5cd0c55359631580770b9a17da6b1c1f70385358610580770c7a357e36c85ee9abb167c044808b050d356e2cf8d5980fa355e03f82869aab00f40fc8d5382ae063235ec03d03f2055c0c745d18ba21af26a8c07f016e353e15082828503167c2ce80fd80c203f213fc281011e09fa321c091050517562ea86429a9b05840b185608ba7174c36a4d4b81a2091a6a4c56b0b6d173e36785cf0ca60a2a699c5a7090e34cc36f4d478af6165a6a2c57b1a59350e32b828c9a8316941464d3f81a20fba69ecd01004534ee0ac817a9a7315cc2db464f851a08d432786418dda190269bc09308e534d609782849a671b8435245898ac61622698c44d0b6934be2bc84171a5b16ec2cb46858da21a1234ac6ed0d291a36376868c9a5707d40e04d298906349e36786d10d4d34962b383f9075a0eea691c15b02b20982690c25d04c2018c0ac81f70381347e0328391056e0d8a68dcd1b16260c145864d1d8b72166a68dcd15162a0c245854d198b72147a130c59f04c1345e03e808108e1345618d83031621344e01f82f10afa0bba688c009000a000418183cf05b2031c687c6671a1b1ad43004d0b807e0e44684c2f11a0f139427485609a0b087c1154d03810e02340114d0182b605742b043eb8afa0fac01f839105e133fe01f839105dd33f60328a1107260d8a2c9c03f0b2615dc2bc82f699f716ec2cd4cf98aee166267bc42319a6335a34ec6d90d3933d6227838899e701ec044814a99e300e41a2805299df14b42da4ced871e0ea2675c08f029533a628f85190aee165c2d4856099cf00e405b805299cb00e41a0805299c70b641ce866119c31b6433b4cdf82e6008a1f8c3f10aa20faa66ec5a90b5a12c266dc4a5093e16d266cc497091a16d266bca0b084a2842237c38d007e0c9415782f088d711bc048846a99a30e346684cd5807202e419d805299a7048c24c838f08e1334619883a8999f0ed42af8ccb045533362d3828b0dbe1b843284ccb82ee008a664c6ed0db9331e0af81be998b158c2c384cd0d9a1abe37086ae998714b4660c44f0b6932fe2af8551024a049c1224cbd887e109a1d0c3a1074e025265dc6ed0dd532e62dc8cb7883a165a65ac55b0aa213ca659c5630ade1622126c21b04c609322c2c5630b09) (q (ReplayFast.packedGroup 6 0x296c6bc80431bca364c087803101de01dc087859d0bde17cc36c86c90c2e17fc2e58451025e17742fdc5fb14ba29622e5c5f30d9217fc2f786d90c2e29c46bc810f0062167c0988a610b9628ee09c8d7f1bfd172e5388091010616745218425147e0d8c2e582b1147529c66bc80431bca364c0878031018604ac2fd80770be21b6c3388a6519ee2b0a532cd79008637946c9810f006201dc04880830b3a0d8c2e582b1157d296e16b859d0a9a155c07580e7144604cc08f81210246293451c83f31b29288e511812f144604ac0218d791bca364c087803100ee17cc36485ff146e29641e88aba94471b146bc80431bca364c087803114c603fc03b8a210be237ac52286db14ea07243198a22946335e40218de51b2606d20d8ca33142a28c452281510361296601880c68b9717cc3648665054600c42e54a4d8bba2b240908a6c949736d433d4a23808637945478d791b2605440d946c58086002c55645fb8bf62b22318c0430c07379454746018bde01da039c36b1585010e039812b0c022b2436280730256180c021863114fe023c5258a23033a06645384a4b825636ea511c10f00620164315463180e604ac6bc8a4c808701cc0958d7900862932301cdd30d8a01cc08f810f0062016403b85ef0db21764021860314b61a8c52c46038d8a043c018805900ee010c2f786d90bca01cc0958059011e020c2cf8a8f038638240e486031441010e362810f0062016403b85f30d9218a433285f10db619c42f786d90bca01cc08f812b0122020c2ce8a4b1a3e0d8c1518d5f05620e641b58a650c62010c51280ff1b6118c602c8a81143600a407f806a808701640188d9d05b6010c1808631144529960188a670b9629926afc08301221674039812b023e043c018805900ee17c436d867114960d8c1518d1f0be61b243328d5f14d6299c6b0c30705b5357e039859d0256043c018805900ee17c436d86711496347c2f786d90cee2b14560847f060e0e72525c059158610941ab46c580e6047c09580a114c518ae6b2818280e701cc51b460180e604bc2fdc12d147101ce556808f018601cc6d58a608bbb048c0978a628b8f1b84362854a836307240d840738c5601cc53e85a90b3e1804116827f02660a8409780a11af2043c04880890062292c55d80590182171c5398027029e1a8c2ec85dd0db21b242e085fb0c36005c063813f05460f141e883cb08fe2ac455c8ab5065a0bba2e3cd7914960164050810f0062287c2e346019af2180452546a380620664013804680e718ac0398a7e8c17030402c860b01e101ce6bc8a4d00b236ec050810f00fa020c0188d971ad237440128027144229d40398deb03922a740ce8d608c5702846bc810f0062167c144862b045a09fc3518a4d00b2365c6dd8d691ba200940138a2114ea37ac54e819d1abe013a6e8cd79149a030402c8133018604c4050810f0122022404180310b5a16742d480490bb21b642e085fb002e031c15183c506c611ac56184b1054e0aa455f8ac1064e0bba6b4cd971af2293406080590266030c09880a1021e024404180310b3a35a402485d90db217042fd8017018e0a8c1e2836308d62b0c23b8dd09ad300940148d69144137466bc8a4d00b202840878031009217642ee86d90d92170430d801702760a9c7068abe9b77023c041859f029a054c6e84d978266030c6bc81310b3a0be46dd8ac51b2e2afc180831715822b1c1eb849108d536ee183831d1c162b041eb8ac69b2f35e452680c100b204cc06181310142043c0188d97018e17ec36c85e51c1a0ddc6dd8a209c1b03fc1bb8a209b2f0244044859d078a11ac2488ac7079e365c5604e0b85f20244044830706262b0455f8d97855e0bba6b4c377157d182e2ce860b0c121b2436d85ff0c32031c52ec13b14930f1423b846a8d470a242cf862b045a09fc53f462b851218ac53e4603804a180a315cd79021e01f404781810c02085c5244601821e02840188600830302840ce81808c0703fc034460180b237fc30086b50bea043c03b45cb86020b6a0c0c0310b961a8c31581810022001c6b445cb806217843018d96830b172c0c24a5994ba071452c4d7180ee35c409f4dc580fa023c10b4d798106371231bc6a30c6d29c62cf8a711516018c6bc41c582b20712335c64d0cd5382602f859f03ba070a312c62500ed381e2f880769c0b01dc670c39d19c217ba6f2c0631bc9380e6f38292943f03fc6f58a1e838b167c03181db038938066da85e89bff03040624dfd887e0ec422984269aa700f46a94dfb83e60a0a6fcc05b036137de6ee81a90c5e1b4a6eec5631bb937d613481ff052537ce131828a9bcb167c6f246478dc2191a6f8c0310142044c09c80c51b06186a6f7c1f9050537b633f864d0bd937ae02f80b103c601ca6f4c1490961379e36786529bcb057c0fa81c69bc707c40c64de18b0e377e2d386cd0dc21b7a317c6bf0c5d174e2e986889aa707c46a94d279a4e12126eec56b0b0d376e28784f49bb31bbc34bc6e10d2d375e6c186349bab081414546cf8da21b3a2fbc5f700ed1a0e37086829ba7374c6b58a4a9ba7371c5264dd1838e2a3a6e7c57108ae16da6e5c0610b3e372a6e6c127050d372e0e1808f050137066e082a09b9304941404dc780c237162ce859f01f5370e10d824e9b8302bc6c74d91905207f40058a7d033a) (ReplayFast.packedGroup 6 0x1cc0748471143211d41e280590b3e17e45618d75050e29a4116823b022236fc51f45f9806203a4039859d008611d41e2847108ee0c1c1548ce28b9716746698d75158903b60748059006201cc2e586650d9217cc03b80ed1445172e2ce804308ea0f1423880310b960a8c15485e70c120b722f3c59d06c701941b145cd9ada02522e5c59d008611d41e2803105bd070e01880e900e61674021847108ee0b5c1838ce10a9a155427e80590385071633b839c83871734076807681e314e454f40e980e60e545588073071e2ad407480f1036b002c077c539153903a60398393156603bc07480810126016450a8663042a1b6c0e48633036903be07880730726024c021859f01d603bc0e18ac3050e0a0c6ba822d04760a245348df1147d070e02c803101da01dc2f986c90cca2852078c0f100e615341ca85550b9503c603980e90726024c02c80430062167c07680770be61b24332862914fa054c50a818714622b0a074c0e901e237940058a8e81e301cc1c780e907260e542aa854d09fa03c40e180ed0b99070e0e18539154103c66d18a8a81d317e403983950aaa153427e85cd00e6016407680eb0bce071407480f1151903a6039839301d228722f3c073072603a454941c5804a0aa403585e90bce1b2436d86650cf2071250bc59d1452334c50b4a2b8b3a297c6698aa294470b5c2aa854d0b97167c2e54a1b86260e7250cc0650b3a0d8c158801b0b5607c43058095016233d2318cdb7027d188656c8a408c130c2c1838ad509222b4a0e2c0310b3a0c1c16c8a490739070e02c803100ee17cc36486650086167415481c514f2070c049847508e20f1416c830b060e2a242488a868387018c2f786d90c42167c0e181c7039205340ac8a6f004e068c0b741c58552018c01880770be61b2433280430b3a167c50a82df078a11d4049838f038e2a8c0a6863081d3018c02c803100ee01cc021859f03de071407881c3038e072400c814d01d21824315c5ad0b3a16a41ca847508e202541eb80bf017612c2304c5ef0db2179402c8a27144903a602c803100ee17c436d85c50bde1b642f28609004e18ac5428a1b055203a2315c031033218aa304c5f10db617142f786d90bca01640188a7714320aa401280e981d201a22e5c4fd124903c60f78e0880e701cc55d40e981d2005a039c04301e228ac2e580a10132029403981f91476002a2e5c5cb1456046402c803100ee17bc36c85e50cee28cc0058a9d1446182452280729467016408c80f1145600c403b85ef0db219dc02181f10c1628cc55a4a458396289a521c081042d28ee3058d7514d528ce2ce8d1f0c122ac2518c22d050d182e032859d071602fc2eec5dd06c5182618386088b9703c408c80590086167c5158de50c162a3c0fc82870b9608b411d8a3301820f440654a2b81e216742a68d1f0aaa13f42e680eb1035172e03280430b3e025c0518099014a172c0e38019012a0e2c5518e091451289e012806c942b00c41548d608d8b00c46b04631833a18aa304c4550739177600d809481e3109455940439ba603c409081231592177407881230242047c2ce854d0aae28e402183ed1b5a2b1a021c0f10242024402180a50c122b14560807d065a128c1d4460981e2048c090811f0bba17ee2ab854d05ae0fcc2ce8ac91b2a28e22eec0f10246048402180a5013201ce5648ac51442109403945cb952e287454a842506d62a4a078c04301422982021cdd30086172c0788d791bca364c087803100ee17740958d79008637946c9810f006201dc2f886db0ce203c42ce85fb1a3e182400980c106b228fa304c5fb0b3a347c6bc80431bca364c087803100ee17cc36485ff0be21b6c33885ef0db217640788a3714b20f14304835915651826048808900620a8c00482ef05f201222fdc5cb156117e66f28a8c8bbb17c436d86711b2616740d8cac11a3e0d5c56141318bf201da078c5cb01e204840918a2281e306c40988d79008637946c9810f006201dc2f886db0c1218cc2ee85fb01e200440db45fb826206c42f986c90bfe17bc36c8617025e1144087859d01de17ec53145dd825e18c20d8c131025e35e40218de51b26043c01880770bde17c436c86db0bb218cc31885dd01d604b409786c51af2010c6f28d9301fe06c46bc80431bca364c01881b7000e365c02441b1942a37ac0d841319af2010c6f28d93021e00c42cf8a4d026201dc2f785f30db21b2430b85ff144e28ac5218a3b14d928ae51380431bca35e45268d93021e16742128a2b1a3e29a46c58a3e9457172c6bc80431bca364c0878a671b1628f2513cd79008637946c985cb021e00c430580770be21b6c31980eb145603ac6bc80431bca364c2e5810f0062182c52680770be61b242ff85f10db618cc2ce842514b6347c53480ff144e29140e48a3094b703a40878a3d08b22962526c5cb0256288a515ca6d01fe28ac52281c90369288e2ce8ac11592347c2128ac28c172a442128a968b97374c2ce8a4d14b6167c48e8a4d14b629c408780311446172c09785dd0c1628e22e5cd79008637946c9810f006201dc5118a4d0b95288e52680e91445293653882d70b3a15342ab81330242048c5268a6514720fcc1e88ac3084a26e252dca5b1af2010c6f28d93021e00c452e807714e235e40218de51b26043c2f886db0c1203cc0608a3694bb))) (q (ReplayFast.packedGroup 6 0x1ae02b806a80df015c03743bf8ace0efa1e1c56707850f062b383c0877b159c1de41b780b606da2c3c5630b0d162e2b1858a8777159c1dd44cf8aca133a265c565099513362b284cc8c5b1b44316466f8dc21b7231cc6e10c71184637086108c031b6430045c18db2170232dc6d90cdd196632d86588c93196c32446158cb61852354c6ab0d511a6635586988d131aac34446138d56184a349c6bf0d61171637685c48c9b1934349467f8c9a19fa350c6b50d411a4635a86908c3b1ad430e426f8db609ba00bc6db002d197e36d865e8c471b6c31145a78dd2169a36fc6e70b4d1b7636f85a68d8f1b742d346c38dca169a325c6e30b4d152e363854a8b8b1b0c2a5426f8c9609ba00bc5c5002d17062e08016942703040198d7c942300f46f14a0f80c634aa506c0b919a1063601e818c832b00f40ca4191807a06420c7c03d031d064e01e8192838f018c0e341bf80c606fa0e0c0630381282e0318cc684bb167c12e44358b3a10d221bc59d086d10e62ce84388867167421942f1807e0bc2069c03b01a5097e2cf825e84b7167c12d40f980c203e207bc06101ed03ee03080fa8877167421d42f3807e0bca17ac03f05e90bbe01f82ee94130adc67f4a07817233c2502c043142128060218a0e93ff010c50649fd8086282a4fdc043141127e60218a0693ef010c50049f5808627fa4f9c04313f91b2602189fa8ceb010c4fc4671808627d2332c04313e518ee02189f68c4b010c50946218a5216d2305c6bf0c7518261bd8cda8c0f16f466046038a5a079a2fdc5bd198517e6296837e85ef00fc17b45f588e211cc1d98438830b16c414e40db8bea036c556859d0b9635746ad89dd0aaa153427a818509f9036e6e98aad03e6167c2fa8287025e036a2fac5cb0a9a15642f9c0d7048d17c632686748bdf1b6430345cd80ae02740e7802b00d1172e0218a048b9312041ce411f823e02521acc15702f50d5e17383ee80a700e402941c3872a13f203bc5f500ed06c620d84b0830b0cd402940f1817e0e3c04a40ef8c4a01b2076c04313f202a450640db884a2aea039c49507dd010e0218dd2808b19842ec40438b3a01cc07680a3014a010c06d8aa300160d5c53c8a9f10c601140d080ef12f5036e02180ed014217e2021c0ed01462a74039859d10c6016403980ed014a010c07881f1007a17342f98ac50c162b0c1ac86730d92199405081c30bf60aa45648a630062011416c80db07922b1a078c0730b3a29fc2e5886300e603b40528ac50b3a01140d0897b065e2b2a077c32f155103b60c280730b9203b400580f10b3a218a076c0ef00e60164018859d0bfe01dc2f886db0ce206c407680ef0bfe016401885c900ee17c436d86710bde1b642f28073158a0d64561836b148a2882076c60301d917fe08881c30c4117260c28a9a86af002c30440ef8a7203ba078c19d14f903be077818501e20164072804300620d5c03b8119146a361c55243578be21b6c338859d1a3e2a84039805906ad03be0c280730b3a15542a682d701de002c2e440ef830a03ba2e6cac5017e173404a45f3958a0e345604185830a07c4021859f155a35d41438a1d045a08ec02c803100ee17cc36485ff1bfe28da1acc2a906b1188608c8ac88bf335d4530418581da35d40c2811114c1061653e804301da07cc2cf8287045a0a0c1448d7500b200c403b81850bde066436c8a6114e6185c50f8138830b061403b40ed81da2b140398059008600c42ce85f91592070c1c7811108ea18241e28077158217cc6c386c9147217fc31045f980e60164018859d023201dc2f886db0ce218240d845cd8b3a1e2a076c5cd00e6016402180310b3a03b423a83c50c1217e2076c07300b20e541c98ac115860aa40768a14942f198c31ec6db0ce118a603181ef012917362e6807300b200c42ce8ac91582046468f8ac300ee17c436d867106ad18262ce85550a9a0b5c2e445cd85ae01cc2e5c59d0aaa15342e4c4fd13b903b633186db0ce20d4a074c0310c5101ce021807301d2025c05080a3013202940e18a2b142e07cc6ba805f14d60e3c2e640e98b92288c2e4863d01da1674039804301d211c423a80410b3e07c42e58609050e08ec50c849101c528662d685a9159a0f5c25845c98c7a03b42ce8073008611443048a190b92334c5588d871b3518860608a588b9301640218a87154618840ce81170b92360454a4a198c121674039804301d211d42ac854d0b3e07cc6a582868c7b18f450c8a238016182250cc0e900e61674021847508e203b431e8399078a01642d685a90b3e07c430482871aea08b411d8a1d09620f5c6df8a3c8c7b0e64039804301d2182431e8539153518f62ce847108ea16b42ac854d0b52167c0f98d75050e12c41ec82468c1303b4039859d008603a423a83c500b200c42fccac11b0e28e40608117036b01dc31e80c681db01cc2ce804301d211d41e2847100b200c42fc81b501da002c30481c30616044403b85ef0be61b6436485d90cca18a6024800905b1070e2ce81c28c132b142488ac683872b146698a62836b17e40da81c28bf30b5c2ce8073008603a4238847500b200c42a6859f0aae03b450c81f10bf2172c50e80770c522b0c3048ad2943b03942cf8111145e298c319c23b050d18a615485f10db619c41aa460989220a1c11d83ee8bf303b40f880430b3a) (q (ReplayFast.packedGroup 6 0x2e923c4c45708b21e22727c3c50b76393672685950b2e1134032805f1c9e0d0c19e83809c9f021c03c806500be007c72782d507520e02727c08700f2019402f85291c3d3936043808300ca01842a884730875392e2b386df1c931a2448b4e47875a0ef2722cd810909103e2078e128f2f0524150472f8e5e1e5c2de808501060a1c721c149053d38f62a383c08e6b152c34483ba8e5f1c4c3b8872f080a111c71e87349c8319bc71fc6cd0b1538f6132856319661b34713866e9c7703ac1274e239c46169a71cc6a7090938a602f80630a5638a271bc5b303d138d6554864a9c67021c041806500c2386c23984369bbf158c6ef8e318a16161a717c3af077938b63618693099538ae0f4808500f2085a714c17903d5175611a85d50b0d389e292872e9c4b148c3cf4e0f9c1e2e62711c6491b8517562ea86d69c43339c1504e0d810602141438e0c945703ac515824e9c3f0ea41c24e0d81aa38343894e1d88aa109a70dc06500c238661d984389c2f00940248e010d7d38562e983bc9c2715e42cb4e11810a01e410a4c35986a192a67fccff07752aee2b18aba9c1b017c7068e0f965603fc5e24e0d80c22e62705c1f502be063a704c1f11be1059e2a0854707a505960b281670ac137fe02d85f69be3055c0c74de7892a11ca52fc2af14bd378e06081b49ba301743004dcd834e30325efcdcd08f612045ef4dcd992e11fc5ee4257824e095c07b4dbf8176048c04a4dbb98ae0c4c6354db784d20a326d8c3b507c60aec2b04dad85c2008a6c5c03b1b15368e6bf809500c209826cec269040633326cdc5d10da52a4e54982d89b2f37642134d95881619342f14d8b807e0fc26c3c42506a536160f982109b031aa436f4d7f80c607dc04a4d7d84aa09fa00bc0170bb506d601981b49af312ec6b9c57f0ac135b6107852d00e207a26b4c52909c1359604080529ac304940694d5f87ae35761ca82f49a2b0e4468a4219822636140644213843201fc1094d5b84e2088c12d4ad595aa32ca493c1f3050d248620e8d1c9237113c2554917875a0fdc1de4911829223ee14f82a103e60a1c464c07d0429221e2d287d7875a1f5a2cdc5770b36099c40d482f8d521bca3ebc3f71b9e0ef434286f08b3715dc488859b0af2245c1d6857b119216941de8681197634e42bc89170a9a1544228845908ae246c490844b086a10cc2dc85b514f20da4256459b8fae20bc4938579122e15ec1fa826b11f616ec2cd8d5b124224440a483f9053e0a8448381f3050e04bc09584af140e038a417c5530b06244420289210fae09ac13688fb110e05242de822b054205e46f5882f0a2e142c59b810317a1356e6ad8927080a24426adc579122e0fdc4884d2b8b7616d2690c3b30869346e0fb828484a3098c1284d15856e0bc2685c6c30ba214fa684c55d09c133fe34486de99fb16e42da4cf78d061abc2658547077533c6068858107e533962c0824499c711446a44ce18b0203441224cd78dde16da669c68308ae33463528482998f12e4011442988aa10a261ac685077930ce2028ba98ad6162456cc56b15ab175c3654ad38ad61622565c1f705052b2622686208d4f1a9435386830d9e0ef42a18588958f12e425b80229563111c5584ac58ada1624561cde705192b0610181d4957f14842da4abb9bbe161255ac21f04b52ace0ac81c09563016402b826b021304dc0844aa98d9e1622552c5bd0b692a8e0fb82571b9902be02f80af01292906226843882730abc19382ee80d304e4520806895432a8c08b8aa095472d1408d8ba894b302f452c4aa182322dda54fc2db008a012a54ec0290146069c18c804a952f027401680ee952b00a418082db152701140244a91951e30e418b8c32951f0c041858c3488d311a41d98432951b049407b4a8b8a5a0e1a544c42f01f112be20d84a9895e16c42544a8780d2290409d4a85843e03da540c0b719c929fe1d9844b08be10ca53cc11d01ed29de15783e5147529d604f802d00d91ba66d48da70dd10d1e1a3805294e712842da4a71825e11ca537c42308e929b615d82b90ac129a61c682f094cb08741154a63817e085a530c39505ed297e19482f094bb00ec095809494b703fc035411f8076047a52cc499029529361118260949709d404a40f183e604bc0784a49854a0b62522c13b00d629066d48618947f0acc16a4a3d94960e7251dc39505dd28e62698560946f176c6d4806a946b00940234a33871a0bba518c481027528be03f807d050528ae32286c6945334040bd4a278c0235ca511c21f04c1288611680ca943f0f843714a1d854a0b6a304c6090295286e29186e49433148c3374a15855e0ca416a46ed89b20b52374c069000e06ca373c2af05a91b962d3865905190ace15a82b30ac1092608c8600848309042a9824881df015c07746e3807e34222e1c0370b850fae1f583ec8dc30adc68546dd814a286a315c03f0c551b6e27f8d1a8db3167c69046d1822629620c0c11303011afe02b8a268d6b010c66b46b1863a3452355c59d19f9012e018804a808f00c4023404d80620132024c0310091013e018804e80db015c03641b380b606ca079c05901e50b6e01b82da80d3015c034435580ba0d5216cc03705b10b7e01b82de85bb00dc16e4187806a061a0c1c0350305031e01980c6819300cc06440c5806603121a9c05d06a5) (ReplayFast.packedGroup 6 0x1c6e06d89fc8d47134474d45c589a21712310c4411c5d134611784d106020c4c161803f0c4212446314621807e3a7a268c043045e0be401f84d10922122c24982ad0c4105c600d82f905aa12fc050803f007a0c1c18f8c65180639240b846219c8a31522a1c01b196d13ee5e583071791134601f8c6305f20c1c636849d0942316402182ad8036188416a422f9bc61e4411782ad1bc6059c17c803f007a006c2a184fb08420b542be84d109f913ee6f182ad09f60be4046807b00722bd417d8ea28a8713ec0b387990072142458044fb85f2023403d8307061a13ec1d48c6e89f70c1c17c808d00f600f427d8e4907521c6c603819917e513ee18382f9011a01ec01f83a91d3d08be1568de302ce1e6417c808d00f600e43b48407045e13ec58382fb07522c4a27dcde302ce1e643b48407007208bc17c803f058639e436d858b0d9a1b2c3418cbb0a860efa117cde302ce1e643b48407055a0be4046807b060e0c3435184fb011a01ec01e8e490752303c1178bf88d470c0418382f9011a01ec1d48c90855b0ab417c803f00722bdc72286a28b8b00fc01c8af6855b378c15682f9007e00f401c8af718060c7c6328e491cfe1c6a156c08d00f60be41d482ab807e317a118c231063a0c7c6524231993a0c84650422f83321c6a065cda51b3e0b7c00982ad0556032c118822f0b0a171436545d38ba61612006c6671b3e34346d2800d018d378e23b8de29d5f0bfc5824ea387522bea6f1cde305f2023403d83a91d453ab625a84dc9d57156c2a783ee8e971c5409b874a9d4700e41cd8afa9d43147c28e84b509c113ee1d48cae89ef13ec2a784f69bc7378c06f839b05f2023403d8ea1075231aa750c03f07360be4046807b06160ea462f4e9f98be3a561808c549bc70e6c17c803d00361a8c180830d1d12301c5e58c5518de028416a8e49097e2fcc0138de29d130be473c4e4980361bb25f8c00f05bd1a8e01f8e7918bd05c673f8bf1004e1a8c0a781709bc7053c0cc86a302e3176c31181708a87150c2db4b0f85520d4a3a1c1171bc51cfe04480f88a9700e402b805d15b60dc457c41678e7e059c724854b0e860be4045807b007e00f401c801b161e2bdc6018e4505aa3aac10b8e7c961f0be4045807b007a00e400d830705f62ba457a82d51d56136410b8e888e871c6c3a1808b00f600fc01c8217040a2bb41838c288e77391457b4017802e01222a5ce9f02ce39247538ead083e1c5c20b874f0aea1d341d685670ea61cec587858f0e7e022c03d803f007a00ec10b820517fa2d6c750822f0a96146425984fc9d2700fc01c8af7060a2c0254fc4450909005600a8007153d39260b38e9f011a022c0448e93050a105c2398c4e961f111472441678b763a7c39f81670b2a15dc74a8b0f1d453ab620f87309d47107c3ac478f80520124164865f0bb5059e74f841f02ce1d4c3a684170fae1d3a0b3c1670a1e3a8c39f470d8a4e1c320b3c01b0e7e3a7c20f82d509fe0fd401c8ead0ea61da43c78417058a148c3bc83ad077e1a1c34086930d1a132c0b3830715e93ab620f839b0e9a1d5c20b8567088a148c3a789170d0a221c3254e45860e0c4c6294ca78a46391258cc57b0f152c3e01f80391632329c18f8b0e96330c1c1828b189d5314ac2da4e9f9d3e3aa2755c51507361c5a1ddc3ad07753aa66388ea90b76165c2bb8e130efe1e441fb876c9d5300ec01c8cf301c53a9e2bd8e829d4b08141494ea18a1e3a84751c39b0f212a561528a949d43143c28a87589d3b0234044803f007611cc74e84709d2b0234044857908e52db65318c408e7f3a5474f803b007e0fc46388c6d18c62db41e7873f0aee1dfa39fcc71007e318c01d8b6d079e0fc404585970b761cfc5318719040a30ba74fc08d011200fc01d847308e215e474ec3b307dd3a6e01c8afa9d3306746174e9780722bfa74ac08d0112107c20b8473011a01ec1d48c6c9d27022c044803d007609042bd82470f16088c1414e919a720a2c747c6590de93a36045807b042d3a2e0ed82109d132b9c0cb8aec9d0f06740cc8bec9d0b14ac0bc8d099a1208aa741c03d007608741234e81896a13e273fc03f00722bdc0cc8bf09cfb00fc01c8af7033a30a273dce5d19a139e6046807b075103a62ef8667060e03a22e1c5c30305193e08b864e9cef0a9417e82d89ceb340c178463383f218ca739c09d1b4939c621780fc9cdf35340c64e6d876a39ae15f85609cd301ec03c8e678562008a234c44d06ba11a2732c0ad00a5398e34286529cc3167c2da4e5f8b0215826bfc1211afd397629184450806140c72dc2c519ed1f5e22287d6964f12d45934e598b020fa272bc52704d205b40ff81d89cab2ba460083011805394e20f85189ca3107c67d4e4f8a161c82726c5770f1716ec2ca4437886e1ce2397cc1d166e072c6184437886e1cbc38985bd081e021c04180610f16108c0758475174a11643c14cb78a520b523c5c5bd00ca01843c5844b0872154465b472f8e5e1eaa21bc72f086e1eaa593c51109b51e2626e855d04551dde0e78b268e1b05b426744378f1210dc697870c886f10dc3c48e4d1a5e021c04180610eee11b47284e4d8b7634bc726443780ca01842288e4f089a10da727c7891ca634bc7274e539a5e1dda727c4550ef91e261e28087010a020c727846d050e1e246274e5181d6)))) (q (q (ReplayFast.packedGroup 6 0x2b5252cc09b150d03a605280e894a3015c73945438732303a245c02b0a850db6186836c855b0ab42454a47813e01aa510c1231bcd281605f8214885310fc214491782521cfa319c12b0c651afe22289168d57048c52c44d181321afa021c0430d550aae02c859d00ba294468f805b148e37942aa854d1bfd0a062cf80190116071c04482811b2600ec01c86710c76030401f89fb0b3a0234268803d0556281423a83c5022e2ab46d58daf14420a1a717c1291ce1103e2dc840e951304a45444a0b83ea282a6ffc4fd0f4137e61ca83d70271378e0ab818c9b0315b42c241d58c720752677c41507e1336e0f88192996f055c0c84ca38aba13e264bc55f048d322e2ec80488b87087c12e4015802a170a633c153030d308629288b0983f02fc05d84a896f7140c5bd4c198b0215fc1794c118a0614244f64c0f860e032a5fcc57f17e712d427946db8a1620fa117c22f0db52f7605b82168d6309840ed86d8846308bc58a86b1162d08be117823097b32dec4c5850b10792dee286850910e52db62818501131d2cee09480f69673027c0774aeb897a008a557c2af14652a46153835294e709841434a0f82be283a264c4c905911de60f8818e8ed31de43b483ff0ec91de620283fb0ef1280e2e7858a8f0f3604244473f886203e237bc37b07511ad66fc86371bfd01a604d80688a97108c1a944a1851a194c3678ddc893b022c0448284892f360c063449386ee2cda1bdc4a1093a16d20c0c11b07a2031a065c0cb06260c6465040cb990e0c7c6464047889a0e12017c08d005e01ec17c83a90196011c01f803915ee2bd417d8afa805f00bc0658047092600fc01c8af715ea2b9417d84a315f500be06580470926060401f8039022a172c57b8af505f60a9457d849d092e00bc1bd8ada805f00bc02b809b0261125e01c803f15ee00ec57083d10cd60b7a1bdc4a106f616d21b6c3051d5d0aae228808d011200fc01d80390036155c2a6859d0ce2179c14083f307a21ad43ba417183962baa065c49306da032c0b884a1093a125a0b8c08d019601ec17c83a8819705c418980cb05550db60b880290626032c023849303020be4045807b007e00ec01780191d3e2d9c1b6811b179214b41bd80a103822cbc60c80ef039608546144543839e01b21b6c4a31cf105c60658047007e314a065c30d060e0c040c0804709260be4046807b007e05c474f83a9007a300455783d102360fd401784a3178e104420e80a10dee032a0b8c03b16c9011e02382f906da00e42e584931cf20dd453940478072124c0c082f9007a00ec0b8854315f62da4603830d07a231bc72480df17e62f2c01381990142011c2ec86611b1a1b4400982de8a8706040b882f906da00e42498451007a00ec18383051d262ba45018ae10a96037c08d83d115ca02a423f8543095a16441fa802f0822032e06587848a8700e42e5803b15c20f4408d854b0a8616d401c803b15c2280c01e8ae907ea00bc2c880cb0f3105c6249803f18be037c01c803f15ee05c45e4436d8926060401f844f06e611341b6873f16722a4462f8c5d173a109406f878708fe2f2259cc039089a1cfc1b68373089e2bec57c8ae3084a037c3c3847f15c92a4617c844d0e7e0db41b9818108a200fc01d8307061a2da46338ba118de0f442128e4904561dd42af855307e51e463c88af7062e314a3c8c30b05fa2bd2351c56d0b11124e35184928147028c0ce8601036a176400280468d471a8c01f8791030211446c5803d00762a446308b6b181230b438cc3d1033a1c62548c03f030211446c5803d00760c2c5b38c031cfa0f2c38c46a3807e00ec01c85cb15ee2bf417e8af506ea1a8c7444a8f86120c5458147918f220be4046807b007e00ec01c849315222bdc57e82fd15ea2a3c1d44a9189261e4417c808d00f600fc01d803907522a446308317151e314a548c493007600e4180830b18ae2a3e1ba86a399b6038a249c03f17f2124c5488c608917122c64483211919122e18b831919490ab6180830d06163262117c30b060e0c346574181845e0ab4351844f0916113c0c08043091b022c03d8b7a89171a8c246822f055a0604249830b0602010c045803b005e00642da8375192e2dfc547849901462f74089852d06f6070459d848b1841124e185830718d5123615686a3007e12342498a91863a317a249c03f18c11236156803f18c21a8c18b822f055a124c24c848d0302010c045807b007e2db45ec8b3915222dee6778214967300fc01d8b7b0226028401f8043011600bc00c85b50a5a0dec0e08b39183e122e012848a96db08bc15686a3092612340c08375092f010c2da44938302010c01f8ca3062e0c746458c9f06e6124a0c0c08b007e16f40c08b6d181e125c5318c3a981f00fc7468c37063a30e25b6c5bd01160c1c1858b6d092e3a3461e4b6d96da32b20c0c03d196e0c1c1858c0f18e216f404580890076126c24b8be3170a0604116828518f9303e6088497181d32de01f8c6118c60c7424b8c5e8d470ab43518bf898db2b646ee4bf9807e00e457b8afd06062bea351c22f055a3a5c01d80390932038a2e2cb1105fa2c22268c0390f2227da249c3750b690ab6117803909a20ab42488afe8917072c07742ad89a200e457f822f09a2171417c80390916124c35182fb0b960ab457a4791811a00f401c801b0bce) (q (ReplayFast.packedGroup 6 0x16de241882f0b6d3e262b2866e9f0f083c10680949f0b12ec1774f8385ce33ba7c0c20519993dfe0dc825e9efb04dc22384849d6f3adc4b4840913493dee0f681eb041a071a7bcc05f00ca0e1a7aac2ad160e3d5458b4cd3888a334a6bacd7515593dde2ae854f04893b8e097828291cb15fc27c48d591aa23924eac4b902ea13724ddcee3137627527bacbff03322bca7b9c3b505811ba63748e069ee3088c49e4eff8b023bfa090c5c30242346a7b7c157127924ee10e8d788ea737fc01784050ea524b649d83fb080e24b27b6c45f1a41358e4fb8d630cc93dae2a285b69ed319bc2288cd097d7018403182608eef30543bb8bea9ccf0194733425d825e09727b3c38f08e53d962228488842301e404282109ec713dc79d8a089df73cec77d4d91984a2cac0e78bee9b0b28bc6c24d639ac636440e589f4948f00b45234f4f824e03f2481cf4f1206101c4874f4f880a3d3a46fc1f7038d235646f840911a93c0e7818e5e932f09a44cb4f6195fa30b40ce8c089e4f01f47934f5f81a224f46728f5d83f2063a720c5631c813d6e131828c9eb3098c6e14e5f843a397a7abc35f06fd13ee27d8ae49eab0bfc5864f53805e255c38b48d5919e235420288dc9ea315fc45f85609d0f0abc7a4495792ae2b9c7438be89e9f102447f4f4d860a0c7c57b4f4b913a101444b4f498442008a607c563181d22fe1128022834f00f404581a6914b229445f840311652bbe09680e292af255c7a44adf95de0f4456f40a3806a028a6a5cc4b09022f124ddc4571375255e0d1819715d125065808c31033a303249ec5811a9523be2af824291cb23bc4724931926224e44a0840312ad24c649e8407080a24c27a4cbfd1d0e2bb27a3cc4f084a2e627a2c12308e53d0e0908282833f067c5fe81a115d93a461028e90834f00ec04482830481067e0cf81a715d1292e1398a4a9e833d0420383fb12e13d064b48401132924ee495840112753cfe1b485b49e7b0ebc2208d249e7715f427a4f3995662ad279bc51f18e53cd603f807d05093cce15782f29e630e8c1a54f2f84fa368a796c45109513cae0508a949a4b34943634f298c7a19e2793c08108e906c61d181b09e4b15f42b08aeb89762baa791cee700452b6622c8ad89e4300840bd44278a92109a554cdcf15521bc278fc3ff080a229a76fc3b509763b7a78ec3b51af13c6e29388c69bb3111422a8e1d1bb234e22e7c5010406173a78cc65b0bc93c5e70a858a9e2b1a0c1de407780ee1a8422e4d978ae20ec422c8d970b6d177603285dc9e2711443754e7b880639ea788c16b04553c3e20985989e1b381c31e8a909cf70e6c73d4f0b872611b275dc39f1d753c2601083b89e0f29b417b46b38d66133a782c08108e53c0e1da8cca9e03081444548358406080441a4eff876a158277ecad90b15175e2eb8680986711546194d258d2a109a669c40319a63492412c20510493bd610288269a37098468d825c9c3f056477a4d73896a35ca70ec3af1c39264e2be83dd09f923be477840311b924f64c9893c932f07fc1454993881224aa46fc8df080e23524b9c05f00ca01e40438e1e8463264c4b98231132d3a262228e88938732bc5f3847f1961269e113825a9327264c77e89c29327264c4d3840112c53bf61fd840712dd3bee17784f6938726141fc89c2932f265c1fe896a9df302c410a4c7f80c2018c12f4c7d810211b25ebcc7d18fe12045eb4c7d88fa11ec5e94bd597aa31f423f8c82844f089c0114ef78126020410a4ef583de07026ccc0331b313bce29288ba964f143c2cc46558a522c9a305c60b0caa0a2a778c41f19f13bbe32882929ddb14944634eeb8a4a148c4614ee988aa34e2773c57f097a1582772c0b11b1d3b8e22c845513853b862ad8551031213f2184c31b062a0c246434d279a4e162276fc57d0ac1350e3098d429dbb088c13d825a93330a347478d38887f266421f84430ff126664cc84470fed173e2e785869a5334a42c54cc98a4e19ba404c4491011130e2618cc89013110422288089da3088c1308ed101f1331e66384dc9db7115c3754ed98afe091a67fc56719fd3b5e2be82e707d139ae1d983e89c7f0af473546e5844609c412e428f826e1b920f3c1fd03cd042630a8659026e09ac13080e502120a3c03381fd03d133de67b8e3e9dab15f42794ed387f62002768c22304fa096a767c3fb13813b3612d812701f13b2e07589de9d930e2c1d44ec78aee13f2762c57d09f93b0e07587ec9d8302441424aa98ad62aa23b0c02f0ec13afe09382829d7b02e40294ebb874a025275cc3b50045380e70185888d671a243594eb7880a101c4c14b2785a62c9a75ac2451d67049407c4eb1817a0ea2757ce6d06c53a7e28784b51d3d3a8e2bc841307d13a7e2bb84f292bf30ac5dd847f185d08c61ff840912bd08be11782309d2711644df4e8d93d211544ef4dbb9b762bf2744c405078539fe06980e29bb712d42bb8dda953f115c1fb81371b9e20bc54f4e7d858a349220cc3a30832129a73cc40307ee25c2731ce630d7d2b0e5618cb29ce719bc3668ddc843300cc10c4787826e1e1a738c403080a262a724c403080a264271ac2051a151c1601787049bff00bc3a64de787fa26526d7c15f03ea071a6d5c523103125ce201840507ee25ca6c9c11d0295303e2b58e3495ab148c4f74a878ae6) (ReplayFast.packedGroup 6 0x14444598f1f0afa0b9c1fa8359045629942af85591fba0fbc06a829a835711dc17c840308120ff445288a71a5e22347ea840308ee102417c88a507fa229c697888d073613fc457850f115a208c10985230a7e1aec35b86c10c5a32ec32c8c0f10f613fc6f988831ee205f427681ab061630a2607cfef1a7111e66078ad317521b5c23c86591eb541f620b8e12a0f70ffc3514e59875a15b470a4dad822604ea6a4c5bb053d1f3e16984e28f7f36b472c44279a921bbc3238697084e093a3dec7cf0f7e098c3de47cf84d209943e74e87807e3a1a83cc06703961dda83bca6d05dd41d60108cc705a941ce1c4844d06c60e02838c3d105bd3c8e10e893b1e4541be08e80f8a0db29b41794357882a0d5a608c83f0a0621ba4c3cc11130d41ae2028abaa0d3165c1fa83c2a0cf107c832c57b0b31418e28a8ff50b3141862d8838899c30874670505f9e06399c270505d81a2104449e818900460ed417583ee927b087449e4e8185ce3a0282dc147095d416613582630fa91fa622487e8a0af0e8c67a49b7936e115c4e850558afe0912785c1291e15414e2a8855f04892c3680a83131619411601e9044a0a302fc676504f8a561382826c5b10b5e0dfc1c38f3d8166363a307c5671e7918360538da48bd7027c21280f30c1e18342f885eb06a60024035504b81521802824c2a706a92db61c0852d1a3e11341c4498796da261a7c6c0a11f19411e03f818ca08b055c80d5021855e0bba215c42b01f107be0f790209d1707bc745404b860e012a821c11306060f3c821800f0369410e1818113079e40c250ec2fb1439410622783a8a07f02ec10b503d89de13c42b0503b8bc619fc36e5039865e28ca81bc2251dc23b9a81ac0a1009140ce7178d4ca063003416c502f8092002416d502d85f62922815c605205319fc1ce41c78bf60ea20b2c165038d409e302866b05b9409668780c8a0470f4416e502183b6085280fc12b01a5047e05d811ea03b0a2479a4d65866a13b46b282f0a0370acc011404b814a012a216c393085940661958052a02f0f14063407380e60fca80ad015160e0c1c648501585f60c04589501387b60f542b04b53969e11ec5a946f9a01a03ea374c0550df21ba2808c113079e0322573c0f50b851e1e1358786836b06d400681a580260b620cdc19b17ee30340cc8b00833706940d0819b15cd06965f481a515d1403e6038bb718162d5c6018f8d15d14036130812704b525060a184a8833f067c4a047d184d6098c3e84e57820a395a805c89708921f02804c57b0b29401e134826b0f81401618382fb1611400e1888c9c9c9f107420b846a8efb008416a476b889e33f217bce4f05ed1d9e3b383fb080a1df23b3c76707fe1daa390c3ad07f60ef217bc7ab0e42021c00f801d09fe400c73a8f0f05ed400e3908087003e13fc2bb900305de105c2cc5003883e15dc27f8598a003112c2da4fff8aa615742794d9d8a4a3672065c4ff061a032a7fec0851d3f020c7fe4e178132385a526c06300c22932390c7210f551e1e22387868e431c8474f87a29947154c6514ffd94460a0a390c7210a0a1e7a7fdc0ff02753fe61d183509447018c0308a229fef11342384cc78a52331a7fac5530455136e29484da9fe70edc5204ff1804606ec4d34fef88fa0a427f6c26d088e19ba7f5ce0109a13fa62918aba9fcf10244244fe58372096a022c0451f393f8e022804c8cbb198432e4fe1869e0ddc1a84cc9814a33224f1c7690f0926ae4d58e7113c5268e20389a29e7725fc7388964934710244d141e79e763b14173851e835f098c126828b035e079a7efc1f91aaa05860c6816104553f760fc8e6e885b0af421683629483290459d84329a9b158427e8d4d03f208dc0c64fdb84263f6629581791d59137629584dc84bb04a412e4fd7822e044408c8b529fab08144114d3f8b0234fa7e9c44b01f1188e2b78e3082df189c311816e89c714a42714fd186be0b02477c55111dd3f3e04c804a9f9b0e3417a4fcb8ace112433749ed9f9627b443b4d9b9b3614fa7e5c50b0a0221ba4f6c50513d93f2601380489f8f03040634fc582ca06fa7e1c42301f13f062c1851e9f7f371c31d4aaf864a2aba7dec2a905b53eee01280489f731494291889e9f6f03fc015806a97af16e42584a31815228c25eacbd717a907d625a850f09b9057e0af81f503193ed605b8fb383e2085a7d8c391056e0bda7d7c33100a5172618185c89f5b292c55a862905393eae06880e29e1f15e47874aa987fe2aa278bc3ad07f63c5a7b7c21d1ede3d7a7d4c26b05193e9e2af855307d93e96133866e9a6316746984fa38d4a14d42414f8b87f63e2c5694fa19a9a06427cfc3cf1ced3e7615482d89acf359c0c34f9b8cce34340634f999d1e3d6a7cbc02f0e9d0f4e1d683d29f2b0c0464a47758f26115c22a87749f2700bc22b874e9a4f11142028d269b37366c2c34f91807a00ec2ae854f048d3e3e22483ad1c2b38542c24f8d87a22a4a119c21b04653e2e3668683077520262bf8e828f330f143b4877307ee1e6220cc44f083110fe404843e891702742454f6d88963db24eac52b13a9329e2bd8cb88c1302cc304464f8aca329a172c03305c90e0e088864e801b00cc0064381870616cc1c04cc9862600a40244a9381d20c1c68686d100260014549474380b21d0a417c5651991))) (q (q (ReplayFast.packedGroup 6 0x41542358b60a14314441ac852d2141427e032909ea14338240ab8345067e00e41c0838900ca16b484fc93b004542766d781e89df342740f28ef919e9427684e806300be38dc0f485af0961427666e8039004624ec77a50558b3a415284dc47f16a1382606b8d551aa60d147045055995615827ebceb906ad2d865c3853916c138265b9853916b932ae1db8022971f14e4616493b857a24ea567c5ab1bca07a2533c0c302263f5c08d8b8e94af30e45df8b95165212047e34a4f87f6101442a4a258c0a360c335861b05b6299c5678a25149e03fc5184a559426032452a83cb14ad32162bf815709e612ec011433f82ae0d0419f82f70072426a640ccf920ce32da5dacb73079e31da568c53918610cfe6428c81045a415419f832b05f2055c01c8e671956167c2ce8ad1155a3d3c5da4cab8072055c7338c85190208b482a833f0656335417c909d1c1201846558bb5194132ae02a8061190a32041169055067e0cac054909f18c92ed665586671a1a40445098bb499570b747de83cf1955427e089900505ca03045da509d990200e40ab857f031e021484dc2cd0045321606b8b6e9903415419f832b19aa355406b8b7918ca32048028c84a0ab03745e84e098452406a5cbce0901ae41525c5c15303652d368028b96968b2d1408b811317152d165a281111699426628a8f0e9bc3158c6f04bf98a222fe26b2c3351aca13b4010805300fe063a124c0590491425e1e58f80a12b049c12a80f6a12701f404883a8a123101c202889ca08f411c0294c3f8072008a611c3b307d92d066118b41039630fa61ec5371879232604788c881f703dc07d8089089a3fbc7a4508f859a3872687cd0f1f013e961808fa4a11b087451f508b80b636927f1c0bf07513e9652480291fc5285e5878a171f392dc61e483cb16e13c6e78d89ee997b41dc27e46978aca148c7d245498c8e1a5c127854919793b9e77386cca11310143105087816a014a842c0a70a751e1e1cd87869ed7115421346998d361a6432486f31ed5420e01789990e6142062808bd8a0ff148c45350718b0241c282dd05b0c35109e0758443084d41c61f79053a0a607e464b4a1589b2285282dcd831f0128d604c8a348dd303fc088809b0dd13b9e3418620851f111c14745458d8e1bac32285451dcd3dae7b58ee6a087026c0365015826e3ea2805c1371eb5401e0388cec87d7312c29c8c2481df0ecc1f5409d813a03ba1f5c3eb086534862288ba887d70ecc6908a8d07d505962a985590abe059259dcb3b14f212a27e3c1111f8d0d5e2be8356a00b02a48214ffb822603227f9c30520093fbe1af8ff29f6f026c7db4dcd833a373245bc5bb116d0e9e1d3905a9fbb14b46984d7b83be34ea6b1cd7b1ac53eee04c8fba9f9f00947e74fd5879239da20cc5b908313d5e01c8d3c8e6b159c39a4ee784c6093a70ec44d1ead06c622781b092eb110470e4225844a3b9a4b6c96d08ae25d2785c4311e153f1e04d8ffa9f03045c7e34f11832208b4172400d87a200348384ef983c63be277ec14105353bd622784b10b5e0dfa215c1290855325e2a88c969133226480a830b06060bf4582489991323bd418b830f16153bd6643831d1605226644c8c888e771cec62f4ef18a9e15742aa906c9ddf113c29483a31d1f0b4c1bf4e7b8b76208a739cafd140e31aa2dbc4570b6d38c606183f29bfb15b420284450b1235de36686830e410a4e29c82929a97144c726489b826e226a692c18902d131b62228e7a986b159c61a4c0f994e034a586c44301d6349256fc1150a7528ae2b18e72918314cc14548b78aee165a459c26d0a4a192a456c21b1455229e1358f80913f09ac325489b9a723a3c7d44899961a327244bc5131de12236462820312b521ee04c802500ae00c408d8d8882df065c0a781cf005605ba410c1151df91a2e2b2856712c914ee02d8d768357352c626410d821a15e469784171a0a103c2cc889d0356299413f8c4c890b057c55a826103f2049c142410d890a222c44c88970f82402c803810d0fae22742dc85970aee2282086c88b11320eb441087250e460fd420e80d901c20ef461a889d0d161a0c2908fb9026e18543528ac703ea138408684891efa084c1688e170a760bcc56f4485912e22641d688210b76208c682822b07ea22042ac87c1201612141338abf1869208e11585530b2d20862b388968d7716442da4485890a113c44e4485912e113444d8d2f11321214291889f1c9a2282242c3f70762114c35f86810d061a543528dfd0ace10f461a848502021f020d5c1ab0d76208c43d8821111a227e44f850f1141223628a8513118120864538523088a159c1fa84ff1c2616ec44688ad0a26401c41048af94ca0d6449e48ad8a4611142b3882104d61f1a453c3f71132144c45b488d9116144c449487b904606ac43d889690471aec27f88c7080a229c411856b1c621b4c2e8888d0a7d229e46384050356225c29188ad0a2222ba446c47b18d92086685866f09023bba35dc6bb080a06ac41088c68b8f086c2e3482187ea22342bb85131a5a222c1028820911b0fdc45b8d2f1dea224a441c16b14c91aee0fe81ab112e3f5444686bb10f7144c45746bb8d7622ba360cf6f14c91aee0d5889711663c7c41184ff0a2222b429186bb127a21ec31186cd0d5e079c259855d1e22133235dc1ab112e) (ReplayFast.packedGroup 6 0x2d9a008c00b19ce421c0088539177d00460058053012e055c823822d0226030c019805705ca0da430085f70022179430b8637001639940ab904719ce014c03f8df10afe00e403c8c8503c606cc50781c914ea314a0d9c00b03160fd4029807f1be200e403c8157208e3214273857f19ce421c732821d0f36003c5c98a57039606ca0c5c18b01c231820c5c00b00a601fc6f8803900f2055c8238c851cca339c2bf81e3031601040708e7283c713641ac8acf2119062e0058e6503160384599418b818a038462b40c5943a031433184bf1b520d640e48a74818b00b417d82a5143a1974164407587ea01e41119055137a2d4c118400f9ad629246a6400b831635941a2805101c203741a382f902ae00e406284510236003c0fc8d551eba08b4288835900ea002c7da81e31ab609e407b81b5057a019484f8cdf012a1be456642bd801e055c7ae818b0a22002c1ac81e3068a0cfc1c041b5823603261e890252045002e0ab818b001e3d742738d55045a08dc11e834501ba03142288d65068e046c070833f05f200e40058d4d057a29244dd80c90bfa181431e866b204606d464d9049190d02ae06083d1111901d60ab818b001e3d74288835909ce355411b823d03f203142288d65068a014401c8de51af607bc0f082bd213a0e5c797400f868e030c0078b491c15003e0c5834501ba03146b2834701860be403a879b1aa6312c00785391851003e08d83d10c1a003a03ac18b1aca0d1c062811b068a038406e833f05f2055c3bc8cb7031e08b404784eb00ea06d41e8800f019202ac054860517822d845de41b5836a02ac3c141b582360da421640759856317c08d83d1001e032403a80a70c0a360c5f1866b1699003e0da800f2061250e0898bd28c1b02ac0548bba89d72ad407b436980b2366215ec0650ac20af461f40c5831635941a280e101ba0d1c19f815700720da4275851109ce0d6411480c50c1a354c7da81e3172e0794138827901ee250c00f808720e5250e13c81e301860be47eb802320aa3e1c4a18a670df1250e23583931de91be6151822d072e24ec5128a548c1b08a406182f902ae1be40c68085011e024c7eb905508ea183237cc0c3045a1e6c0058561213e292437c894305ba3ef450e83cf191d250e4a1842c9493018465f905501f1250e02c8117018214e4172878381522efa37cc6671a1a284c216c539128503160ab818b06d2144411483590392139c2758d65068a014407080dd068e030c19f82f90072031403181ef02be35ec61f822d0f360a8c12b842d05b6199c6868a13176240445c6442d952e321a062c157018a018482a86f901f103163c1842d022e0312216cbb1175a2eac52983cf0ac20b74216866314922eba062c03300b203045688c8717c22b342b0842d1936412433985f11b0604c406280a7045a354c61b4ad1911a0f3c56b8c910ac20a9421682db1952198c524c63d2091223681380c68f07327c6568c931766299c1e78a4901823e6a306c53911190da60708cb7068e030c0c58d6502ae063c83890530126023c042822d1eba1de41a280dd067e0be43c18369095211d42188b4515a230ac3068bb1175a2eac5c683cf054a029c818460d8066016450986051b0619ac63b8b4d0c1a2f8a5a6c033079e29243068bda95a33d740618b450a72250c02c80c114263c4430280a90cd62f045df8f9f1779250e5ca8b4d1711223661d8c41200a2f0a3c1c0c31eee00e4160802286d311cc5ea89e48317062c0ab8f5d01c20da406e87791902250c44687830a6a30aa446c18b02ae1de41b4888c928705e44f6888d95a231ba1b4c1570316063c0428039067e32dc1a380c31eba3ddc01190531c161de419882c109b60da41b581e906b11e0e14d888c831719540ab80e119020d1c0618039128615fc3cd818b04e22d54712871305ee1eac3b887390ac615ac22482671e2e1bac3c184511f0501a65d38c5b17a22cdc08b806883170d1c061815712861e6c0c5857f00723a7c5aa4b618cd63f525aecbcf166a03fc5d24b5981d6365a5aacaeb00460b8c279494382ae0cfc0708c8101ba00e46a9818d1aaa021414d8aeb00460b8c1a484f3196a1534160894307460d225a9cf27095101a601680ff00d12a5e0198c37167a2f840898a9696a316041f78eab0aae157c4de4b498f36057a58fc39d1bda01b2516c2a5136526f677f8022937726ec1e783cb187614e464f49bb93760f446568539188126ee64e853918711ba637483d1079631e2374cc7b079e320a1a3c0d702ae0d1c7ae8b62868f0d1c374879b1aa62de429b8b5c936700dc6d049438b7e0d9e1b38f3e8dd3055c19f83470072355406e86e906620b8c011805f00ca0e02374cbf9190a0d64030806300be0bdc0e48b1f16aa2d643748b488f3715fc3b3c21d04890d1e0ab83471eba035c5b1434780a20d1c6b28345067e0be40ab803909d6144c28884e701ae38240c580dd16c2114467784af16a61d9c5c28b8316fe28746cf867b073a02a45a84767843a1d9c3cd905513751d9e228821d048a158c3b3802320aa10fc77c880110aa26f429189b3114e250a4d9c9b304e209e47a78915012a03ac1cb8a2d12753be61e48b6696a7114477c847d16a53be684d8b8496c3382406b81570a2213ac10e80dd03160d642738051068e0d1419f80391df2428402f81e31fae)) (q (ReplayFast.packedGroup 6 0xbc01f803b07e615f43ac401b8436099c71d4019803610541fa8019072e01a401c8ba880d3006c1cb82090f261f5c3b9401b872e006c275803f007633bc00c808d01123fda01cc44d0ee9006e01c803b01c6003401e80391ec20a546264019807200f4006801b00320a641b4839709d6037c7b04019850200f401c801900d216d403d819f09ae14b40bd407b811601ec2a140698502123417f401b80360e5c1b4819909de0e5c27584c301120e5c04684730f2600f401c85f703420674034819f0686257a034c089072e023400684730f260be4045807b007a00ec6f5829703de08541208ab5039203dc5a28069068612840558b4b08fe2da2250c08901ee2d7425040ab807e311c0558b9880d30034144803f007600e40d98b6f066e01a2277c00d0502022c03d84ef0b6917de01e8bb7014200fc601803b0072403c19b8589952a30020ccc08d011200f42398d05045603dc2af84350eea302c0cc8bf489df150c150401b89de0da41cb8793011a022401c847315ca2bfc23f801a89df037c277454383ca0852277c39706d213ac01c8afc89d71e644f1401b86d20e5c046808908e604cc1b484c31d2e006c3c28e9b0a1600e41a18b00898700ec01c80e286d300fc01d8cef072e02340448471076611443c9803b082a0d5c74e83690ad204cc3d28d270ed9128638a8a870dfd12762948e8e885b099c7e5439788360e5a1dfc41d072f003401d80390292038a19fc0c1084603ca15ec6e916ed0a362b78de08413107c20a8784834f1b5c32c9014802b130c67f400d834e1d1400a82090f2600343b287690ada41ec36a86a90e1204dc15e8f7c801b0824006808900f6052c1b44209807200ec006841b01c604cc3a28015034e1c2413584a109fe0e5a00ac1a7002a1dca0d3c00d002a1d1401f803b0072069c104841b01c604cc38a826b08920a341d783ad0f1a1e1422f8cee851b0a3401f80390ca21a0c1e082c31e61082600a87930e8a069c006871519e61d2c1358369051a398c3c241a784121e4c3a2800d007600e420d80e30266069c19f800d083600e401d80e3077e1d14044803f007609ac131870b0e0233bc10f845f20de346a1dfc133001a1d1401f803d007600e424e8b6317fe2bcc25084ff03423f841a88b2b0d5621ec6274397807e00e47fc41a7807200ec00682090f26106c07181330e8a069c404877f067f0fec35186cd0dae1a0c32c8d410e4108263a2800d088a10141048133026e0da419f870a841308242028477001a0efc74185691a4e0af601f8cf3179200ec5a583d1085908262028477001a37f41cb83bf057a0824216c745007e00f401d803919e61c2c5a58bc9176e2b9413587191c050efe2028445007e00ec67784511c710e5e6fe8745001a04cc09b870b06d300ec01c841501c5082615e8d26803700fc01d803915c20f4457b400d802a1d1400d82090ec200fc01d80391bfe0da43c98753088a1a9c38281371efa2d2c5e48ae50912046c15280a500190da66ff8761068f00bc01d803901c60fd420887050e9e112419fcd770d45082610481330e8a00543b0802f034e1c143a7833f04d62b12104c133002a1d8401787450e621c141358ac307ea0da200dc01500361d846ff8f91007600f464b802f0502397c382874f08923e2a00dc02f007600e400d8757068e038c0178731026600543b0856f0e8a1c1413582091c060da619f8d8b08a2420a104c1fd005e1c5c10481ff02f21c8a1a3cdff002a1d8401787310ade0fd42c486cd0d060efc74483ad0f2610443a7401b897e022c044801b05aa0a14622433f867e101c2008764867f1d3c1fd874c802b3a9c0458089050a1d1403d8217005e0052104c03d00723d4a00ac03f007a00e46128c4715e62ffc10282090029069e01e8f71034d0bfe01e803912ad0b963748b7485bb158412c8fc4857b15b42b7873283c7078c58a8f95194108de28f84f882cb07dc0b2421981260a1a0f1c5431fe62c420dacf1f116a0fec45541b398ea31945e88c6f16de3e345804195882225020c5c421046231ca062d08116f62f642828842801f035c19582af1aca002c01c800f018a0bc4043809320ea0652062c32b1aca002c15782d50a523ab2007c32b00a60abc1958c19007201e404088bf05e20bbc122818909de35444de400b82ae002c029904700fe37c4007857f00f200e410e80d70f36008c6a88a6c80eb0bfc80140119932329417d8cae801f055c005904700a601fc6f8857f0172025c040807d00f2339c8438e650072321427381e303160fd406b8b51001e004403a80c50a722d7a062c0c50a722c6a03ac303045a40141e781b505ba367c33d839d07ea11dc2398b23018a2f7a008c07907ea2d442bf822d012e020403e8011169e2f6c5908a6b079e0a9417e8057036a26cc3a18be512862e342398d4d194e01d4717401180f20fd45a8857f045a025c040807d036600442398ca719ba01d411b83cf202218143358bf1043108de58e8b7d00ae0bf4516811116e640cc5a3401187ea12a400883c912de1dec17e821916f906ce116847708fa11cc008cb87167e0f3c02b8218801f00e4005805300fe37c403c8157208e32140c580d7017200445c0908717c2044c7328b3d00ae139c2bf822d012e08641b48bad176a08dc00740118016399467380110a722ca2008c01101ae) (ReplayFast.packedGroup 6 0x31ba204cf4b2122102445547758eea10141ff87f4911b223413682650fb1223644482670f9121fe4aa893f0d7e251a43dc7fd0e42201242cc859112a09b43f1485984d209ac3e44849908a23f413387e28e0b1544382484584d6098c3ec483b932a2b644cf48098afa157440483a0903f15742a984fc90130bac27e47f98b3a386c1d985fc8fdb269422387fc8fd71f3422488e2851b142414647e98a6a30f2171c4bb05c60b341db8fd087630ec422c8b0c8fcf407c07147e585ee13fc7ff82e307411f8620d835d8b7a37a2038c44d0a5a0e241bf807106ba0eec263407b84ce01ea3efcfe501291f4655a900d050917ae6258c49189e2e642f58b2a8f7b10141ff89948f63087c38a47ad936e1154749476d8eda1ef43ef47998f321ec413487ac8f8f1f443e382690fc11f46135826d11251f3e475840511c11f2e06783568f8b09d455a436d8afa3a02065c0cb06da2c0c1888b0a8f7f3d3457d830d18bd1ef613688908f4b1494451479984da09ac40f4797811e09d479c454990d620c43dd854910c51e4e30684f48f1b037c14f478985a2136a3c1c189048514be223852e8ed314ac55246db8a4a2312078c29f095603c425846498a161da443445098f06142432482d30db51dee0f88a048db71e0c284864909fe1f3c27f864909b612dc3bd45098a121b6a3c2c50b0ea7293c3a947838c9212d417b84ff0a52136c75682d103311dfe066827d04811dee17b81988ef324341ff890e8eeb3b4c3fc43bf833212dc1df477399a62162048c0810122052a3b6c26904d61f123b4c40510991d2e3de874b04ce09b443f476581aa09023b0cebd01c51d6610e8a6506b2090a3abc07d1e091d4e42283ff109109ee13d827d01291d3e239812908711d3627b84f5072a3e123a5c26b0f791d162ad83e111c91cd652e80e28447088c1388eb50dc919262808648836316f40a481b088c7112c25884ab08c602aa399c4490882202a29bc2630a6d14be22b85630a5d14de56986d70cb214dc14547318dd2150a297cfa30a5e19ba38ec21d0e2b068411546498a1621c2104c26b1f95019e062806682bf0ed42fe40679bba1b3431c86af02be3ee44c4856b11461fc4136851f108208044c6870d02da366c6fb81d9058633141cc817d00ce12cc7b1838082bf00fc324851f0b3e14b43038983043e25a4619897b02be2ad48068d6d04e60824554846912e1057e2cf852d0c0e3adc420821f02be08ac0ed8c7301c2067a380c59f0bf513061dd84c08c9324dc06289891bba1b5c32c86cf0d9a158c29186490b4a0a2c10285a50fe23f2c41d4649913e1fc22a4c2671dd2115407585490ddd109e1338f6a875f117c61140ef92da115422c896e80f703ac2218e2280d316f43cb403f932203144b4803f0e6201a4077868b07f6262403d8523075e19242d384490fe10ebe2028dc301ca0ebc2248a2a875f1c047b687ea80f70fd446a88d1089601ea077c3f511fe240c1fd844b120201ee7b6845f14fe03bc54682b707e101a62c586cd00d225a42c586cd0a463f2c3f8406992ca1fb43858fca807f00fc48587f304ce1cca01fc0c50e6201a401f868b0e2a1c741d7807b00d2148c36386451b8625ec07587f080f70fd44b289770fda01ec21385bd08a2052448d43af807e1cc438a80690e3a0fd434588cf11aa235c46987cb0e6a16f429183af02922c341508451124e307c25584a90122410238ec9050a4628aa38ac0690e2a15bc3a28abb0b161b343238dc30a461c723a2cfe912091cc648482670fe11c5646b87150e611cd601d88d4807f031401f471d9d8625da01fc08d0e6601a4046868b1bba1b343378523007d01a6034871d0fc900fe499890511ae25dc10d803e8e671a2c4b5898b11ba242c4be87f300d2148c45647318a463902391c20305151c0638087e48e3b112422189608e331594716471794da1b8a38ac7cb0886234a046c7d1011a23da385c52313111c2603f8cea8e0b156c2af8cbc8e031fcc1fd87e6801b00345a846ff801a292237cc00d20a91ba60068caa8d5700344de46a7801a427a351c00d1fad19760068d3c8c6f003482e4629801a3ae2306c00d15d517f60068f248bef00343df45c7801a417a2a1c00d1e4513be0068d4e89d7003480d44c7801a3fc2262c00d1ea1130e0068ac6898300344d344a1801a3eb2246c00d1ccd0efe0068f028777003452543a1801a3d221cbc00d117d0da60068eba844f00341134347801a331a17fc00d1afd0a5e0068628850300346df4209801a368a057c00d015d03c600680f08343003466f4199801a332a0b3c00d199d02560068094815700341d04023801a008a046c26304ce1f6a00ac56d075a086c04680150982131c39a408d8ada0eb455d85850d9a1a0c2e384c50775022e2968d2a8113087483b407b9ce225fa034c4410fd100fe13186cd0c8e3b0c12740178052028400b40198a5233d2006c019077e00fc20f800d1a5e00640b38f930f2500fe00c83bf02ce1e4c22b800d003222dc697877e807b05e42958788807716f4721401980321c7201cc5b1054100be29184cc803300643b0802f003200340a483471bfd00be00c8793005e1e6483d8dff0d9a11141d68f14805f00647cb8019007e00f401d802f0ea600e43988c971a4233c201cc7930ea632cc36686831bfe11141de83ab1a42))))) (q (q (q (ReplayFast.packedGroup 6 0xe6c11a88c704da342c10088788927006c01e84930f560d1a249c01b007a20744d884490ace124c4c8841113d20e6c3d58167098a147425a857d082227a43d580e101b2172c2b0821f074224a417582671ed20fca262c2351dd9124e01e801b103a26c44e68421075a112407083bd0b9606ce34285bd0892159c45988c7089e3aa201ec01b018a3cdc00d8991103a26c422480c515aa27bc72d86a5058a147c55e8c5b007a10444f4839b088a31bc7b28103092500f64c889b113de0b140628ad5089227342108e7d0c0e1a1c2968693118e133c0b68878803734bc2dd84c51c9a33ec20e80df01c203643c682a103e616cc00d803d042a020405f875705ea1efc0d945b392e225a43eb898280371314726801b0a1a304200dc5bb098a33ec3c580df054207f420e82330a9a39348048d2f0b66006c6d544c59a5e16ec26288b71cf6146426c8721131a315c3618dba8e43037471046c3940e3f34320cafd06023182262cd2f083a08cc32084c5130625c44b489890a461ade1d68887186916ce33689e4898b19042c7841d09fe16ec2d98a65043a037c06c824705420d640fe81e5046616ec22989a5098a27822d9c64109fe16ca359c2c50d6639f22d9c41d0b76037c07082a10b9607f41198d2f0036205440287d70ff9006e697801b0a4216cc336886a803734bc2dd84531382269447689e10a460b1473e86870d0234c4349864513a6133c0b58d050036248a229cd2f0b760e6c33685231352271469886bf13b21a0c2298cd08b6734bc29085b30cda27044d289e1058a39f4343808b0d261c3445e466d873614fc35c86b71976373c4ca8e5d13891906287898d0a1e206c294850f083a19041cd89e48c8316ec3c680df054207cc28780e11a5e19041158d0904421e8c48d46418a1e163c11484d909a605dc0bc8deb042a2814598807900fa020462a8afb179603fc37c80f905ea0c045d6462392523b2c6e945d38a1a21e22d2cc6f15f60c6462a44cb888a2782262c2330a460b147ee8445092e3414834816b0d65125e2628267102a125c40744c59246247424bc45518d911162b386c30d260b14265854719fd0c8e4ae8445064624dc24b8955080624fa24bc40f128e0fe449f43238646111644b895a86470c8c2dc841d0b2e15dc4ad4323926e1f8c4aa844707360c8c4ac88390a1a08d449f8859112a159c10085251a150c8e49b895507361f8c22385030a4624fc72d8c6d058a19b4228832305ae334c22a895b128e253c2bb84171cd50ebe2c0841101a20eba1c1c7331336110c3fd42919026110c4e8428d9af21834262424d8ada0ffc55d4015802a1fac00a824d0f9a14242b18ddd0dae1b3c32c828d116621f2146c8cd02d2232c6f982051055093600a87eb002a15ac46687cd04d614244488de083770ed40dd8252846b38a40d7c1791d0a23f411540158ade06bc28482350b0e1b5c32c85a5002a1c8a11ac1af127e11243f141af802a06bc42c82350a4a0a3211ac56f0a12161c36b86591baa20a20d7c015035d08ce3f68445089220520d7c89510b2149443f41958f92112445840158ade1424296801502f205a474282c305a606542c386cd0dae191c3418659035e1f6448989090892101c1e141958a121f8c49f89370892101c2e98900802b00540ca856f0a12161c36b865908ee08cc13588e5046a375443842358ade14242c386cd0a460822119c56f0a12161c36b86590d9632ec387871110321eec69c8523040a366c14881151219069e031805f1c5506563f18015127e11244ac8195109222d20cac7e31072188c291893f0892250c1628937074635dc4a38195126500560e4874910f6211400a89610ade14242c386cb0c821b343418647034e2694491821b1eb2093411982350706039c5c586350e42125a00ac8450ade14242c386cb0c821b34323856310321ff440a87d9080a111410d8f59049a08cc00a8235070603045c58dd7018d21ee3a4887b12be258622484471349257e13581a713c222d6291887f8a1228aa43dc8150ade14242c386cd0d061ff4222821f10f64224407844d0ff2206a3a4c9590e9225542b78509127e148c45a47498fc62554223856f0a1221242c386cd0d0624fc202893f043e167c3a4887f077a0eac2fe895a834f15bc28481a6928715bc28485870d9a250635786831c7a132a480c901078524ce2968a23043e1ec468d908f01f106ee2fe851c834f069c2c3416982f238a4294821f1d0a130c16880230376180c0f5816901623eca48dc2d10045243e294841b0caa0b4c77783a320ae3ec46de834a921b02a45134905814a0122481ce65150207b2167c1791c523a1411582cf07410e9e1d384631e4d24061618e8491ff3b3413048fd85a20e821a3c25303320d1a271c5291d42138a391cdd50e4620a2478c52310e123966ea884e91c7078455a48e18a8e385246ec3a1045506760ce8c2491af16fc7ee48d586022c02469c2031189019e2c180668b9302a42e448d181422a4a1a3c253068d0db6288836c832b119c0ca4789889a3fba129c4b70f1105961298164919f08e480f45c780ca171a31bc57d0c6d22fe0188d888213111c08448b5888a41aa250ca230941156e2ad8992915b07f483c48ab822a412a452c44d1481224e10e8f5e8813102445244c798fe131a448c52311e11fd662d8c6505f6) (q (ReplayFast.packedGroup 6 0x1a242928eed0daa360445c403d8512160c01e401b8032006c0288a65092608d428f80c5031501460288019003605e4062851f0c4a17ec0fe425390ee26320fec0c50a3e08cc0d989f10ad616143668683131a21dc16181ef878626b2028c019003605e4062851f103e05cc0e48051092639fc41c80831bd6354c0d084f70fd1014600c80c50a3e207c1148625051215fc3618a3f00a23d0401e4051962e2f9c6528f2b1931006e73d8cfb116e05e428c401987ea0064532822b1a0a08841298051086e3a1c00d81918aa61e2c7ff8191033621e43dd884f1056216c284856f1f1d006e00c822b1a0a2994028843704a63a1c2a985590036108428e85bd03dd0146129801914ca0fd41be84ff00a21fc44b8896911b611241d685751c2a07f44c8437d803208ac2ae84dd0c81014611582210aba15646828a6500a2212426a842106fa34aa129c0191a0a094c06f8a65003610842de88fa84a70064115855d1a0a299482786410a3e01440fec41d0b65014606f85530ab2157c27f85190a3e352484a80df0b760a840fe8d49083a08cc1fa805103de282421d82530a462784290845284a708cc33689a513c2125c26540198032181c359878d02ee1fec3af825300451fee00c86b30c0e006c2108069007607cc10a8081017e04e41b6478d9e420b52359c60702f2190600d8421018a16f43fd401b87ea006a303c019051213647e0803c80330fd400c86070b0614242108069007607cc3208215017e15cc3f8897112d2112472c46418c0e160c21085bd003214243fd43b184ce0ec2303c3f50d66190440e89cd13623bb446383ad0c0d190600c85bb083a4024726878b0aa6037c3c682a103e6085432085b301020bd406546b382d605e443d881d132227344d889ef15aa031422486b290f700642dd841d20121e2c2a980df0f1a0a846f586410b662db4065401990f6160c7e0842100d237ac3438018910f09c44468e4090fb0364123473384521cca0f7c0df0f1a0a840f9828703de020c306487b851200f243bcc99162e3d541898fcd195d2126827852b154a0df61be8f7a908b13a483b41038206424c6ab83a8907301a414d84210fcd20a641484a88ab7156c1a34185828a363c0a48141030a3ac2414c44b1e4d1a963f386a505351a4e28e8231140213643438692903f05240c547e984622d0c58b8feb0fd11fee3128cc28fdb03543cd44f7855e13da3f5c1db1c3d1fa6118842119322d0c58b8cc91f7632bc15687bf871a3f8a3d1ca650e93341406e80530e7701fc03e80b7050e0a6a271c22b0442341453284e3046a0b4421b80228e6713a4391ca6d1a0641da361c21d011229b4681418581260e341c58387031a2acc40f8185089a03e453946b989d229b2352c8c91cfd1a4e6f581770d4e0e02343c51f02f2281404981f300763f8a246c48d056205dc16a464183e6424c05f8927042a1ac47ee80f88c6f16ec39041e3852a23ea065c0cb03c5188e6b1829c8b8b0ab42e245a59dca0e022b9c5a50ae60c7c1888af48ae72c041898c5a86db1efc1b6412f8e7604bc74a8afa8ab701e404383a8899f1fa46218539195d0db65808c6f060e3192191c50d10ed0bee3208c56859f1124220881084333f8c75882a083df13f46a68d530abe08aa097ce4505f62bd2081c0931b650146097821914e100f6191803d020601440f782cf13e21444173857d17e50b3e0f7810300a220741fa82cf13e2338447a8ad51362159c22487ab05ce18342be836d099e0a6c06a8cef07de1a8c0ab855a899f354c0f3436d8ae608ac682855f12523b5c1338f12859f27c43d583f505ce18341678fdf03cd0b3e49e80d1001b062400641ef820601444d889cd07ee188a028c3f5059e34b42a98e7b1a8a3944697814900d200ec24981f300a20d140f78bd7095e10ac0978a72859f225c4f288971a5e26b41fb89c88207040c3d584cf082a18dc167816710f2231c1008c2d0f56105455c84c31cbe0db46048cdb142208842fe436d82fa0db44f84637899e040c20a87ab13e20b9c30686870c6e3b52343c415189918de55c87ab0a2e0b9c306857d03ce35347ef8ee10c51133e08189cd099e188e0d889e88c0f09b44d884491869174e2ba8eda899f1f5c4d844c58892099c61a41038b7634bc728841f112e351c41184ff0a2a32dc604803502060524034803b09262f340f98deb203e01441a08a07042a2ccc5b58c5718d6072401681131671040e2dd8d47104634bc626881b046632dc4d68103077a0eb44e441038d061a9408182a1171e04cc06e84891ec221aa081c6870c5e1a240b58ab703fa0a546f58bcd0fce2ccc0208103035a23c436f403d864600f41fa84c50f5620744c889b11c9211241fc89e9139a0524034803b03fa07cc2e981670c0e133c1a3460799ce3eaa267c7ab099e167c2ce86228ba726441fc89cd1c9227a43d583f513de2b5406282c5128227c435c86ef0c6e14fc47a83991e5a34e2262c3f50b7634bc6a28721092606ce0d9897112d20fdc4c1449382921f9c01d41b3836639e41fc89c08367379c4d2403d80362644249803d0ba631ca01ec4931572006c01e881d13621eac27f81b302ce1314034803b03e6130c72f84cf8a3a15f42fe8e6f101106ce27f84931572006c01e881d136211244e683ad098a06cc1de44c5898a11242b3899113d2) (ReplayFast.packedGroup 6 0x135433286231c2201cc68f8aad0e3635d413c82770ef618ac25640739b8e0aac7df854d0aae11dc4fd8073006e0a2433a84b1013603fc09e86010c2d011e06d85590456006400d840f008e019e0bc8066808f036c2ac822b0b3a15342ab801b0b7a006426a80471a3e188c039829f119235ba039c0d500e5036e00d814901b6006c00c84111f55036e00d85fb003601a408184df0036006411480db03e60a5410a807d017e05c40b3841101c6307c1f3829882e334ec2de8411063629ca081c01b0b7a330c00d80691a0a006c2de81e301b700ec00dc5cb0035019e28f8320808f2ab44fe8d631aa6036a00dc0191a5e006c532804702f205cc29680190b02087451f806702063dba033c05f00ce25ca081c21d1e3a008a023c019003629940238f6e80cf019403c808720820e02023c01b043a299400c80470a5235cc25a81770b8e15244b983b300c6017c03c808705ee288c70885b120820a841c080df04a6109c267840916820c74578817115b9011e10e8a6500320d640bd851f1db21d14112401b8036011c08180671a2a0e3423781c680cf14740f78cb7033e34540c28067055e066437340678702019c0bc904d09a9019e0c8806683df147468a818500323414115855d04423a1c26d8023007e0ba40c881c784320ea42d785b101660e1a0c8c3110b4a037c01c4103808e040c0c2c06300be288c21b8e370ab5040e00c801b05d60bb40238103045215243738185212608641d48eb10b6201fc14d8287034205ec69187f901f1061611482eb0342147c1ac817b033e057403390130621040e00c82eb11b9011e00d87bf0322011c68a81031bd606141c0419180be01945118437070238a43734185855e1b9c17881791ded040e28e8d151a0a08ac2d9855f114a0642023c01b003215f417682eb1fc623746f58229008e05e451f8b6c808f08a46f582ed1fc615f4023878d0bfa0e041d98d1e8197136428d40478452059c14c401b838e061428e8347046e071c0c28cb70a3a0314081804705aa068427180cb055a0fd40f7819f003627c20f7cef71fc5011e0628cb70a3a011c0cf806713e207bc00dc58b00361b320f7c4071fcd011e79080190a9e154428e80c5041a083c02390931fc641442778469058210fc1618c751d1a3adc2c586cd0d0607ba023cf2103b6083c1068deb0a5a153c11482bf091a011c2658ecd0d610afe00c8f73019638741ad85dd0f8a00fa081c2370452071c0c2851d196e006451f82bf004619740d083b307e6067c03382ad0196037c849829b01f2348c08143f39bd63bdc7f18eaf07010afe51f83b51cda3c842c283f308ea0a842d882bf200e2a2a23acdeb20a20e0211bc1c7030a3414115855f0aa63e841d087890a3a066c0c841c7803e01e40438a23086e38a40e3851f05aa11d20c2c0190afa0614312817702ba055c11b4185845606147ff4625845213da2d2c37f070216bc29685a51b81156e511855b086d181e1148a6c857f340414c84eb0ac2197429682bf06fd156e2968972884f1d8c39b87070eaa109c3a843f38ab60fca2e2ca230f6116ce115819b044228422c2c0df01aa0fba2adc0d907d113c61758ffe89cb15f430684fc89630444089863b1b9219c2190c0c50c490c6e25884a908ce3f4a18ac4e520250c46278831106420c5418d8b04855b3d541568a8f0b8913e680984f88a9305dc27bc15f004513c618884f1062e0c3c58a44f196120c7464a41fb83f60252033c0671085114e1c683a88623114c278831106262c5a278cb13063232ba271c067131d125e24b8ae889bf288c21b44d59bd63702265c36d007d13162a882c084eb09d477e449388d6124a17dc79105f508be65889c31686304c5f3811500ae00d4117449798060c1c603449381de31c223ac0cb007d114e64c8c91063e2c1a21dcff50f150df6434877310990a767e686b920710a6668085610cba12dc0bd425389b21e32117c09b1ae107f65f48b25039a2fea0c8c549105503c66148c2706022bb200cc01901e2062e673806881e3006431b81b3084203c467380530172133a078c0190f46006431b851f1cca1c8450384d709b24182028cf41139a26c41fc8990803721ac4278e5d10e1006600c801b007a03c40d9805114ca08ac68286a50aba088421b8185103e06440628e8709bd0616271851e81e316f4034803b0292124c0f98279042a01e40408c1f01e2112c23a4051807a006c00c823300a20614114818b02ee156c129822f03fa3bc479984da84a71fc44b8884111461e9446d899104da15d46ef41fd896a06cc500822f0e4613c426d82af1a063bea0c5c019003606143528051007a031440f418580a206cc01e8019030a07f42ad89f10a12094c799822f1319061601e821d00a200640d98a01003615fc0c28177096a156c6b9872307561bfc11786d90fe225a43d284c5121106160628c7280a3006400d803d0a3e147402886a509b2135c0bb84ff03662804119873303160a640c2889912e225a478b8990831700f428e851f02ee00640d98a010e66062c00d84d904660a74343889912e225a43d286b71305062e00c801b007a147c28e80510d4a136426b8177052a06140d98a010e6622642d9405189a605dc27f81b3140208742bf8d7307561bfc36c888d00a21fb4349829a80a308cc02889b11842221a028c3bd186a))) (q (ReplayFast.packedGroup 6 0x3efc4fb8665005a17fc04e40438b3e03b46d785590aaa15342ab852b0392188c16982d112063efc36489f3006a05440f686650e3600ac1b2804313fe046459c415186ee07744ff853913ed03b62aa859f0a5607240bc81eb1ad2180c1b88377150235d4556871b13ea1b2407684b10c66054433880330a7512c625886748c57145400c4625812a03e47bf427182f208aa00dc2711ab6299470587eb0035120e31288670f6e215c437844708ae373c37986a909060e6c41e86f10d9e225c315462590ce189442b462ba0f621ca312c3f71095188e27085ab0ac1151610f854485cb36d47dd42bd857a0b922fac3c905fa3f543338691081517ae1538d871e3201aa261c4c309b517761e285d5884611aa2e8c0ff166d171e00c801489e3007c27884f68b0b105c2c245b78aee2c9a2d4c4171c2616a4532821d115e3c740d045b38aee146226fc57709bd0a567cc8dce832f05e418841838eea0a5201bc03700ba36920b7c5af20c1053e0a7816f032e060a2d2c3ef07e20ecc68b459995f22bfc2128ae287bb0f7437143e387c60f74680458b8dba3ca454845858af216620d2c0fb045506066c6866107a206940c045818052012466480a1177115f67848d00857b2dc415e41e583ca084a2b7c4470c9d07be22581ef095241bc090455b8126290a2a4c5b91985151612d81f30fa114fe2b28567109514c62948cc08a032cbc56d8301165913f65718ba1060e2e7227acb2f15b60c1c59844f3806200dc57b44ef8d6237ea271cacb1bf607a226fc50f0b2913560bc8a64899f382c7ae825a8997145458c44b98a5612e40ba84e0849b09341ff85311a51022e2ce844d011512b61af84ac898f145483344c58a4a2252256c3b71c3a11347b3843286af00641ab86c0874f115403880eb0d31088e13883a70afe088a21fcd45083e006214fc21d053e1d9a1d2c5230f0d0a1e291828686af03441ab86a30312325a1cfc59d0e61003620880d106ae0b9c0068c96853f1af412340cd8efe03341208f4301c509be3de829e843713f419984f4840f249413288c480e303ac4ba402f802a1404256848d005e01c2080ca23003214b408084c4805f087c2cf8ddd0d9a1a0c3578233040e08ac2e2816b043600bc41d8edf135900be20283bd0a8e00ba10dc59f13a62b644f28edf1381081e00c852d0202423c2e241019446087c00c839f074a0eec57387de80e301c42468ddd0d9a040421f821b0d06081c844826e820300646ee86cd0d0608cc10d826f0d2e15ac41885231bbe249408086bf1231040620283b30f96105407b8ed7174611440808d2684df131c133891284371a5c4914207923a267c224869680e312b43e68ddd0da61eec24688151036148c38987110e1e00640e486d50d52174436682890aca08cc3fe866f080a37f467b8805058615f4173821b0fb209bc619880f05c601c41cc853f1eca081c4108e06843737743658cbb04363ba41d9880e898f15941198a18898b423c03844c18cb60712256c4ad098212fc7758ddd0d9a131424688bd088e087c2b588b1080a08ac0b588e1198913164468fcb116113066ee86cd097e3bac256826d1f9615947f6848d134912b63e484bf1dd63774369862f0ad6160c3dd816d0402206c66281a9096605f40f38805091a2aa440a448d8362006223ccee70b1503ee10f80fa88eb157c37f40178062005a234c2630a890b766e582dc888b098c23c40fb80c203ea21bc5710b6d086e543821b08a238c2215cad91329109e04f8b1e87e7024c32143a79ab61b9470583f2842b38441d3821487e73acc1204387829212ba1a8cfeb14690c865f78bff032e30920dec1bd09810c465328310863706246928ed911de033456543118a52005400c82d31a110c267ba8bee85db04dc434418f86d20e220b1c163098602140c742e989861be2167c0dd06a10b0603e8c7c845f131c166822e851f09ac14741d38402074a15fc50510f10836720820d1bc1086e2b7821b0ba90ab6131826b0f5d0a862888fd8853f3b3c4d2429b939a27a41fb89b085331d4c436885d07ee214214ac8170ffe0fdc40342878a06111211bc81d088e27a2117c52d14462ad42638ae703720da470e42259362112440e42198dd23ff4477404b939626bc1fb89e6804f009c025420f8ef20fec2028914841b15bc3e741ef84ba10ac68d41e395661f420e3c95d04d620720ddcaef1cfd06467648386831729b46818f0681b72b9406d8bc6830b2a845b18b99018217aa0b8c0931d81057e25d84c509e504f62a8854f058101d679d89a3135500460088309027a32541818c8c8023004403a8c91060a322209ec30f05fa3282081c2cf1342110c3ff40db86022f22039c8c704da2072023c789089a38cc011401b8eca0a6a00cc01b008e062c00c4047803616a4390401980360064023806794ca002c49e4047803600640338637008e421c029817700f21cec011821f0375019e00d80190512019c31b8e65018a147c39085af0b6201cc673800b02e6421c02981e9053601e405c873b1546008c10f80d702be038427180db1b621b9c1178c6f061e316a06dc08100fa147c06283f10bea39a43fa40739cca339c0f64067803636f402380530e4202e42d785b10f1a0e22023c7490037006400d840f01b615641158067008e036c2ac822b0b5a167400d85bd0032) (q (ReplayFast.packedGroup 6 0x2c61e788d0804f047c020815b176e37e460182e5016200c40df8b570226025c0138db521162fec0b28bfe804f010408f8077180e08a401341bf823e04d403e821d01a5056e03c808100fe0a045fe807d015e2c9405a8ae9062a3eec2ed8da9023e01fc70b848b0392072c5f48bfb02b6087c0df41d1897e1e3a09fc11f0aba154c2af807f0392072c0e8413580ee301c1e2813f180208e45748cc90bb219846c6902d18060f5c1f28c0916ae04d45ff4289a0de095621184311522301211cc07707ce301a113ca851721074616e8bfa827f0f1408f8077180e2ffc09f8c0907ae0f646018b5701c22ba40748d0d056104fe5ff813f07ea047c2a9855f00f2035c1f782af044e0e5c6ac413f97fe0f1408f8077180e2ba40e88bb705122d5c11c83e5180603a430e813f02222e4412a8d58827f120404b901d027d0a2603b8c0703a22edc2408315012e40ac09ac1d1176e044c1e2811f062a01dc60380971ff61b447c0822d000a2e446be8289026907461e2811f062a020403e807f015e2c947dd85d91b1a07445ab82b19f0242545c841d1823e08e40a28f34826b12043189034823f071403c8081023e01fc09a8bb705022ff40e88ae9062a10bc70b413583a22ba4012813518120c5403b8c07090240d42f1867f062a01dc60380970739074609a8c09023e0c5403b8c07012e01f405680b5164a2edc24081d118020ac407f8b9104ae0cce07c8c050846130454842b1815a2c9403b8c0703a2300409a8c09016a2edc2408315012e291c81485ec83a3074460180b717fa047c03b8c07010229f4157832b05de0f7425841d180ee301c05a8bb7026a302408f83150b9219ec33c8d9f0c7a36a40e8800905b207b61e780d716ad07460568b25016a2edc04b807d00d607b41c4413581c204d45928077180e0ccc601811f062a020403e807f00f22ba41728bb7092a0a045fe84dd07c6074460082b1180a288423883c50846285a0e8c079010201fc5db828117fa01dc60383f508a20c5404b82a503a23f3c27285e91b3e2872272c079010201fc1408bfd040213420e8c0250bb6178c6d4865f0cfe134403582c9073a07442b743e397fa2fa40138e0109150ac6158833d0dd90b965928ae9004a01dc6038315012e0b941f185e90ce619ec1ce84770582108c1c4c09700fa01ac587838887c70f141ec88d116ad0f6e0568ae91806025c54a433394fa020408f8333181a01dc29a8c0686670f5c19988451ab9047e1f1811e87ab0ccc1ed83d50e2d137603b8c07096314f460643e3981601dc603847f176e02ec1f142e5862a0b92013cae912ae009c5f44249801240d208fc11f038b2c9409ac0b1026a2ff2001c0310cf619dc6da88ab0006012209ac0770a72301a08fc077180e302c18a809700ae047c5ab80330236381208fcc0b012e020403f807909622edc05a811f15d200c40e2824917222ffc574802517fa0c5404b8fbb0bb636a409a44b180ae01dc6038c0b062a01fc0e288ab0062000457480b717fa109c217c1c9039e072c5f48ab317f5071618a8077180e025c0e2431580ee301c18a8c09063a10ba1c4c25718090c5603b8c07062a303418f8ae9016e14f45fe43158712020403c8a7d0962300452f813910120c52258c077180e0c4c217cae907cf02dc1f1c53917f90f7e18980e115d10e2603b80e1092d095e07f873f172108fe23e8c0a8417060405fc0d916ad01de05c8ae901662c94012809700ee02fc72a804901722ba401880b3164a015c05e8bb7012e1764105860102222e4205fc23f181202fc605849107ae1d5a05fc0bd176e04540598b2501722ba404b80bf17fa08fc6048077180200c45288db5153a30341a182571caa12c403c8a7d07120f541ed8d010c0e008a1c4ca7d20723f3415c82291a0d095e7dd8ae8847f025c05c80b3164a02f45db807718022ba40128317206a176c6d4820b14b62e42105c5db1b5202fc5fe80b915d202cc5928025012e2ffc09ac06d0396095c5fd4077817e2ff405c8ae9006202cc592802500ae02f45db809714fa01dc601838918120c2c81a85d90bb6178433086011b5218fc5ff81150222044c6058b9116ae08fc5f485cd039e04d44ab820a847f01e411f83c507ce0f7c16c82a30cb908fe03e807901a6233c11f84eb1a0210bc7844389817e2ff405c8ae9006202cc592802500ae025c19b838907c6381c6d484b1117e00946e684d905aa3c840e4806c8963015c574802512ae22fa1f1c0bd176e045460584910ead0e2605e8bb7071204540898c0b07b22d5a1c4c07701722ba40598b25004a015c04b88bf066e02e457480bf17fa01e46e6895709b2139420b851a80ef02fc05c8ae901662c940128057017a2edc04b808100f229f419282af155e344c03b8df907aa302c08a88bf0cba255a03bcaaf064a02fc05c8ae901662c940128057017a2edc53e807714ee2d5c08982af012e01e445f895707c6008a03bc0b915d202f45db8c09078a00c40598b2500ae025c03e8c0b08fa0454513807703db03fc21181eb81f22e420eec5650a461b1a0c2c0a5073a19ec6cf8db5205d05d632a801882a3352c00c411983320d7c82640ed8af616547298d46813b383c0c240438aaa010c0bc84dc808716b42ce859f0a5607240768daf008605d40ed84d903be237c54583891a3e0e645038a8313f2) (ReplayFast.packedGroup 6 0x2d5c84b8d0d0bbe3324057c0dd15d101b60368bb701ba009c0368bb701aa2d5c6038ae9199217646c6865b05122e447c083c5027501b61618027002e01b45ab812d01ae0d2c1ca83e508e501b6603802718121204054801705f201b45c88129122e0cca036cc07002e01b457480271812120417c80af078a3e0401f86051806193419a82e70816192460640af980e009c60484810152005c17c80af0cf60e72057c0271812367c7cf8c03072a29c45ff406d8186009c09980378082038a013cc07002e105406f80e101b22edc5748b57006e300c1938c011992176432d80af1816009c0368b90815f33242f1867f08fe1b72013c3951e1604a4602802708d901b666485d9022600c405480590c0100de0708ae90062037c5db80d916ae044c60380a9002e105446883d1181601b419e80371722016417c8da515d2367c6da804900121b1201bcae9002e0be47858c05006e36d47dd804f015b2c940cf8deb033501b606f8bb7180e038457480a90b1100fe687902c802f00fc09f803f01c202bc01f80d916ae02ec20b8971015a30041e28017054a01b200bc03f078a038457480ad180200a405080490bb6197c2ec865b07ea08cc16383ad077a1a0434680171806282460280bf172203ec060854b01dd030660183c507ea29f460583d31abe2a242b48d070e9902fe32d8d8d1426361c2ba83d2802f00fc0708ae9015a300401480a10092176432d80bb0302302c7278423089a2c3c7198c051e160d7c5c8802300b203040a68016817702b4600803f01c22ba401480df176e028406c8b5708420f1405780490bb23634368801303a201d2057c03f015a300400083df1caa114c60340758a3e0314606403f981202bc0568c0101762ba418b80bf00ea000400c8931029600fc10f802f130a1fcc09b8bb71b2604820a5c0af181224f411840bf815a02bc604823314f6006474289311b3a1022057c0ad1802000405780bf02ca301c029813b88d6108c5748cc90bb2196c5488c0507263d145778472817f02bc2c18c09015a300400083c51c2616ec6768c07061e02ec5748cc90bbe1a442058481176e048c0a540af8b06000460580bf1c2615e42d785b10b7601141e28c0b181202b4600800114fa00a418b813b176e02bc23d8c070322424c30440af9812302c1e280ad180200a418b813b176e102c06a868f16ae308c6c680ae827711f46ca9034817f160c60480ad180204ec05f8bb68277037406a8ae916ae0c5c1e58970817f02b4600847d0bea300c5048c05054e02fc5748029062e028402480ef0bb2108c32d8352817f02b460080d7141a2d5c60383cb061e25c2056c001026a300c05680bf1812069460583c90275069605f80ad181204d460182c3046611440b28c07060625c41e783cd078e2d5c06a8bb70902258c2eb83c082cb0e3c7b38f45025a1d8205fc135180602fc1ba8373015a03645ab80e115d2108453e816518160f444b8830d0d7630320b2c0bf000233b205fc0ad01be2edc06c8b57022603845748421026a300c603849711a20f4460580bf05aa0ad4763898c817f300c60380a1017e13645f48fc90bb636d46d48037180a0dc47858b251f6e2e4205fc535181902b605680e1015a0f1409a8c0315d202fc60380f3027f037c5db40f395d20ddc5928365180a001c1868c0d05520b7c5748099004a198c6d484d100d6072407f8253034a2e4205fc0ad078a04d460180f3176e234405f40f381be02b61e281351806302405d8ae9027e34340ad8c0702ca2edc00080f30159059618585c90cf6367c6da824905b1056e1bb8365164a00ac602413f8bbe0c2c0748fbb180e0ddc592413b92e20c2c0224135827604d4373413b855e1b9c00e808705ee39d41778c0d0a1e006449e80150f5504d6157811f8742066411540f38032364a05dc00100a502c607480b11a1a2edc057cf8120de2e42056cb9101aa3e045ab4077870217e46de406d98060a9c5048c04808b014c574402b8616001e0228fba800307140008c0b000e2edc08a8077180e11fc18a8097073a19f430e813b000e00ac5db4007823e08a403e807f010202bc59280b515d2009405d8bfd062a025c4ab8be91f9e073c2ed8da900d9000608f831500ee025c09a815b176e06fc0008c01000e2ba42c085d90bbe17bc30e813f172202b409d84770582108c0798bff01820592056c1351e4e02b4592815b023e0004600800707b60c5403b8ae90b02176432d807908462a4460282b7074104fe0008c01062a01dc0ad800715d216042ec865b00fa095407c40ad8002300418a807702b6001c57485810bb2196c5db807d01fe095c5c88c0501f2009e2118a90800f056c5db811f00fa02b459280070002300403b8c07015a2c9408f813502b62edc0df8a470bca17bc5ff88cf212a3c9c5ab833f172100060138ae900020384604402b823e01f4003c0ff044d00060138ae9015a2c9405b8bfd023e04d40ad8bb7037e0c5403b8c07012e01f4240802b01fe2e4409f80f7084e092c12c8001000e1ad45fd402b804e2ba408f813502b62edc0df8077180e28c430f867f047200ac15785c9180508e603b8c0702b62edc08f8135037e28c430c8da9004e2ba40568b25012e01aa0dfc11317fe05964678b56805702b4592811f0aa6157c03c8a7d00563d5c5f4402782b601040df802701c5)))) (q (q (ReplayFast.packedGroup 6 0x30240018477014a0c741ce4025809a012c01281351801009600180e115d201ac59280250132015c01880ad180e128c2488bb7181604540368c05054e02c45c880bb0be204c205dcc0506a6108c06040b181fe17aa036c003009a012c03640ad81c202860208ae880db1044504406b8002000c53e8d8f0a5a01ac1bd8c0680d70384574806b00823002035c04d064e04d2026c00301c22ba423b8c03009a301c24b8184809b012c601800301c2128c2488bb71816013460080d916ae0f44079404d8006128c5db84911816038457480a118060c04014804904161762025c41b00050106001847701f5009e66a8ae8802f044c6d683cf0026185a003cfbb013228da001c00700060dac0208ae901ba2edc00b80030662300c0708c0901ae2d5c1e78345181a001c032802714fa0134035878500da14144e38655009501b644b8cfb128a26fc09b880280d71ed414c885519f604dc419404d9e1e3aac26d89ed194632d42fe4041964a000c0138c01002e0be402084ff065e300c152804d00da05ac00b82f91f76176c6d48099004e3004016823314f6385c035878f039209b425f85271a762fec0e581a90c5a192a036c09917d2385c0b6878e809b005c001804105f22c947dd85db1b52001c1c58001009a009c600801700060cbc60182a505f23eec2ec8661068630247ea8c0b002e0be47dd85db1b52176404c8031004e30040168057000e000c1cc823314f6385c035878f039209b425f852702f6245c0a68d231722170407f80e71a6620b2020cc0d002e0be45928041000e0194013806d033e02b42618e170392084c728850913dd02b62828c0c80db30345928003000e0e2c013801705f201b405684bf1c2e072469d8bfb03962ff42848c0d0426394415f40ad85f23eec2ed865f01323004016806505f21e3c16582a3054a06646018867065a30241fb840510ae3c3c439406d85f22c947dd85db1b520004026cbe91c2e122c0e481fd17fa232414b4007800e013406c8c08809b009c600800701ae2ba4014801705f201b40268007004e300460282a70bb2196c056812d024a302c6c38b90815b176c32f80ad164a01b460682f70002001c06b802707ea005c1a78c0115d200a460282a705f229f405884c917d102c606b8d8f1bd60684114819f05c229b414c857b01a502b600380d7004e005c5748c01180a0be47dd85d90cb64122036cc05002e000c1978c03004e300400380d715d200a415382f901aa2edc81a85d90cc2196c7ea8e7706a617746054007980a009c6008003002e0be45ab800706860cbc1a28c0918062ba41e780291f3a199c3358d0d0bc63e0481a8a17172202ec5db400796ae3014003806d1811001e0138c010006005c17c80e1065a2ba460180b1000e02b47d240b18006005c1968c0301c22ba40138c01078a0f44605838f01623d145db40b19e56300a036cb570006005c1fa806d078a0f2c1e78c0b18060e3c1988f4501c501b65ab8c0500da005c17c80030662300c7ce86671a1a3e045c880dd176e044c80880c7045a001400b82f91f3a199c34886630cbe009c60082a7142e0b24211802f01f2102c094823e80db0fd460682f716ae009c6008003002e0be40008ae9069e00a41c6804d0bb236347c08b9101c604748378a791b2612841dd822f20990136574804d1f7602b2013c003002e0cdc19d8325004e2ba46018c0916ae0f3c0ad402780060d9400b8003064a300c19d8ae9066e302417c8c05004e04941bb8b25000e0f141e48f671815009e602801700060ce406a8bb7064a300c19d8ae9066e302417c8b9106ee2c9400380ff078a0f240c18c0b20ce06ea001cc07004e302409d8481176e03545ab8c07004e30240018c0b00da300400b82f9027e300c1e7814b06822ba405880e9084634347c08b91086205920a5cb57004e302409f8017180e04ec24082cf176d04fe603813b004e30242408bb70006302c1ca814b078a3d1209dc13b01aa2d5c0018c0b0276009c604813f078a0f3c60183951e8904fe09d80031816005c17c814b180604fc08b8b9120de245c2118165942e30120a5c0031816048c0368c01180e005c00082af06520cac1ca8c0d15d20bdc05280950e862e4453c8d93037a008a09fc0271812301c00b82f91a22004c2ec813f120a2ba209fc0dd027701b460080271812301c00b8bb702760cac06b8c03200a2d5a009c6611b1a0b6400980c68277301c5db80a900da300400b82f915d202fc5928a3d1f7502fe0548371180a0e7433d86791b6a18f481a804f80120d52001cc07004e302423d806d1802005c0018bb701aa2d5c09d80af07960be405f804f18060ca4606413b8796046c6c6869d212e11745c880bb884641ba027c0a508f6176434780bb009d02fe052811b1a2206046454003980e009c0368c01002e000c6048b57079604cc23d845105f2038c195834118060fc4606818110aa1a3c05dc50b0815000e60380a9004e302423d801705f2035c574839d0152000a036c0271812301c00b82f900da302c23d80bb176e02fc5ab80d715d203ee81d8cc8817f0454054847b079602fc22e842301822e448159096818303e40938bfe817f02a4350867d073902ee603806d1816009c604847b01aa2d5c1e580bb02362e44837842308ba037434f8ae91b6a332205dc06d1816009c6048c0701aa) (q (ReplayFast.packedGroup 6 0x144c2c94181941228cc1c04165876603e20b1c4d9147d056e1fc8e4682a322dc4d685bb116e384c4e488b70fae12344f2414b9312148c3ed88f7076224ba003c26f091a05441fd814b135205441fd856d0a12161c3668007127e1ff4135812882a3001c0a8815b128e2014058826b02521b320adc14b13890546246826e80d316f40a48069007607cc10a414b82960fec200815112d1052e4ca826f080e25c40cb890e800f001c0a583fb133e110c3fe414b900a110c4dc40078b0601440a5800707f626a40a8c6551359001e0a583fb046610f41fa80b107460d7449f89ad0ee200bc17c850905c6220c38e884f000e06520a5c8050892265209fca99199904ee043860d038504d642082011e0104160a8850f1fb5022e133844708ae15c404585650a461baa045c1350116099c08289ef13522a7c0a88958826b022c4f58267088e148c72589ac811704d409d813f0caa099c22389ad0ace2a7c4ad84cb011623cc36d85d2827f04d432a844716b2277209dc1350caa099c08289f0826b099c22384571b9e1bbc37986a9026a3df421b839b003208d4495888b0a4a3f2a09acdcf0dea19641fb83fd201600644954105888e115c082824c826324842d98cb8825b09a429386391cae3e22094c5651431001e1348006824b20dc09b87b8809f2fac027411d896a058a074c26901d1046e15b83910bce1b8208bc55f063504161ff852e81f73de40c740f38aae1c12074c5251581039e2dc840f018f248420e8ca717ae12ac50381ba8187167c4ea84f10045030620b8c4c817f16bc2ca40bb930a242c3f98939026e0a52058c5091bb902be13f8c24815b03ac49140a9a09a14c2052c99704d2075432840078d9a07fc003882e8143143c7ec409f8b52026e28c858481332e9c2e88bd080eb12dc270406d833a2bca035c37d107d013e1dd825a809b159436f87190d1238f2025c1b904e6097a024c04b0a46168428480488097148c4d440499e2e2712022c5091bba1b5c32c85a31181010616d8d670cd100fe7458544806f09bc14d403183be2a2a015c5231f1219446ea40298c5610ea013c509046628aa003c5270d9a1b4c36b86af0c7218bc32c870d03b206b46fa8029020a001a012c5251179005e3a7846a8027108c1b14003856e0e445048d13122e308c07c4001802630040008b570006301c06b80a08007000c0008b57002630040128c0901ae2ba418b8027007e2eda001c01718060e340008b57002630040128c09000611dc2ef8691005600c417783c501ae2ba418b840b006e1424606403780022d5c001801718060bbc1f0840f14fa1b8c114831100e900c601585db0cbe005c60182a305760ae40188c0d002630040008b570006009406b8ae90052302418b82c9097e33a403a8553197100c600180250026007c27f8d1d098601d2015c3a3000500060098c01004a3024000802b05f20c5c022402b818600ac5c88117006200dc5748bb7002e300c0098c01004a000c23b800100a60cc419a8c07181a02a40208b25005a03fc522404185ee014c19a8d1d0662363c742844f00ee27b415b87e50e2900de01280368063000c0008a7d0082302c24d8499180e0374574804900622c92020c02b1722009460490971a1a177c057803f80263004001800114fa33247dd8c07164a1294018ccc31b1d00ae0198013180200ac605811b00620374574803f0082301a01fc0dd15d2000c0a4811d14fa12943048b251f7602642ec8dd106ce3012018c02b004a030c00b8c03000600042548faf01c500ae0618033002e300c0098c01004a0004094891701f23014211805d00562edc071811300a60cc460380a91e1900ae0098c01000611dc24c80dd180e162c5744027805240d200bc2d700260094001800114fa005c5928d8f004e2d5c06b8e850a923cc403a40278002005c5928d8f0a5a000c22780251812004c60082fd05ae0f3c01389710746301c1bf834b007e2e4406e8917095d009e0128c09079e030c0008017164a363c29682d7002630040018a7d07e2117c23380f919b22e4401f8c06802f0094604801318020bf416b800308ee005c60383a300562d5c1e7897107e2117c233849901f22edc0138b908057004c60080d715d2026454a4027a0b63f1a00bc0251812004c60082fd000611dc04f8041073a2ba433d80d71b3e3e7c5ab4013804a30240018477000200c46018013180e0ddc592804b180a009c00b8ae91f7600ac2ef83c507920f3c30e8c0b16ae0e3c24c812d176e06ec7e38b9100c203dc13d8bfe802f009c0188c030096004c6038377164a0094604800308ee0cec06b80dd16ae2edc1e7809b002e25c407f8a7f07e2119c0f540278062300c0098c07004a302418580268097004c1b28c06802700c4601802518120c0c026867b0cee36d40258c0506e22c947dd8ae901ae03745ab8bb7079e044c009404d8062300c0128c090606000c23b804f009a2ba2027c0311806009460480d701ba2d5c8028bb6809b02941ce404b804a3024181800308ee367c6da8f9d079e07b45ab8ae901aa3eec5db80bf164900c6018804b15d100c60188c07064a04d2018c031164a01260128c09063a3eec2f1867f0132000c23b839c80630094604837706e2301c602804b15d2029418e80310cf619e46da863d009e0122025c001203100c61bb8c07004a) (ReplayFast.packedGroup 6 0x19e1098135186100c60188067043a21f2033c00b0b96019c0ab8031043a006435380d9048a3ff40118543208a0ae40af406f8056052a033c115006315fc007c98d000b01bc0188005001e021c17d812f0b96299410e801901b2037c06580db011202947fe80cd084215ec123829f02ae05842a1839f08ea23fc03380ff0a02077c79e406f80620014007808705f604bc2e58a65043a006406c80df01b6032c04480a51ffa09f406684211ece15ec123829f14c6055c0b0854301e20e7c23a80a711fe044402a84f3038207240ef85010c02179403740cd843a24f47b7815709ed032e03f80930751029606c80190112424c141408984821e6c6f84067973a2e6c1808ae28063329c5328005001e021c17d80d90b9604bc1bd801900ce1e6c7fe803109ae0d1a018c51f018a00c2033c087000a003c033851d0061021e5328005001e087475e800b010e035c0708ed90a3a0042043c21d0af617ca018cc5b11aa3192002c031000a003c10e80d70b96036451f857b0afe146c4c380888063001406b8005001e087400c85cb010e00c4159857b14ca0364065806701133194580830b18e500c600c8030810f08742bf82b3006329940cc84d91ffa0612002c00f043a0064002854d0af615fc01880891ffa08f451783f300a608ac065836d06ee0d1c3c68375010e1bdc04780cc811300142bf857b043a08ac0658c5100cf14241914031800a15fc0184005843a00643b382471ffa00142cf90451a0900163b3821d048e07e400c8ffd001e28bc1f98ebf1e86014c2e58a3f056604740cc84d500460d1c2b081171b0a282c6c7851d19720ea427e84fb09ea03fc00287c8801f006403382af1832022400787671ffa008a007c08900ce003c1578c19043a03442e587228113019c04480a5055e306410e801901a2408479983f30f05003e05282af1832087400c8053001e28bc1214089855e022405282af183200641f98766814b0abc511811f05a9022617882ef031224f2033c0670576087400f8021014a2ab435582b9051a0bd404080531f9a022453640a580ce0aec15c801f004208740c88a6d0d560a3417a8fcd0102014c044c18b0ae5021e00c852d09c5019e60c821d0032019c5198a691d7a172c0448ffd14ca19741f0802302ae091a033c08700a6020403382ee8113087467280a50485021e2b985cb0112146417982f1010e06061df8a64811315cc2e58c19043a006468384ed11de3b647fe83e10112042c0408d8f0301062e2bd84e90a39058625d802282a3378c0b0406980d20062085c1a111b9041e1da82e11d4501a620d806881d309fc79a803e816f34143f58ab481332484503841d081e0374029882901cd018e2cf821f1a0a23fc0ac84f68067137c2d781f4805b20d4412888e8013107c0a840058eee22b40e68bec8007399459b805300fe01f40408097017202dc05a8c6f1862018c07080d7000607240e7872f15662fda001c05517a22dbc089803318e6120459b8005013203e4001842318d2381c31e8da906a600248214005822629646d68005005a186c62d8d83202e4082052c3e12079018e6328053017231bc05a8bd101c231cc06b900516dd01760fb806305fe1cd202dc5170a3a13641a54059871a0f5414e405798fe189202ac0a500aa015c2c385090149015e2b580a480ab0154052802f0f3a02940cb80a5005e1b3431c879d0e5a149405283110e3e05ac07440558d9a18e402a8a6502d6015a02ac6cd0d5e016c291872d03360294284805500b2017410e8a6502e605ac26687a1096615fc2b0810708ea2e7a083c93b0045016e3668639014a1e740cb8a6502d61cb402bc05700b6149407481d704da1bea074c05700b6074a052c18b0e8e042c07487a9014a01640838133026e1cac20780e70e4e10f42258d970e51041e052826b00b2015c7d486510c22041a0cec5b9083a208a074c0a504d6015c02d82030c1603a2052c18b0e061bec08586fd03fe015c02d85250149042e0d687110316042c13587468217111c0ce818b00b2017402b81a50e8210a4085869a837716e480041ad8f52066c2a48794833b062c3a387a9089a066c2968cfd033a1c443ca826b026e111c55886150c261ab432b8293090d069609b8d431561067622687a9033614b467e87110f2a09ac09b84471562115c30a87810d5a06743ae839b0912100c3b7419d8ede159c2d3852321321e720cdcdc70555062e01e87a882171854085411581b20a7a088c111022a2e92018c19d13e2062c0cd80ed0b6216bc2bd859f043a29940b98a4d004638fc275803114ca05cc5268ed1194e08742cf857b099e091c01184eb048604ac7b784ac8337062c0ce89f10336006c1098eeb0f8e329c11988d3027d062e0ce89f114ca15ec00d8a4d0b3e087426a8177077e084c2678247048604ac06b80d905d213ac0c58c0f098e0bec23587ad026a30ba0cec0b1033a066c46986d70cb2006c0ce87c70516066a0cec19701621b340cd89eb1036148c10489ac8337006c4ad4195843e1212013c195005e072425f8a6502d634ec6ad8509033608cc01385270ad602c45158cc50d9a09942a38683041e0ef43e9419b839212fc457802e832b072442c85090466149c51540278a4e09b4013412d825a37d20c8c5cb1aa2014a0c7c19f0ae621020c2c2f718a1060e51d839514c2))) (q (q (ReplayFast.packedGroup 6 0xb628880c28057111429b8533140500a60228041112e01140208009129a0134291802b0aca0114020802910c2203447482051d223334147845108320a42015c04d008a00b4014843f010e03b42dc8233129a00ac4304087808a225c020404d808a0104016889713ad011602289de80830114020802d13b600644a88811134221942b2844920fd0106001802d0052010404383f90806026402689b5081e273a04cc853081e217a026c0030a0e000c16281310466148c02640878032000c0168029108e266c49f85070aca26742bb8cb904662694291839b1c69010600c8003005a01044cd893f0fee26742b2857719720e944d24041901e1124001804100520a1a020c019000a00b4014880b12960e0c0208133026e273c20e8099081e1f9c62640418032252c00288e7000626647d484510ca21a0c0ad83bd136a0eac2bc841707da03545e6402d846a027c02288630082040c00c802d10c6006410980030a1a27742878c308083006400180450052021c44789510a1a00b4292893f0ace342c4a6839b00822522043c045010e268400c8213000622a40ff850d1b3a2a9c287899c810f159c04387c31de6229a043c5671b3901160228029010e3bcc43f409f8caa2772043c5a1010d011604385230089021e05886cd0052027c4074045832e00a405081970146021c022894a8147065c01789d881430e0c43f409f9f96267a014c02913b202844ef880f04d6027c0178223129d0286407803d04d6253a04fc80f04ce2472014c09f20b202840cb81790146099c3ee80291021028e47c8029123d028605087c304ce2212050c26504da1f5204fc80f013e09b445d409f843e09c2046c521034e021e53281791c4a29940bc843f15aa0d5c024406f843e09840728dd8800701bc00180870b7210742cb854d0aee02340dd8978811b01bc04385b9083a165c2bb8019126a001446c89670fde1124135907d12e2026422c8b591b2e266448380e5026602263f385c2810f001400c808680c7087c20b8e130b621fe40314087926e021c13587f0810f0224043806f108208cc102813f199a041434540898f4a021c38580a100dd021e00c8935010e26242b289810a460a3c3f7408780322604043897108ae236449a889b0fdd021e043806f0b7624d43ad823312ce159c6ce81af1141021e83e806e8007021c00c8005043e121442080891312141404685191a0a000c0f2819e811b021c04684bd14460582046c08d00de15dc0438019000a087c24288410b56158449b8205013e34140f28c2502e203cc1ea8ec4813f01bc2bb85af0b2d02360378577017d02260438019000a087c242806f1bb62632043c52d0032084c09a8005003202ba041c019000a0052037c0050b8e2642033c5251111017e01284051841015615e89c8808712e47148022808316e426f4031889e010c3b4400f945e2ab2005c0550145001610e822b001e00c428e80410afe0874002800f09fe055c3af84e70df2002c0188991000e25a423c897a80170104018800f043a006402f84d514ca146c0b9800b09ce172c3558ffd19c1017e0208005043a017c6708a6502ae1af40c884f680bf210400c8ffd0e7a1c9410881ff1849010649e800f0062017c28e804100ce167c682825300de05dc35380a880df147c0074067843a003c018851d0afe090c00c83f3145e014c2e580f31ae6147a02fc005003225c40208031001e13fc02f8d0501760c442b6858713121b5c0138659111622743e0900b1101017e00280190062003c10e842104622ae4249851f02ee08646b9851c808300c400784d50a3d00c610e80190af600c426a804104863ff404f821d0af600c45328041048600647fe8173048e04ac00084d5001e001442080d7181e14641cf846b01de03e457f84ef1d310106653857b006201045118a6502e6087400585cb001e133c27380050df21aac0e4846b01de2bfc70b88ff03be2cd2020c03114ca002c2e5800f02e6087426a857b000a006402085af1a3216440d3851909ce1aac37c81b309250106018852d000a00c4532800b0b960104041821d02e6003c0478df109ce1aac4b8857b0df2006426a89890aca21042da843d011a01ba020c57b043a00640208def048901062bd80d90b2d00c600c8213000a00c400c822d0082092c6828d3b02f60d640a68001026a305463386271b4e06da020c005003204d4002803113122104043816d0032019c2bd800f043a08b45f68041048e2d6c35e81f909da0a0c7718c29021e03246174041806200144c48841010e05b45f68f210032019c51780530b960fcc02f857b001e087411d812b00022b2c60a81530112010450f9076808308b46149037008213ac1528c268113146400740878032019c002857b001e13fc420821d045a222c440808902d6021c6f986530c5a06a40be824702562b2c60a80a59716054c31a8db9030d0226002810c810f001400c813480cf00c42bd875880bf006400e805f1ffa1c94108817b1b2100c60028019042604d40188ffd184900c60028019026a084c54d81810032084c0028135043a08ac007857b000a08740bb84d30df2329c23580ef185d003e10e822b0062419400782f7068e0312007c21d001e001401890651082006455e800318e62c0403381c902e6021c61882050e7a24e430686ab1259021e6f58e17166d) (ReplayFast.packedGroup 6 0x1860568812808b01840414039811e34da00bc045144600e401182cd0bf2005c1b4407398c62e742128c5c809b11644e44003809a016c0018afa809b01cc5804015809a0054241408d8a5a01141c2404f843e013a045c123009101c60388c5f00a22bda038c07100ce2bea043c0931cde04ea041c0650085013e8068fc304c1005e0dc8093043e01fc0278edd0a8a180c0b9852d03d2023c1cc836b06f2087c1308a230b3e3f0c011802d0076114400b8edf12b608cc4f2821f1036042409b86ad090d01ee7b08bcd106e0bb43dc40759e6a05c41d4407380d231ba001c305000501c6181800280df0c040014069860e000a033c30b0005018e189800280bf0c7c001405b861a000a02cc3170005015e18c800280a30c74001404d8a1a000a025c423077101262118470808f108c07e4029886a00a2021c439005100e607a8028806f0d84014403186be00a2017c461005100b61db80288057112c0144027876600a2012c59d0051007e5118062803b0cb402c401b88e6386423840158a06000a008c3490022000a006c01d00b6006c0068029002a235a00dc01d0b42168c0068029009200c4225802700ae1e2400d80430742007c34282c305a61fe402883c2803b00ac00a804b00920134104865100ce3752006c049001a007401c8567002a012c147804c803b015c2d18423001a017c01c8049002a012c018805b009a00ac09b83a71d4a007432b86a91efa007c724802d006d0036006805b002a012c006802504d2012422085670cde19444cb802a801b0124006801d004e11042b3802b002a012c453804c804f00540b480568037005402586531baa00aa006c04d002a012c0e4804901d600bc00680471eb2191c32885331be5003602481c9005e11045ac80270846001420683a3001a12a402b846502f2006c1b18eee801b01242208b59001a009a017c0eb002a012c13184410ace00bc23482090d8e116c328864504a2093c0aa8ccd210a3d6a003c0070be9019e00381c680bf001c746405b800e3bb202bc00715a90136003881c8097001c4ae4049800e26c2023c00711e900e600389e88063001c3d5402f800e1e9a013c0071399009600388c6803b001c4944015800e00540128029004e24a440e801d13d200bc4d88567006201ec47a4031800e005400e89e9005e009c494802500522074075826700321eac2b3860f076211444e6840d14ca05cc31485f6803b001c013892908ee0072017c00700622b52013c007004a009c11188f4804f001c4d880071a0a009c4f48015004a00a43d5806f0fd609d401c40278e020052012c0070b3a00543d585fb004d00760038019002a007415089f0802b001c00c8025125200bc02380150039011e003801f005e3c6c11289b10032231c012892904ca1eac53280570afe0d5c0bd80d901aa035c3ac89cd0b9609dc725857d13d216f4231402f800e05d44f84025800e009424689e88057001c43c4025800e1eac0128007043e167c11589f10f2e1b640b285fc804b001c4d88007139a0eb41fb800708ee01cc11b8eed1869007600389b1000e08dc40e826713de077434a81290dde27a404589cd00e200a41d9801f082a007200fc00713e1007600382e71dae34fc2288d3911e9006e29482d100e900562de8910800f005400e8006802b006c00a82330a12007c01786db040e083200fc007032e26b400a80070a12158c6ee86cd003e168c40d88c51fda279200fc2330ac619bc0128e270b3e020c1888c3305a600a408c8ac88037007c04180070caa006c1888177032e005405886cd0d0608cc2b1888d0cde017c6108621008e00a200fc0070a52001c00a801f087a065c04180b10d9a158c32a844d005200ac3e3866e805700946198c20803f001c0cb80b10d9a160c00a8563046616fc730874b0cde017c01284c50056019a007c59f001d005600a802f000e160c294844f003e020c32a82d320ae0e8c24e8dbd1a3e0d3420d805a802b0054017c197000d005622580070b3a14a40178aa5002900be0038083075e243a00fc311000f001c00f804b005e012404181b10ed9012e0178509009628ac00384491031012e00389a88093001c40c8233000e1424515826d118500be775801f800e14242c18ddd0d9e1e7c4d4801f13c230cc014802782160084013401f800e206404183a3089e001c4d484490f3e158c3f0801512b21c7444f80210096012200ec6550105001e00e802f01621b34003871d0b8a1c4c3b88739011a10b2003c02f016200745328173010614b42c1801f059a012c0038e1d0746009a003c0070d9a1a0c01486210855012e44980d10d45009e7ee809f0b7d0076013804b005e142411684bf0b06020c532835902f634ec000801d02ba029460e85170afe021c0f38c1b00d206d201dc4330051009e013804b005e02c43658cbb097e020c532803b02f609e413b801d0156338c1c3404b81621b5c32c86cd009624fc3fe88b1025a213a025c02f14ca05ac28480b10d9a1abc25f88591dd613347e585410f92173c3f1400d8292001467086c11ffa003201cc01902160b3407c852d043e3414130804b0d62077c1b480fb070200e41ad804c813f00640118047059a040204cc8990696000a02ac27f00a9021e1ac860d0435015e10e8a6506b23b62026c14502820eec02b4045889a00a2020c12f0005)) (q (ReplayFast.packedGroup 6 0x3e001800b002201b40078de30001005e0068003001600945794015801a000c0058af3002e311c00a8021188a009602c80c080430034001800b15e6005c623801508de006e62580510181005e006801103260004001800b15e60064003806700de01a46268c4b14c601b420b806a802b3ccc7e6801518890046006801b0006002413f808f010a004410f8d1b002e225c00fc9c9000e27943eb89ac802f0034001800904fe087c6828025000e15e401390991a0219745148e3f002d000e00c800304fd006e006801b156a341400181590372107c44b817b189a426400f401b801a024c03f80070042002c579801b189a105c1d48c4b00c601a46228139188d00860068011004a023c042841f112e313400f857920fa009c2d880f7008600c432e88dc803f023c0038039189e27241e580d316c5006e049807f000e002c1d48af300a2312a00ac0631895004604780150036024c0038049189e00440098709008e2f145cc800d000e013420b8c4d08fa018200dc08f1f86170a008c00d0026024c03f8007112e000c0058011075209fc5798c4b00c6017c0348c450042314200ac01304fe087c7e18d1a802700f40064007801a123400d840f083a32e42bb80070006002c13f801e800f003420785b90052001c01580dd018d001e006892100520d141a08335005a145400a8cb90a9a10742dc8477189a311c6228007189e330c22780771e420e4c0094029801a00b4246801b002a32e42bb8cb70a9a00a4000806d03ca1daa014c44f001a32e42a685b9198600342dc8015091a32e4016804f1242145429f802f0052012c2a68abf0cde194420780c7026615dc4138db7106d00a60068cb90aee103c7d8854d0aa2107400a85b90056031c01b85b51a762ad453c802909320dbc04c4037801a103c2dc802b018e051c0a180650036005465c8577196e1534246810b0b6a00dc0f281e103f500be006802d091a248428a8cb90ad215342a8841d002a103c2dc803f089e031c0a18147157e013c0208045008600ec24c802f1676025455a81b91a7501060258040809f00342a6859b0f32238c2da404b8882110c3d94041801a14fc2dc83a31e26129a01fc00d005a123400d8015197215dc65b854d083a103c2dc8001189201b46e281e5016e39fc2da8a79091e3d1c015402d801a248428a8015197215dc27f85690a9a107420785b9005a16d4063852101ba0e8c2538451135a27ac40d8449007e250466b403f801a16e416180990306330c790402d801a006c246827f02e23cd465c85531242107401581ef009e281c02e4021942a311a00fcaf3189a019c02c8c471e66311200dcca7001900560ce800c802300340018005002215e420b907d0b5e08ac2af855d044200541f683e91c1a3a1c01184e105d6026a00ac00d0022105c00580190036038c06780150ab6012200dc0910115005600680110456157c20b8579001600642e5800501aa0f9406780490126021c1c78e6f00e201ea008c003001600642e5800504fe17540088c4f08b2115442a4011801a0c240078a1119b607c40108577009639ba007caf317de068c612400b9d7a014c006800b1cca006403c800f002215e4207841720fa16c400a80d71f4e16941f68a6d02ce0b540b74015801a000c03e80f7081e15e4040807900360124013801501ae169200ac2b70742046a008c00d016a020403e80110eae29bc01580e68023038405a807d1cca001400c800304fe12a406b80f7002a0044504809c802b001400c800304fe2f52008c0050032000c13f82bd1c1e2002005c00d0b0a24840018019000a035c070805319f202043ab82f500a9000e00c80051446087c005801f0456000c732805301c201f405c83470022346c7e1877d1cd202343c64003801a002c10f8019000a000c00a8121017a24846c940158006003400f800b0b3e00fc00a859506ce04f4490821f0456288c00c80050046056403a8ab4802b0034016800b0032001451185b900ea31441a38014807f0034016821f0456288c2cf8019000a00fc2dc909300ea034c55a876102b21634275402d801600b201fc37506e63982016c5850019000e00f800b005a000c632402d801600b4001801f15ed00b600f805b00be317a00fc00d00161614006821f0456002c00c8005032a288c00f857705ea3ccc7e6808100a600fc0c7401f8b3e1e4c836400b801a087c2cf8019000a007c2c7822b082e002c83b8723012605643e8400b801a022400f80df01c2001400c821f01b2167c115858f02c606540008591144601040418d1b1a460974011800b06ce00b42cc806f00e5020e006801f0b3e087c115858f02c60384020808901be001400c80d9032a0004544800b013e020c579409f801a007c20e8019000a01d2005c019000a2d9457a8bc718b2314c08983d10016309c0748c448113003400f821f0b3e08ac2c78a230ac218342698518810701bc623401f801a087c2cf8019000a020c00f822a8107087c00c8005045602240bc84d7013e020c0f1409f801a087c2cf8019000a028467e4089813e0222050c1ef093e1d8204fc13100190226006821f045600640028a230b3e020c3e881591a7635ec01180890b2e058c71f85b11515022610f85510a9e33a200fc0890af2007c06785191a36059451c408981ae03546b08088810701fc384805301c5) (ReplayFast.packedGroup 4 0x340008005112e007c0068001000a3c3c28986c08003003400080030022004c44b8ffd050a09fc69a81271a0a348c0118107003d000600680030022001c555800b032600046828013083e08cc831800906422f74184400990d220dc156886f024a286a000c00d0016005c4e4800f000600440008009083e313400a83f7184a081449f4009801a00240014001801a002c00b800f0022064c00080350006001c475817f0012001c4a98205184a37142ad8217207e084c0ed8473012e2f140e48c1715be313a00bc00f0022002c0c980010006001c4f2800d08263c3c697801500da281c06e81aa802b298c81f81aa801f21d4005c00d112e000e0088151001e000c008801700323114006800b15e6172c00a8aaf06ea311c1b9806700b6313435d8c508033000c0058af30b960164037806300ae31346238c4b18a208a400e40178002002c5798019000e005c622806f00c6311c625838d14c60ea40598024802f006400a8a6306ee009200ac00b15e60064625805100d2313462381390ab60faa007c00d0006002c579801b001a004400a8003002e311401080010aee002c2e58019000e298c1ba837306ee25cc0078025004e143c2db84b511fa13e2013c3771656002c579878d03920d42012cb2b184a053c5f74021801a378c0c680330ef9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25995 : (runProg 6 (evenMask 217) (s25995,get4 s25995 0) p25995).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3958 := (m.poolC true [52] [2, 4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 27] [57] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [27, 33] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h31 h55 h56 h63 h64 h74 h76 h84 h90 h92 h94 h102 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u73 := (R u90 (R u76 (R u74 Z469 74) 76) 90)
  have u78 := (R u90 (R u76 (R u74 Z478 74) 76) 90)
  have u66 := (R u90 (R u76 (R u74 Z480 74) 76) 90)
  have u106 := (R u90 (R u76 (R u74 Z482 74) 76) 90)
  have u12 := (R u76 Z546 76)
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u119 := (R u55 Z2825 55)
  have u53 := (R u63 (R u56 (R u55 Z2827 55) 56) 63)
  have u51 := (R u63 (R u56 (R u55 Z2830 55) 56) 63)
  have u39 := (R u63 (R u56 (R u55 Z2833 55) 56) 63)
  have u23 := (R u63 (R u56 (R u55 Z2834 55) 56) 63)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s25995 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5022 u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u56 Z1195 56),Z5988,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨Z2250,(R (R Z7589 u28 28) u92 92),Z2250,Z2250⟩,Z3427⟩,⟨⟨(R u71 Z322 71),Z5223,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1602 u127 127),Z6420,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨Z2472,(R Z7789 u31 31),Z2472,Z2472⟩,Z3707⟩,⟨⟨Z655,Z5523,Z655,Z655⟩,⟨Z1822,(R (R Z6846 u28 28) u92 92),Z1822,Z1822⟩,(R u56 Z2677 56),(R Z4066 u78 78)⟩,⟨⟨(R Z938 u23 23),(R Z5688 u51 51),(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u102 Z1972 102),Z7273,(R u102 Z1972 102),(R u102 Z1972 102)⟩,(R u121 Z3060 121),(R (R Z4607 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5061 u84 84),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z6068 u31 31),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R Z2289 u106 106),Z7663,(R Z2289 u106 106),(R Z2289 u106 106)⟩,Z3488⟩,⟨⟨(R u7 Z339 7),(R Z5253 u51 51),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1658 u92 92) u94 94),Z6512,(R (R Z1658 u92 92) u94 94),(R (R Z1658 u92 92) u94 94)⟩,⟨Z2497,Z7825,Z2497,Z2497⟩,Z3754⟩,⟨⟨(R u71 Z739 71),(R Z5567 u51 51),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1838,Z6941,Z1838,Z1838⟩,Z2772,(R (R (R Z4176 u53 53) u84 84) u117 117)⟩,⟨⟨Z980,(R Z5766 u106 106),Z980,Z980⟩,⟨Z2061,(R (R Z7357 u28 28) u92 92),Z2061,Z2061⟩,(R u62 Z3191 62),(R (R (R Z4695 u51 51) u53 53) u117 117)⟩⟩,⟨⟨⟨Z141,(R (R (R Z5134 u53 53) u84 84) u117 117),Z141,Z141⟩,⟨(R Z1388 u92 92),Z6216,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u62 Z2354 62),Z7727,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3572⟩,⟨⟨(R u1 Z398 1),(R Z5298 u51 51),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1706,(R Z6576 u31 31),Z1706,Z1706⟩,Z2561,Z3832⟩,⟨⟨(R u76 Z790 76),(R Z5615 u106 106),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1860,Z7029,Z1860,Z1860⟩,(R u57 Z2939 57),Z4439⟩,⟨⟨(R Z1072 u117 117),(R (R Z5798 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z2161 u10 10),Z7440,(R Z2161 u10 10),(R Z2161 u10 10)⟩,Z3317,(R Z4925 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5167 u51 51) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1498 u94 94),(R (R Z6312 u28 28) u92 92),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2429,(R (R Z7750 u28 28) u92 92),Z2429,Z2429⟩,Z3642⟩,⟨⟨(R u76 (R u74 Z587 74) 76),(R (R Z5468 u51 51) u106 106),(R u76 (R u74 Z587 74) 76),(R u76 (R u74 Z587 74) 76)⟩,⟨Z1793,(R (R Z6754 u28 28) u92 92),Z1793,Z1793⟩,(R Z2611 u122 122),Z3875⟩,⟨⟨(R u65 Z851 65),(R Z5664 u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1908,Z7245,Z1908,Z1908⟩,(R (R u121 Z2964 121) u122 122),Z4506⟩,⟨⟨Z1109,(R (R Z5839 u53 53) u117 117),Z1109,Z1109⟩,⟨Z2230,Z7469,Z2230,Z2230⟩,Z3357,(R (R Z4986 u51 51) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z5029 u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u56 Z1202 56),Z6004,(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2259,(R (R Z7593 u28 28) u92 92),Z2259,Z2259⟩,Z3443⟩,⟨⟨(R u71 Z327 71),(R (R Z5231 u53 53) u117 117),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1606,Z6436,Z1606,Z1606⟩,⟨(R Z2480 u64 64),Z7799,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3713⟩,⟨⟨Z676,(R (R Z5528 u53 53) u117 117),Z676,Z676⟩,⟨Z1826,Z6861,Z1826,Z1826⟩,(R u56 Z2683 56),(R (R Z4082 u78 78) u106 106)⟩,⟨⟨Z958,(R (R Z5694 u53 53) u117 117),Z958,Z958⟩,⟨(R u102 Z1976 102),Z7296,(R u102 Z1976 102),(R u102 Z1976 102)⟩,(R (R Z3094 u28 28) u64 64),Z4624⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5069 u53 53) u84 84) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R u74 Z1322 74) 90),Z6084,(R u90 (R u74 Z1322 74) 90),(R u90 (R u74 Z1322 74) 90)⟩,⟨(R Z2319 u61 61),(R (R Z7690 u28 28) u92 92),(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3501⟩,⟨⟨(R u7 Z343 7),(R Z5269 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u1 Z1672 1),Z6528,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2502,Z7833,Z2502,Z2502⟩,Z3762⟩,⟨⟨(R u71 Z746 71),(R (R Z5582 u53 53) u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1847,Z6985,Z1847,Z1847⟩,(R u126 (R u102 Z2815 102) 126),Z4223⟩,⟨⟨(R Z992 u28 28),(R (R (R Z5775 u53 53) u106 106) u117 117),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R Z2081 u120 120),(R Z7367 u31 31),(R Z2081 u120 120),(R Z2081 u120 120)⟩,(R u126 Z3195 126),(R (R Z4715 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5150 u84 84) u106 106),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R Z1392 u92 92),Z6252,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u62 Z2367 62),(R (R (R Z7735 u28 28) u31 31) u92 92),(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3596⟩,⟨⟨(R Z518 u12 12),(R Z5426 u51 51),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1735 u38 38),(R Z6592 u31 31),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2576,Z3854⟩,⟨⟨(R u76 Z803 76),Z5625,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1865,Z7186,Z1865,Z1865⟩,(R u57 Z2947 57),(R (R Z4456 u53 53) u117 117)⟩,⟨⟨Z1076,(R (R (R Z5807 u51 51) u53 53) u117 117),Z1076,Z1076⟩,⟨Z2194,(R (R Z7446 u28 28) u92 92),Z2194,Z2194⟩,Z3322,(R (R (R Z4933 u53 53) u78 78) u117 117)⟩⟩,⟨⟨⟨Z268,(R (R Z5173 u51 51) u84 84),Z268,Z268⟩,⟨(R u62 Z1515 62),Z6328,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2438,(R (R Z7757 u28 28) u92 92),Z2438,Z2438⟩,Z3649⟩,⟨⟨Z606,(R Z5483 u51 51),Z606,Z606⟩,⟨Z1802,(R (R Z6808 u28 28) u92 92),Z1802,Z1802⟩,Z2647,Z3879⟩,⟨⟨Z859,(R (R (R Z5668 u53 53) u106 106) u117 117),Z859,Z859⟩,⟨(R u102 Z1953 102),(R (R Z7252 u28 28) u92 92),(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z3018,(R Z4562 u106 106)⟩,⟨⟨(R Z1126 u94 94),(R (R Z5848 u53 53) u117 117),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2236,(R (R Z7491 u28 28) u92 92),Z2236,Z2236⟩,Z3375,(R Z4994 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z5034 u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1229 u84 84),Z6020,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u76 Z2275 76),Z7627,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3452⟩,⟨⟨(R u71 Z331 71),Z5241,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),Z6468,(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨Z2485,Z7808,Z2485,Z2485⟩,Z3729⟩,⟨⟨(R u7 Z707 7),(R (R Z5546 u51 51) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1830,Z6867,Z1830,Z1830⟩,Z2695,(R (R (R Z4107 u53 53) u78 78) u117 117)⟩,⟨⟨(R Z967 u84 84),(R (R Z5703 u53 53) u117 117),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2016 71),(R (R Z7322 u28 28) u92 92),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3114,(R Z4654 u51 51)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5111 u53 53) u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1361,Z6180,Z1361,Z1361⟩,⟨Z2336,(R (R Z7695 u28 28) u92 92),Z2336,Z2336⟩,Z3517⟩,⟨⟨(R u71 Z363 71),(R (R (R Z5273 u53 53) u106 106) u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u65 Z1692 65),(R (R Z6544 u28 28) u92 92),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2506,Z7849,Z2506,Z2506⟩,Z3780⟩,⟨⟨Z754,Z5591,Z754,Z754⟩,⟨Z1851,(R (R Z6996 u28 28) u92 92),Z1851,Z1851⟩,(R u56 (R u55 Z2881 55) 56),Z4322⟩,⟨⟨(R Z1044 u23 23),(R (R (R Z5784 u53 53) u106 106) u117 117),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨(R u57 Z2095 57),Z7388,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u126 Z3202 126),(R (R Z4908 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R Z5155 u84 84) u106 106),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R (R Z1471 u31 31) u61 61),Z6272,(R (R Z1471 u31 31) u61 61),(R (R Z1471 u31 31) u61 61)⟩,⟨Z2401,(R (R (R Z7739 u28 28) u31 31) u92 92),Z2401,Z2401⟩,Z3615⟩,⟨⟨(R u76 Z529 76),Z5445,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u102 Z1744 102),Z6648,(R u102 Z1744 102),(R u102 Z1744 102)⟩,Z2589,Z3861⟩,⟨⟨(R u1 Z817 1),Z5630,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1869,Z7198,Z1869,Z1869⟩,(R u121 Z2956 121),Z4484⟩,⟨⟨Z1090,(R Z5818 u51 51),Z1090,Z1090⟩,⟨Z2207,(R (R Z7451 u28 28) u92 92),Z2207,Z2207⟩,Z3335,(R Z4967 u78 78)⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R (R Z5179 u53 53) u84 84) u117 117),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1580,Z6360,Z1580,Z1580⟩,⟨(R Z2451 u127 127),(R (R Z7763 u28 28) u92 92),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3663⟩,⟨⟨Z620,(R (R Z5495 u53 53) u117 117),Z620,Z620⟩,⟨Z1814,Z6837,Z1814,Z1814⟩,Z2659,Z3883⟩,⟨⟨(R Z888 u26 26),(R (R Z5676 u53 53) u117 117),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1957 102),(R Z7258 u31 31),(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R u63 (R u57 Z3030 57) 63),(R (R (R Z4576 u53 53) u106 106) u117 117)⟩,⟨⟨(R u71 Z1161 71),(R (R (R Z5864 u51 51) u53 53) u117 117),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2240,(R (R Z7524 u28 28) u92 92),Z2240,Z2240⟩,Z3384,(R (R (R Z4998 u53 53) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z5043 u53 53) u78 78) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1234 u84 84) u120 120),Z6048,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2285,(R (R Z7645 u28 28) u92 92),Z2285,Z2285⟩,Z3470⟩,⟨⟨(R u7 Z335 7),Z5249,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1652,(R (R Z6493 u28 28) u92 92),Z1652,Z1652⟩,⟨Z2489,Z7813,Z2489,Z2489⟩,Z3739⟩,⟨⟨(R u7 Z720 7),(R (R Z5555 u53 53) u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1834,Z6881,Z1834,Z1834⟩,(R (R Z2715 u84 84) u120 120),(R Z4154 u84 84)⟩,⟨⟨Z973,(R Z5761 u106 106),Z973,Z973⟩,⟨Z2030,(R (R (R Z7353 u28 28) u31 31) u92 92),Z2030,Z2030⟩,(R (R Z3121 u92 92) u122 122),Z4666⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z5123 u53 53) u84 84) u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1379,(R Z6200 u31 31),Z1379,Z1379⟩,⟨Z2346,Z7714,Z2346,Z2346⟩,Z3528⟩,⟨⟨(R u71 Z367 71),(R (R Z5281 u53 53) u117 117),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u65 Z1700 65),(R (R Z6556 u28 28) u92 92),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u121 Z2542 121),Z3827⟩,⟨⟨(R Z779 u12 12),Z5596,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1856,Z7009,Z1856,Z1856⟩,(R u56 (R u55 Z2888 55) 56),(R (R Z4408 u53 53) u117 117)⟩,⟨⟨Z1051,(R (R Z5792 u53 53) u117 117),Z1051,Z1051⟩,⟨(R (R Z2131 u73 73) u106 106),Z7418,(R (R Z2131 u73 73) u106 106),(R (R Z2131 u73 73) u106 106)⟩,(R u126 Z3302 126),(R (R (R Z4916 u51 51) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5160 u51 51) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1490,Z6296,Z1490,Z1490⟩,⟨(R u63 Z2413 63),(R (R Z7745 u28 28) u92 92),(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3619⟩,⟨⟨(R u76 (R u74 Z576 74) 76),(R Z5449 u51 51),(R u76 (R u74 Z576 74) 76),(R u76 (R u74 Z576 74) 76)⟩,⟨(R Z1787 u39 39),Z6680,(R Z1787 u39 39),(R Z1787 u39 39)⟩,Z2602,Z3866⟩,⟨⟨(R u65 Z843 65),(R (R Z5639 u53 53) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1897 u39 39) u53 53),Z7236,(R (R Z1897 u39 39) u53 53),(R (R Z1897 u39 39) u53 53)⟩,(R u121 Z2960 121),(R Z4494 u51 51)⟩,⟨⟨Z1102,(R (R Z5824 u53 53) u117 117),Z1102,Z1102⟩,⟨Z2222,Z7461,Z2222,Z2222⟩,Z3351,(R (R (R Z4975 u53 53) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u71 Z318 71),(R (R (R Z5188 u53 53) u84 84) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1585,Z6408,Z1585,Z1585⟩,⟨Z2458,(R Z7778 u31 31),Z2458,Z2458⟩,Z3690⟩,⟨⟨(R (R Z647 u73 73) u78 78),Z5513,(R (R Z647 u73 73) u78 78),(R (R Z647 u73 73) u78 78)⟩,⟨Z1818,(R (R Z6842 u28 28) u92 92),Z1818,Z1818⟩,Z2663,(R (R Z3958 u53 53) u117 117)⟩,⟨⟨(R u90 Z908 90),(R Z5682 u51 51),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1965 102),(R Z7263 u31 31),(R u102 Z1965 102),(R u102 Z1965 102)⟩,(R u121 Z3047 121),Z4594⟩,⟨⟨(R u71 Z1172 71),Z5972,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2244,Z7557,Z2244,Z2244⟩,Z3390,(R (R Z5014 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5024 u51 51) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u56 Z1197 56),(R (R Z5989 u28 28) u92 92),(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨Z2253,(R (R Z7590 u28 28) u92 92),Z2253,Z2253⟩,Z3428⟩,⟨⟨(R u71 Z324 71),(R Z5225 u106 106),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1603 u127 127),Z6424,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R Z2475 u64 64),(R Z7791 u31 31),(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3708⟩,⟨⟨Z666,Z5525,Z666,Z666⟩,⟨Z1823,Z6856,Z1823,Z1823⟩,(R u56 Z2678 56),(R Z4071 u78 78)⟩,⟨⟨(R (R Z940 u23 23) u51 51),(R (R Z5689 u53 53) u117 117),(R (R Z940 u23 23) u51 51),(R (R Z940 u23 23) u51 51)⟩,⟨(R u102 Z1973 102),Z7274,(R u102 Z1973 102),(R u102 Z1973 102)⟩,Z3071,(R (R Z4608 u53 53) u117 117)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),(R (R Z5063 u84 84) u106 106),(R (R (R u65 Z34 65) u66 66) u73 73),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R u121 Z1274 121),Z6072,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2295,Z7680,Z2295,Z2295⟩,Z3489⟩,⟨⟨(R u7 Z340 7),(R (R Z5254 u53 53) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1659,Z6516,Z1659,Z1659⟩,⟨Z2498,Z7827,Z2498,Z2498⟩,Z3756⟩,⟨⟨(R u71 Z740 71),(R (R Z5568 u53 53) u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1839,Z6943,Z1839,Z1839⟩,(R u62 (R u56 Z2783 56) 62),Z4206⟩,⟨⟨Z982,(R Z5768 u106 106),Z982,Z982⟩,⟨(R u102 Z2067 102),(R (R Z7358 u28 28) u92 92),(R u102 Z2067 102),(R u102 Z2067 102)⟩,(R u62 Z3192 62),(R (R (R Z4696 u51 51) u53 53) u117 117)⟩⟩,⟨⟨⟨Z157,(R Z5136 u84 84),Z157,Z157⟩,⟨(R Z1389 u92 92),Z6224,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u62 Z2358 62),Z7728,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3579⟩,⟨⟨Z493,(R (R Z5299 u53 53) u117 117),Z493,Z493⟩,⟨Z1712,(R Z6580 u31 31),Z1712,Z1712⟩,Z2563,Z3833⟩,⟨⟨(R u76 Z791 76),Z5618,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1861,Z7032,Z1861,Z1861⟩,(R u57 Z2940 57),Z4442⟩,⟨⟨(R Z1073 u117 117),Z5800,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z2162 u10 10),Z7441,(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3318,(R Z4929 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5168 u53 53) u84 84) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u62 Z1504 62),(R Z6316 u31 31),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2431,(R (R Z7751 u28 28) u92 92),Z2431,Z2431⟩,Z3644⟩,⟨⟨(R (R u76 Z597 76) u92 92),(R (R (R Z5469 u53 53) u106 106) u117 117),(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨Z1794,(R (R Z6769 u28 28) u92 92),Z1794,Z1794⟩,(R Z2612 u122 122),Z3876⟩,⟨⟨(R u65 Z853 65),(R Z5665 u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1923 u117 117),(R (R (R Z7248 u28 28) u31 31) u92 92),(R Z1923 u117 117),(R Z1923 u117 117)⟩,(R u62 (R u57 Z2966 57) 62),Z4508⟩,⟨⟨Z1114,Z5841,Z1114,Z1114⟩,⟨Z2232,Z7479,Z2232,Z2232⟩,Z3359,(R (R (R Z4987 u53 53) u78 78) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z5030 u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z1203 u23 23),Z6008,(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨(R Z2267 u12 12),(R (R Z7594 u28 28) u92 92),(R Z2267 u12 12),(R Z2267 u12 12)⟩,Z3445⟩,⟨⟨(R u71 Z328 71),Z5235,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),Z6452,(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨Z2481,Z7800,Z2481,Z2481⟩,Z3715⟩,⟨⟨(R Z677 u10 10),Z5530,(R Z677 u10 10),(R Z677 u10 10)⟩,⟨Z1827,Z6864,Z1827,Z1827⟩,(R u56 Z2684 56),(R Z4086 u78 78)⟩,⟨⟨Z961,Z5696,Z961,Z961⟩,⟨(R u71 Z2007 71),(R Z7298 u31 31),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3097 u28 28) u64 64),(R (R Z4636 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z5098 u53 53) u84 84) u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),Z6092,(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122),(R (R (R (R u90 Z1336 90) u92 92) u94 94) u122 122)⟩,⟨Z2325,(R (R Z7692 u28 28) u92 92),Z2325,Z2325⟩,Z3505⟩,⟨⟨(R u7 Z344 7),(R Z5270 u106 106),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u1 Z1674 1),(R (R (R Z6533 u28 28) u31 31) u92 92),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2503,Z7838,Z2503,Z2503⟩,Z3763⟩,⟨⟨(R u71 Z748 71),(R Z5588 u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1848,(R (R (R Z6992 u28 28) u31 31) u92 92),Z1848,Z1848⟩,(R u126 Z2816 126),Z4227⟩,⟨⟨(R Z995 u28 28),(R Z5777 u106 106),(R Z995 u28 28),(R Z995 u28 28)⟩,⟨Z2083,Z7372,Z2083,Z2083⟩,(R u126 Z3197 126),(R (R Z4716 u53 53) u117 117)⟩⟩,⟨⟨⟨Z164,(R (R Z5151 u84 84) u106 106),Z164,Z164⟩,⟨Z1447,(R (R Z6256 u28 28) u92 92),Z1447,Z1447⟩,⟨(R u126 Z2377 126),(R (R (R Z7736 u28 28) u31 31) u92 92),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3599⟩,⟨⟨Z519,(R (R Z5427 u53 53) u117 117),Z519,Z519⟩,⟨(R Z1738 u38 38),(R Z6596 u31 31),(R Z1738 u38 38),(R Z1738 u38 38)⟩,Z2581,Z3858⟩,⟨⟨(R Z808 u78 78),Z5626,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1866,(R (R Z7192 u28 28) u92 92),Z1866,Z1866⟩,(R (R u57 Z2948 57) u61 61),Z4462⟩,⟨⟨Z1079,(R Z5809 u51 51),Z1079,Z1079⟩,⟨Z2196,(R (R Z7448 u28 28) u92 92),Z2196,Z2196⟩,Z3324,(R Z4954 u78 78)⟩⟩,⟨⟨⟨(R Z269 u38 38),(R (R (R Z5174 u53 53) u84 84) u117 117),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R u62 Z1516 62),Z6332,(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R Z2448 u127 127),(R (R Z7759 u28 28) u92 92),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3651⟩,⟨⟨Z609,(R Z5489 u51 51),Z609,Z609⟩,⟨Z1805,Z6827,Z1805,Z1805⟩,Z2648,Z3880⟩,⟨⟨Z864,(R Z5670 u106 106),Z864,Z864⟩,⟨(R u102 Z1954 102),(R (R Z7253 u28 28) u92 92),(R u102 Z1954 102),(R u102 Z1954 102)⟩,(R u63 (R u57 Z3019 57) 63),(R Z4564 u106 106)⟩,⟨⟨(R Z1127 u94 94),(R (R (R Z5853 u51 51) u53 53) u117 117),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2237,(R (R Z7502 u28 28) u92 92),Z2237,Z2237⟩,Z3376,(R Z4995 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5037 u51 51) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z1230 u84 84) u120 120),Z6024,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨Z2276,Z7628,Z2276,Z2276⟩,Z3456⟩,⟨⟨(R u71 Z332 71),(R Z5242 u51 51),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1632 u28 28) u64 64),Z6472,(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨Z2486,Z7809,Z2486,Z2486⟩,Z3732⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5547 u53 53) u106 106) u117 117),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1831,Z6874,Z1831,Z1831⟩,Z2700,(R (R (R Z4108 u53 53) u78 78) u117 117)⟩,⟨⟨(R Z968 u84 84),(R Z5754 u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2018 71),Z7336,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R Z3118 u122 122),(R (R Z4658 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z5118 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1363 u28 28) u31 31),Z6188,(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2342,Z7705,Z2342,Z2342⟩,Z3519⟩,⟨⟨(R u71 Z364 71),(R Z5275 u106 106),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u65 Z1694 65),(R (R Z6548 u28 28) u92 92),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2507,Z3782⟩,⟨⟨Z758,Z5592,Z758,Z758⟩,⟨Z1852,(R (R Z6997 u28 28) u92 92),Z1852,Z1852⟩,(R u56 (R u55 Z2882 55) 56),Z4334⟩,⟨⟨(R (R Z1046 u23 23) u53 53),Z5789,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨(R u121 Z2121 121),Z7389,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u126 Z3207 126),(R (R (R Z4911 u78 78) u84 84) u106 106)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z5157 u84 84),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨Z1484,Z6276,Z1484,Z1484⟩,⟨Z2402,(R (R Z7741 u28 28) u92 92),Z2402,Z2402⟩,Z3616⟩,⟨⟨(R Z545 u73 73),Z5446,(R Z545 u73 73),(R Z545 u73 73)⟩,⟨(R u102 Z1750 102),Z6656,(R u102 Z1750 102),(R u102 Z1750 102)⟩,Z2590,Z3862⟩,⟨⟨(R u1 Z823 1),(R Z5633 u51 51),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1893 u38 38) u39 39),Z7199,(R (R Z1893 u38 38) u39 39),(R (R Z1893 u38 38) u39 39)⟩,(R u121 Z2957 121),Z4486⟩,⟨⟨Z1099,(R (R Z5819 u53 53) u117 117),Z1099,Z1099⟩,⟨Z2210,(R Z7456 u31 31),Z2210,Z2210⟩,Z3337,(R (R Z4969 u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z294 u66 66) u78 78),(R Z5181 u84 84),(R (R Z294 u66 66) u78 78),(R (R Z294 u66 66) u78 78)⟩,⟨Z1581,(R (R Z6364 u28 28) u92 92),Z1581,Z1581⟩,⟨(R Z2452 u127 127),(R (R Z7764 u28 28) u92 92),(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3665⟩,⟨⟨Z621,(R (R (R Z5499 u51 51) u53 53) u117 117),Z621,Z621⟩,⟨Z1815,(R (R (R Z6839 u28 28) u31 31) u92 92),Z1815,Z1815⟩,(R Z2660 u119 119),Z3885⟩,⟨⟨(R u90 Z895 90),Z5678,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨(R u102 Z1961 102),(R Z7260 u31 31),(R u102 Z1961 102),(R u102 Z1961 102)⟩,(R u63 (R u57 Z3031 57) 63),(R Z4582 u106 106)⟩,⟨⟨(R u71 Z1163 71),Z5956,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2241,(R (R Z7526 u28 28) u92 92),Z2241,Z2241⟩,Z3385,(R Z5000 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5047 u51 51) u53 53) u78 78) u117 117),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u57 Z1248 57),Z6052,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u76 Z2286 76),(R (R Z7648 u28 28) u92 92),(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3471⟩,⟨⟨(R u7 Z336 7),Z5250,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1653 u92 92) u94 94),(R (R Z6496 u28 28) u92 92),(R (R Z1653 u92 92) u94 94),(R (R Z1653 u92 92) u94 94)⟩,⟨Z2490,Z7818,Z2490,Z2490⟩,Z3741⟩,⟨⟨(R u7 Z723 7),(R Z5561 u51 51),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1835,Z6906,Z1835,Z1835⟩,(R Z2716 u84 84),(R Z4162 u84 84)⟩,⟨⟨Z974,(R Z5762 u106 106),Z974,Z974⟩,⟨(R u56 Z2047 56),(R (R Z7354 u28 28) u92 92),(R u56 Z2047 56),(R u56 Z2047 56)⟩,(R (R Z3123 u92 92) u122 122),Z4668⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5128 u84 84) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1384,Z6204,Z1384,Z1384⟩,⟨Z2347,Z7715,Z2347,Z2347⟩,Z3531⟩,⟨⟨(R u71 Z368 71),(R (R Z5288 u53 53) u117 117),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u65 Z1701 65),(R (R Z6560 u28 28) u92 92),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u121 Z2547 121),Z3828⟩,⟨⟨(R Z780 u12 12),(R Z5608 u106 106),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1857,Z7012,Z1857,Z1857⟩,(R u56 Z2894 56),Z4422⟩,⟨⟨Z1054,Z5794,Z1054,Z1054⟩,⟨Z2157,(R (R Z7434 u28 28) u92 92),Z2157,Z2157⟩,(R u126 Z3303 126),(R (R (R (R Z4917 u53 53) u78 78) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z5161 u53 53) u84 84) u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1495 u94 94),Z6300,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2417 63),(R (R Z7746 u28 28) u92 92),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z3620⟩,⟨⟨(R u76 Z579 76),(R (R Z5450 u53 53) u117 117),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R (R Z1788 u39 39) u51 51),(R (R Z6721 u28 28) u92 92),(R (R Z1788 u39 39) u51 51),(R (R Z1788 u39 39) u51 51)⟩,(R Z2607 u122 122),Z3868⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5643 u51 51) u53 53) u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u102 Z1898 102),(R (R Z7238 u28 28) u92 92),(R u102 Z1898 102),(R u102 Z1898 102)⟩,(R u121 Z2961 121),(R Z4496 u51 51)⟩,⟨⟨Z1103,Z5826,Z1103,Z1103⟩,⟨Z2223,Z7463,Z2223,Z2223⟩,Z3352,(R Z4979 u78 78)⟩⟩,⟨⟨⟨(R u71 Z319 71),(R Z5212 u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1590,(R (R Z6409 u28 28) u92 92),Z1590,Z1590⟩,⟨Z2459,(R Z7779 u31 31),Z2459,Z2459⟩,Z3691⟩,⟨⟨(R (R Z650 u73 73) u78 78),(R Z5516 u51 51),(R (R Z650 u73 73) u78 78),(R (R Z650 u73 73) u78 78)⟩,⟨Z1819,(R (R Z6843 u28 28) u92 92),Z1819,Z1819⟩,(R Z2664 u119 119),(R (R Z4051 u78 78) u84 84)⟩,⟨⟨(R (R Z913 u66 66) u84 84),(R (R Z5683 u53 53) u117 117),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R u102 Z1966 102),Z7265,(R u102 Z1966 102),(R u102 Z1966 102)⟩,(R u121 Z3048 121),Z4595⟩,⟨⟨(R Z1177 u119 119),Z5976,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨Z2245,(R (R Z7568 u28 28) u92 92),Z2245,Z2245⟩,Z3422,(R (R Z5015 u78 78) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z5025 u53 53) u78 78) u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u56 Z1200 56),(R (R Z5992 u28 28) u92 92),(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨Z2254,(R (R Z7591 u28 28) u92 92),Z2254,Z2254⟩,Z3430⟩,⟨⟨(R u71 Z325 71),Z5227,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1604 u127 127),Z6428,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2477 u64 64),(R Z7792 u31 31),(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3710⟩,⟨⟨Z667,Z5526,Z667,Z667⟩,⟨Z1824,Z6858,Z1824,Z1824⟩,(R u56 Z2679 56),(R Z4074 u78 78)⟩,⟨⟨(R (R Z942 u23 23) u51 51),Z5691,(R (R Z942 u23 23) u51 51),(R (R Z942 u23 23) u51 51)⟩,⟨(R u102 Z1974 102),Z7283,(R u102 Z1974 102),(R u102 Z1974 102)⟩,(R Z3092 u64 64),Z4614⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5065 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u121 Z1276 121),Z6076,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2310,(R (R (R Z7688 u28 28) u31 31) u92 92),Z2310,Z2310⟩,Z3498⟩,⟨⟨(R u7 Z341 7),Z5256,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u1 Z1663 1),Z6524,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2500,Z7828,Z2500,Z2500⟩,Z3759⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5577 u51 51) u53 53) u117 117),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1845,(R (R Z6961 u28 28) u92 92),Z1845,Z1845⟩,(R u62 (R u56 Z2787 56) 62),Z4208⟩,⟨⟨Z986,(R (R (R Z5770 u53 53) u106 106) u117 117),Z986,Z986⟩,⟨(R u102 Z2069 102),(R (R Z7359 u28 28) u92 92),(R u102 Z2069 102),(R u102 Z2069 102)⟩,(R u62 Z3193 62),(R Z4702 u51 51)⟩⟩,⟨⟨⟨Z160,(R (R Z5148 u84 84) u106 106),Z160,Z160⟩,⟨(R Z1390 u92 92),Z6236,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u62 Z2360 62),(R (R (R Z7733 u28 28) u31 31) u92 92),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3589⟩,⟨⟨(R Z514 u12 12),(R (R (R Z5303 u51 51) u53 53) u117 117),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1726,(R Z6584 u31 31),Z1726,Z1726⟩,Z2566,Z3835⟩,⟨⟨(R u76 Z801 76),(R Z5620 u51 51),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1863,(R Z7179 u31 31),Z1863,Z1863⟩,(R u57 Z2941 57),(R (R Z4454 u53 53) u117 117)⟩,⟨⟨(R Z1074 u117 117),(R (R Z5803 u53 53) u117 117),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z2189,(R (R (R Z7444 u28 28) u31 31) u92 92),Z2189,Z2189⟩,Z3319,(R Z4931 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5170 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u62 Z1509 62),Z6320,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2432,(R (R Z7752 u28 28) u92 92),Z2432,Z2432⟩,Z3645⟩,⟨⟨Z599,(R Z5471 u106 106),Z599,Z599⟩,⟨Z1797,(R (R Z6783 u28 28) u92 92),Z1797,Z1797⟩,Z2642,Z3877⟩,⟨⟨(R u65 Z854 65),(R Z5666 u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u102 Z1951 102),(R (R Z7249 u28 28) u92 92),(R u102 Z1951 102),(R u102 Z1951 102)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4554 u106 106)⟩,⟨⟨Z1115,(R (R (R Z5843 u51 51) u53 53) u117 117),Z1115,Z1115⟩,⟨Z2233,Z7480,Z2233,Z2233⟩,Z3372,(R (R Z4992 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5031 u51 51) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1210,Z6012,Z1210,Z1210⟩,⟨Z2273,(R (R Z7595 u28 28) u92 92),Z2273,Z2273⟩,Z3446⟩,⟨⟨(R u71 Z329 71),(R Z5237 u106 106),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R Z6456 u28 28) u92 92),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨Z2482,Z7801,Z2482,Z2482⟩,Z3716⟩,⟨⟨(R Z678 u10 10),(R Z5542 u106 106),(R Z678 u10 10),(R Z678 u10 10)⟩,⟨Z1828,Z6865,Z1828,Z1828⟩,(R u56 Z2685 56),(R Z4088 u78 78)⟩,⟨⟨(R Z964 u84 84),(R (R (R Z5698 u51 51) u53 53) u117 117),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2010 71),Z7302,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3103,Z4642⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5108 u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1341,Z6172,Z1341,Z1341⟩,⟨Z2332,(R (R Z7693 u28 28) u92 92),Z2332,Z2332⟩,Z3510⟩,⟨⟨(R u71 Z361 71),(R Z5271 u106 106),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u1 Z1675 1),(R (R (R Z6536 u28 28) u31 31) u92 92),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2504,Z7843,Z2504,Z2504⟩,Z3764⟩,⟨⟨(R u71 Z749 71),Z5589,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1849,(R (R Z6993 u28 28) u92 92),Z1849,Z1849⟩,(R u126 (R u102 Z2818 102) 126),(R (R Z4239 u53 53) u117 117)⟩,⟨⟨(R Z996 u28 28),(R (R (R (R Z5779 u51 51) u53 53) u106 106) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R u57 Z2086 57),Z7378,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 Z3198 126),(R (R Z4904 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (R Z5152 u51 51) u84 84) u106 106),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨(R (R Z1469 u31 31) u61 61),(R Z6260 u31 31),(R (R Z1469 u31 31) u61 61),(R (R Z1469 u31 31) u61 61)⟩,⟨(R u126 (R u102 Z2382 102) 126),(R (R (R Z7737 u28 28) u31 31) u92 92),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,Z3613⟩,⟨⟨(R u76 Z525 76),(R (R Z5439 u53 53) u117 117),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u102 Z1739 102),Z6636,(R u102 Z1739 102),(R u102 Z1739 102)⟩,Z2582,Z3859⟩,⟨⟨Z811,(R Z5627 u51 51),Z811,Z811⟩,⟨Z1867,(R Z7193 u31 31),Z1867,Z1867⟩,(R u121 Z2954 121),(R Z4474 u106 106)⟩,⟨⟨Z1082,(R (R Z5812 u53 53) u117 117),Z1082,Z1082⟩,⟨Z2197,(R (R Z7449 u28 28) u92 92),Z2197,Z2197⟩,Z3326,(R (R (R Z4962 u53 53) u78 78) u117 117)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R Z5176 u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R u62 Z1520 62),Z6340,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2449,(R (R Z7760 u28 28) u92 92),Z2449,Z2449⟩,Z3653⟩,⟨⟨Z615,(R (R Z5490 u53 53) u117 117),Z615,Z615⟩,⟨Z1808,(R (R Z6829 u28 28) u92 92),Z1808,Z1808⟩,Z2649,Z3881⟩,⟨⟨Z877,Z5672,Z877,Z877⟩,⟨(R u102 Z1955 102),(R (R Z7254 u28 28) u92 92),(R u102 Z1955 102),(R u102 Z1955 102)⟩,(R u57 Z3021 57),(R (R Z4570 u51 51) u106 106)⟩,⟨⟨(R Z1128 u94 94),(R Z5855 u51 51),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2238,(R (R Z7512 u28 28) u92 92),Z2238,Z2238⟩,Z3380,(R Z4996 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5038 u53 53) u78 78) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1231 u84 84) u120 120),Z6036,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u76 Z2277 76),(R (R Z7633 u28 28) u92 92),(R u76 Z2277 76),(R u76 Z2277 76)⟩,Z3458⟩,⟨⟨(R u71 Z333 71),(R (R Z5243 u53 53) u117 117),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1640,Z6476,Z1640,Z1640⟩,⟨Z2487,Z7810,Z2487,Z2487⟩,Z3733⟩,⟨⟨(R u7 Z714 7),Z5552,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1832,Z6876,Z1832,Z1832⟩,Z2706,(R Z4114 u78 78)⟩,⟨⟨Z969,(R (R (R Z5757 u53 53) u106 106) u117 117),Z969,Z969⟩,⟨(R u71 Z2021 71),Z7346,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R (R Z3119 u92 92) u122 122),(R (R Z4659 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5119 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1364 u28 28) u31 31),Z6192,(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2344,Z7708,Z2344,Z2344⟩,Z3521⟩,⟨⟨(R u71 Z365 71),Z5278,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u65 Z1695 65),(R (R Z6552 u28 28) u92 92),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u121 Z2535 121),Z3823⟩,⟨⟨Z761,(R Z5593 u51 51),Z761,Z761⟩,⟨Z1854,(R (R Z6998 u28 28) u92 92),Z1854,Z1854⟩,(R u56 (R u55 Z2884 55) 56),(R (R Z4356 u53 53) u117 117)⟩,⟨⟨(R (R Z1047 u23 23) u53 53),Z5790,(R (R Z1047 u23 23) u53 53),(R (R Z1047 u23 23) u53 53)⟩,⟨(R u121 Z2123 121),Z7393,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R (R Z4912 u78 78) u84 84)⟩⟩,⟨⟨⟨Z194,(R Z5158 u84 84),Z194,Z194⟩,⟨Z1485,Z6280,Z1485,Z1485⟩,⟨(R u63 Z2404 63),(R (R Z7743 u28 28) u92 92),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3617⟩,⟨⟨(R u76 (R u74 Z573 74) 76),Z5447,(R u76 (R u74 Z573 74) 76),(R u76 (R u74 Z573 74) 76)⟩,⟨(R (R Z1762 u66 66) u106 106),Z6660,(R (R Z1762 u66 66) u106 106),(R (R Z1762 u66 66) u106 106)⟩,Z2598,Z3863⟩,⟨⟨(R u1 Z828 1),(R (R Z5634 u53 53) u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R (R Z1894 u38 38) u39 39) u53 53),Z7200,(R (R (R Z1894 u38 38) u39 39) u53 53),(R (R (R Z1894 u38 38) u39 39) u53 53)⟩,(R u121 Z2958 121),Z4488⟩,⟨⟨Z1100,Z5821,Z1100,Z1100⟩,⟨Z2217,(R Z7457 u31 31),Z2217,Z2217⟩,Z3339,(R Z4971 u78 78)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R (R Z5183 u51 51) u53 53) u84 84) u117 117),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1582,(R Z6368 u31 31),Z1582,Z1582⟩,⟨(R Z2453 u127 127),(R (R Z7766 u28 28) u92 92),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3670⟩,⟨⟨Z641,(R (R Z5504 u53 53) u117 117),Z641,Z641⟩,⟨Z1816,(R (R Z6840 u28 28) u92 92),Z1816,Z1816⟩,(R Z2661 u119 119),Z3886⟩,⟨⟨Z897,Z5680,Z897,Z897⟩,⟨(R u102 Z1962 102),(R Z7261 u31 31),(R u102 Z1962 102),(R u102 Z1962 102)⟩,(R u57 Z3034 57),Z4590⟩,⟨⟨(R u71 Z1167 71),Z5964,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2242,(R (R Z7528 u28 28) u92 92),Z2242,Z2242⟩,Z3386,(R (R Z5012 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z5052 u53 53) u78 78) u117 117),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z6056,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u76 Z2287 76),(R (R Z7650 u28 28) u92 92),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3472⟩,⟨⟨(R u7 Z337 7),Z5251,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1654 u92 92) u94 94),(R Z6500 u31 31),(R (R Z1654 u92 92) u94 94),(R (R Z1654 u92 92) u94 94)⟩,⟨Z2491,Z7823,Z2491,Z2491⟩,Z3750⟩,⟨⟨(R u71 Z733 71),(R (R Z5562 u53 53) u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1836,Z6912,Z1836,Z1836⟩,(R (R Z2717 u84 84) u120 120),(R (R (R Z4174 u53 53) u84 84) u117 117)⟩,⟨⟨Z976,(R (R Z5763 u51 51) u106 106),Z976,Z976⟩,⟨(R (R Z2052 u38 38) u39 39),(R (R Z7355 u28 28) u92 92),(R (R Z2052 u38 38) u39 39),(R (R Z2052 u38 38) u39 39)⟩,(R u126 (R u121 Z3156 121) 126),(R (R Z4679 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5132 u84 84),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1385,Z6208,Z1385,Z1385⟩,⟨Z2348,Z7723,Z2348,Z2348⟩,Z3545⟩,⟨⟨(R u71 Z369 71),(R (R Z5294 u53 53) u117 117),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u65 Z1703 65),(R (R Z6564 u28 28) u92 92),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 Z2548 121),Z3829⟩,⟨⟨Z782,(R Z5610 u106 106),Z782,Z782⟩,⟨Z1858,Z7017,Z1858,Z1858⟩,(R u56 Z2897 56),Z4424⟩,⟨⟨Z1060,Z5796,Z1060,Z1060⟩,⟨(R Z2159 u10 10),Z7436,(R Z2159 u10 10),(R Z2159 u10 10)⟩,(R u126 Z3306 126),(R Z4923 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5163 u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1496 u94 94),Z6304,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R Z2423 u39 39),(R (R Z7748 u28 28) u92 92),(R Z2423 u39 39),(R Z2423 u39 39)⟩,Z3632⟩,⟨⟨(R u76 (R u74 Z583 74) 76),Z5452,(R u76 (R u74 Z583 74) 76),(R u76 (R u74 Z583 74) 76)⟩,⟨(R (R Z1790 u39 39) u51 51),Z6729,(R (R Z1790 u39 39) u51 51),(R (R Z1790 u39 39) u51 51)⟩,(R Z2608 u122 122),Z3873⟩,⟨⟨(R u65 Z847 65),(R (R Z5648 u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u102 Z1899 102),(R Z7239 u31 31),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u121 Z2962 121),(R (R Z4499 u53 53) u117 117)⟩,⟨⟨Z1105,(R (R (R Z5828 u51 51) u53 53) u117 117),Z1105,Z1105⟩,⟨Z2226,Z7464,Z2226,Z2226⟩,Z3353,(R Z4983 u78 78)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5218 u53 53) u117 117),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1591,(R (R Z6412 u28 28) u92 92),Z1591,Z1591⟩,⟨Z2461,(R Z7787 u31 31),Z2461,Z2461⟩,Z3692⟩,⟨⟨(R Z651 u73 73),(R (R Z5517 u53 53) u117 117),(R Z651 u73 73),(R Z651 u73 73)⟩,⟨Z1820,(R (R Z6844 u28 28) u92 92),Z1820,Z1820⟩,(R Z2665 u119 119),(R Z4055 u78 78)⟩,⟨⟨Z917,Z5685,Z917,Z917⟩,⟨(R u102 Z1968 102),Z7267,(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R u121 Z3058 121),Z4596⟩,⟨⟨Z1182,Z5980,Z1182,Z1182⟩,⟨Z2247,(R (R Z7578 u28 28) u92 92),Z2247,Z2247⟩,Z3424,(R (R (R (R Z5017 u53 53) u78 78) u106 106) u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5027 u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u56 Z1201 56),Z6000,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2256,(R (R Z7592 u28 28) u92 92),Z2256,Z2256⟩,Z3441⟩,⟨⟨(R u71 Z326 71),(R Z5230 u51 51),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1605 u127 127),Z6432,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R Z2478 u64 64),Z7798,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3712⟩,⟨⟨(R Z673 u10 10),(R Z5527 u51 51),(R Z673 u10 10),(R Z673 u10 10)⟩,⟨Z1825,Z6859,Z1825,Z1825⟩,Z2682,(R Z4076 u78 78)⟩,⟨⟨(R (R Z943 u23 23) u51 51),(R Z5693 u51 51),(R (R Z943 u23 23) u51 51),(R (R Z943 u23 23) u51 51)⟩,⟨(R u102 Z1975 102),Z7284,(R u102 Z1975 102),(R u102 Z1975 102)⟩,(R (R Z3093 u28 28) u64 64),Z4622⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5068 u51 51) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u121 Z1279 121),Z6080,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u61 61),(R (R Z7689 u28 28) u92 92),(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3500⟩,⟨⟨(R u7 Z342 7),(R Z5268 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u1 Z1666 1),Z6525,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2501,Z7830,Z2501,Z2501⟩,Z3760⟩,⟨⟨(R u71 Z745 71),(R Z5579 u51 51),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1846,(R (R Z6972 u28 28) u92 92),Z1846,Z1846⟩,(R u62 Z2790 62),Z4219⟩,⟨⟨Z989,(R Z5772 u106 106),Z989,Z989⟩,⟨Z2074,(R (R Z7360 u28 28) u92 92),Z2074,Z2074⟩,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R Z4713 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z5149 u84 84) u106 106),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1391 u92 92),Z6248,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u62 Z2364 62),(R (R (R Z7734 u28 28) u31 31) u92 92),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3591⟩,⟨⟨(R Z515 u12 12),(R (R Z5308 u53 53) u117 117),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1734 u38 38),(R Z6588 u31 31),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2572,Z3840⟩,⟨⟨(R u76 Z802 76),(R (R Z5621 u53 53) u117 117),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1864,Z7183,Z1864,Z1864⟩,(R u57 Z2945 57),(R (R Z4455 u53 53) u117 117)⟩,⟨⟨(R Z1075 u117 117),Z5805,(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2191,(R (R Z7445 u28 28) u92 92),Z2191,Z2191⟩,Z3320,(R (R Z4932 u51 51) u78 78)⟩⟩,⟨⟨⟨Z247,(R Z5172 u84 84),Z247,Z247⟩,⟨(R u62 Z1510 62),Z6324,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2434,(R (R Z7754 u28 28) u92 92),Z2434,Z2434⟩,Z3647⟩,⟨⟨Z605,Z5482,Z605,Z605⟩,⟨Z1799,(R (R Z6796 u28 28) u92 92),Z1799,Z1799⟩,Z2643,Z3878⟩,⟨⟨(R u65 Z856 65),(R (R Z5667 u51 51) u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u102 Z1952 102),(R (R Z7250 u28 28) u92 92),(R u102 Z1952 102),(R u102 Z1952 102)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4556 u106 106)⟩,⟨⟨(R Z1124 u94 94),(R Z5845 u51 51),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2234,Z7484,Z2234,Z2234⟩,Z3373,(R Z4993 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z5032 u53 53) u78 78) u117 117),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1222,Z6016,Z1222,Z1222⟩,⟨Z2274,Z7623,Z2274,Z2274⟩,Z3449⟩,⟨⟨(R u71 Z330 71),Z5239,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z6460 u31 31),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨Z2484,Z7804,Z2484,Z2484⟩,Z3725⟩,⟨⟨Z705,(R Z5544 u106 106),Z705,Z705⟩,⟨Z1829,Z6866,Z1829,Z1829⟩,Z2694,(R (R (R Z4105 u53 53) u78 78) u117 117)⟩,⟨⟨(R Z966 u84 84),(R Z5700 u51 51),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2012 71),Z7304,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3105,Z4650⟩⟩,⟨⟨⟨Z88,(R (R Z5110 u51 51) u84 84),Z88,Z88⟩,⟨Z1355,Z6176,Z1355,Z1355⟩,⟨Z2334,(R (R Z7694 u28 28) u92 92),Z2334,Z2334⟩,Z3512⟩,⟨⟨(R u71 Z362 71),(R (R Z5272 u51 51) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u65 Z1689 65),(R (R Z6537 u28 28) u92 92),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2505,Z7844,Z2505,Z2505⟩,Z3776⟩,⟨⟨(R u71 Z751 71),Z5590,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1850,(R (R Z6994 u28 28) u92 92),Z1850,Z1850⟩,(R u56 (R u55 Z2879 55) 56),(R (R Z4240 u53 53) u117 117)⟩,⟨⟨Z1023,(R (R Z5781 u51 51) u106 106),Z1023,Z1023⟩,⟨(R u57 Z2089 57),Z7383,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 Z3201 126),(R (R Z4907 u78 78) u84 84)⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R (R Z5153 u53 53) u84 84) u106 106) u117 117),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R (R Z1470 u31 31) u61 61),Z6268,(R (R Z1470 u31 31) u61 61),(R (R Z1470 u31 31) u61 61)⟩,⟨(R u126 (R u102 Z2388 102) 126),(R (R (R Z7738 u28 28) u31 31) u92 92),(R u126 (R u102 Z2388 102) 126),(R u126 (R u102 Z2388 102) 126)⟩,Z3614⟩,⟨⟨(R u76 Z526 76),(R Z5444 u106 106),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨Z1741,Z6640,Z1741,Z1741⟩,Z2586,Z3860⟩,⟨⟨(R u1 Z814 1),(R (R Z5628 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1868,Z7197,Z1868,Z1868⟩,(R u121 Z2955 121),Z4478⟩,⟨⟨Z1088,Z5817,Z1088,Z1088⟩,⟨Z2198,(R (R Z7450 u28 28) u92 92),Z2198,Z2198⟩,Z3333,(R Z4966 u78 78)⟩⟩,⟨⟨⟨(R Z271 u38 38),(R (R Z5178 u51 51) u84 84),(R Z271 u38 38),(R Z271 u38 38)⟩,⟨(R Z1521 u26 26),Z6352,(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R Z2450 u127 127),(R (R Z7761 u28 28) u92 92),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3661⟩,⟨⟨Z618,Z5492,Z618,Z618⟩,⟨Z1813,Z6832,Z1813,Z1813⟩,Z2655,Z3882⟩,⟨⟨(R Z885 u26 26),Z5673,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u102 Z1956 102),(R (R Z7255 u28 28) u92 92),(R u102 Z1956 102),(R u102 Z1956 102)⟩,(R u57 Z3022 57),(R (R (R Z4575 u53 53) u106 106) u117 117)⟩,⟨⟨(R u71 Z1158 71),(R (R Z5858 u53 53) u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2239,(R (R (R Z7522 u28 28) u31 31) u92 92),Z2239,Z2239⟩,Z3382,(R (R Z4997 u51 51) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5040 u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1233 u84 84) u120 120),Z6044,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u76 Z2278 76),(R (R (R Z7643 u28 28) u31 31) u92 92),(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3469⟩,⟨⟨Z334,(R Z5248 u106 106),Z334,Z334⟩,⟨Z1641,Z6484,Z1641,Z1641⟩,⟨Z2488,Z7812,Z2488,Z2488⟩,Z3735⟩,⟨⟨(R u7 Z716 7),(R Z5554 u51 51),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1833,Z6879,Z1833,Z1833⟩,(R (R Z2714 u84 84) u120 120),(R Z4142 u84 84)⟩,⟨⟨Z971,(R Z5759 u106 106),Z971,Z971⟩,⟨(R Z2024 u119 119),Z7349,(R Z2024 u119 119),(R Z2024 u119 119)⟩,(R (R Z3120 u92 92) u122 122),(R (R Z4660 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5122 u51 51) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1378,(R (R Z6196 u28 28) u92 92),Z1378,Z1378⟩,⟨Z2345,Z7713,Z2345,Z2345⟩,Z3524⟩,⟨⟨(R u71 Z366 71),(R Z5280 u51 51),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u65 Z1698 65),(R (R Z6553 u28 28) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u121 Z2541 121),Z3826⟩,⟨⟨Z774,(R (R Z5594 u53 53) u117 117),Z774,Z774⟩,⟨Z1855,(R (R Z6999 u28 28) u92 92),Z1855,Z1855⟩,(R u56 (R u55 Z2885 55) 56),Z4376⟩,⟨⟨(R (R Z1049 u23 23) u53 53),(R Z5791 u51 51),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨(R u121 Z2126 121),(R (R Z7413 u28 28) u92 92),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R u63 (R (R Z3234 u31 31) u61 61) 63) u64 64),(R (R Z4915 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5159 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1487,Z6284,Z1487,Z1487⟩,⟨(R u63 Z2407 63),(R (R Z7744 u28 28) u92 92),(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3618⟩,⟨⟨(R u76 (R u74 Z574 74) 76),Z5448,(R u76 (R u74 Z574 74) 76),(R u76 (R u74 Z574 74) 76)⟩,⟨Z1765,Z6676,Z1765,Z1765⟩,Z2599,Z3864⟩,⟨⟨(R u65 Z840 65),Z5636,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R (R Z1895 u38 38) u39 39) u53 53),(R (R Z7217 u28 28) u92 92),(R (R (R Z1895 u38 38) u39 39) u53 53),(R (R (R Z1895 u38 38) u39 39) u53 53)⟩,(R u121 Z2959 121),Z4490⟩,⟨⟨Z1101,(R Z5823 u51 51),Z1101,Z1101⟩,⟨Z2220,(R Z7458 u31 31),Z2220,Z2220⟩,Z3341,(R (R Z4974 u51 51) u78 78)⟩⟩,⟨⟨⟨(R (R (R u7 Z317 7) u23 23) u39 39),(R (R Z5185 u51 51) u84 84),(R (R (R u7 Z317 7) u23 23) u39 39),(R (R (R u7 Z317 7) u23 23) u39 39)⟩,⟨Z1584,Z6380,Z1584,Z1584⟩,⟨Z2454,(R Z7777 u31 31),Z2454,Z2454⟩,Z3689⟩,⟨⟨(R (R Z646 u73 73) u78 78),Z5509,(R (R Z646 u73 73) u78 78),(R (R Z646 u73 73) u78 78)⟩,⟨Z1817,(R (R Z6841 u28 28) u92 92),Z1817,Z1817⟩,(R Z2662 u119 119),Z3939⟩,⟨⟨(R u90 Z899 90),Z5681,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u102 Z1963 102),(R Z7262 u31 31),(R u102 Z1963 102),(R u102 Z1963 102)⟩,(R u121 Z3046 121),Z4592⟩,⟨⟨(R u71 Z1169 71),Z5968,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2243,(R (R Z7529 u28 28) u92 92),Z2243,Z2243⟩,Z3388,(R (R Z5013 u78 78) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5060 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u121 (R u90 Z1268 90) 121),(R (R Z6064 u28 28) u92 92),(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u76 Z2288 76),Z7660,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3475⟩,⟨⟨(R u7 Z338 7),Z5252,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1655 u92 92) u94 94),Z6508,(R (R Z1655 u92 92) u94 94),(R (R Z1655 u92 92) u94 94)⟩,⟨Z2495,Z7824,Z2495,Z2495⟩,Z3753⟩,⟨⟨(R u71 Z736 71),Z5564,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1837,Z6915,Z1837,Z1837⟩,(R (R Z2718 u84 84) u120 120),(R (R (R Z4175 u53 53) u84 84) u117 117)⟩,⟨⟨Z977,(R (R (R Z5764 u53 53) u106 106) u117 117),Z977,Z977⟩,⟨(R u102 Z2057 102),(R (R Z7356 u28 28) u92 92),(R u102 Z2057 102),(R u102 Z2057 102)⟩,(R u126 (R u121 Z3157 121) 126),(R (R Z4680 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5133 u51 51) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1386,Z6212,Z1386,Z1386⟩,⟨(R u62 Z2351 62),Z7725,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3550⟩,⟨⟨(R u71 Z370 71),Z5296,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u65 Z1704 65),(R Z6572 u31 31),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2560,Z3830⟩,⟨⟨(R Z783 u12 12),(R (R (R Z5613 u53 53) u106 106) u117 117),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1859,Z7028,Z1859,Z1859⟩,(R (R u56 Z2904 56) u64 64),Z4434⟩,⟨⟨Z1070,(R Z5797 u51 51),Z1070,Z1070⟩,⟨(R Z2160 u10 10),Z7437,(R Z2160 u10 10),(R Z2160 u10 10)⟩,(R (R Z3315 u120 120) u127 127),(R Z4924 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5165 u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1497 u94 94),Z6308,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2428,(R (R Z7749 u28 28) u92 92),Z2428,Z2428⟩,Z3633⟩,⟨⟨(R u76 (R u74 Z585 74) 76),(R Z5466 u106 106),(R u76 (R u74 Z585 74) 76),(R u76 (R u74 Z585 74) 76)⟩,⟨(R (R Z1791 u39 39) u51 51),Z6753,(R (R Z1791 u39 39) u51 51),(R (R Z1791 u39 39) u51 51)⟩,(R Z2610 u122 122),Z3874⟩,⟨⟨(R u65 Z849 65),(R Z5663 u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u102 Z1902 102),Z7240,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u121 Z2963 121),(R (R Z4500 u53 53) u117 117)⟩,⟨⟨Z1108,(R (R Z5833 u53 53) u117 117),Z1108,Z1108⟩,⟨Z2228,Z7465,Z2228,Z2228⟩,Z3355,(R Z4985 u78 78)⟩⟩,⟨⟨⟨(R u71 Z321 71),Z5222,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1601 u127 127),(R Z6416 u31 31),(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨Z2463,(R Z7788 u31 31),Z2463,Z2463⟩,Z3696⟩,⟨⟨Z654,(R Z5522 u106 106),Z654,Z654⟩,⟨Z1821,(R (R Z6845 u28 28) u92 92),Z1821,Z1821⟩,Z2666,(R Z4062 u78 78)⟩,⟨⟨Z919,Z5687,Z919,Z919⟩,⟨(R u102 Z1971 102),Z7268,(R u102 Z1971 102),(R u102 Z1971 102)⟩,(R u121 Z3059 121),(R Z4602 u51 51)⟩,⟨⟨Z1193,Z5984,Z1193,Z1193⟩,⟨Z2248,(R (R (R Z7588 u28 28) u31 31) u92 92),Z2248,Z2248⟩,Z3425,(R (R Z5019 u78 78) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25995 ok25995)
