import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1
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
private def s10165 : Store4 := (node (node (node (node (node (lf 77978150488493595035746308) (lf 7181475939) (lf 1117002666804314156) (lf 77978150488493595035746308)) (node (lf 711652314142883974) (lf 958565) (lf 981894675969933370) (lf 711652314142883974)) (node (lf 11745452199) (lf 3359091) (lf 828744803935240200) (lf 11745452199)) (node (lf 4899528713) (lf 17046790270) (lf 4899528713) (lf 4899528713))) (node (node (lf 13221666949) (lf 136355549855944) (lf 475188) (lf 13221666949)) (node (lf 32437673631771) (lf 16712122552) (lf 8486457146985404858440) (lf 32437673631771)) (node (lf 34638307581975) (lf 3441023) (lf 6051225687487578062860) (lf 34638307581975)) (node (lf 16040845519) (lf 1080947480969183256) (lf 16040845519) (lf 16040845519))) (node (node (lf 42334217805837) (lf 132507192090855) (lf 15033172020) (lf 42334217805837)) (node (lf 14966841503) (lf 3162383) (lf 8634112164368642523208) (lf 14966841503)) (node (lf 1414162721943142426) (lf 126453166161964) (lf 828750302432985110) (lf 1414162721943142426)) (node (lf 5704851481) (lf 8855473066865280729112) (lf 5704851481) (lf 5704851481))) (node (node (lf 10805715085) (lf 202317723467824) (lf 8043681236124437119030) (lf 10805715085)) (node (lf 12416589989) (lf 3490139) (lf 1144030862041186388) (lf 12416589989)) (node (lf 14161633475) (lf 1105978) (lf 891809488611885104) (lf 14161633475)) (node (lf 1826911) (lf 15435874332) (lf 1826911) (lf 1826911)))) (node (node (node (lf 1597573) (lf 1603345245797105700) (lf 1008922871206674476) (lf 1597573)) (node (lf 13745439023113) (lf 8523817079) (lf 1117002666804314170) (lf 13745439023113)) (node (lf 1369155862660497424) (lf 3187075) (lf 828750301493461000) (lf 1369155862660497424)) (node (lf 1663051) (lf 1144034161448697946) (lf 1663051) (lf 1663051))) (node (node (lf 1237127) (lf 1630361895557480490) (lf 13422362676) (lf 1237127)) (node (lf 981871590588432522) (lf 140204310388927) (lf 123158724870216) (lf 981871590588432522)) (node (lf 9076653869361651826838) (lf 83572212662296) (lf 6272613637970259607564) (lf 9076653869361651826838)) (node (lf 62128917192777) (lf 7379517368183718068248) (lf 62128917192777) (lf 62128917192777))) (node (node (lf 81605370723245044590002182) (lf 140203907735727) (lf 16107044916) (lf 81605370723245044590002182)) (node (lf 15100813465) (lf 3522861) (lf 9150639012831959007304) (lf 15100813465)) (node (lf 17114325175) (lf 116553870114823) (lf 6051252716781923729434) (lf 17114325175)) (node (lf 8120967193) (lf 426012) (lf 8120967193) (lf 8120967193))) (node (node (lf 12013723795) (lf 974899) (lf 116560447045686) (lf 12013723795)) (node (lf 828759099600830600) (lf 3424613) (lf 139653010145376) (lf 828759099600830600)) (node (lf 55530505183301) (lf 1117002668079775816) (lf 999907981276201030) (lf 55530505183301)) (node (lf 140202833862815) (lf 139646433263644) (lf 140202833862815) (lf 140202833862815)))) (node (node (node (lf 1204363) (lf 15503777959) (lf 16107044908) (lf 1204363)) (node (lf 18143619751945) (lf 7986798647) (lf 918844281857867848) (lf 18143619751945)) (node (lf 3691421747) (lf 3416479) (lf 101164197216264) (lf 3691421747)) (node (lf 1679437) (lf 136348502524004) (lf 1679437) (lf 1679437))) (node (node (lf 10268844169) (lf 129207784521898) (lf 1117002666804314164) (lf 10268844169)) (node (lf 18143888236557) (lf 1148553160883421374) (lf 131954818023496) (lf 18143888236557)) (node (lf 1515673) (lf 123154631229468) (lf 828744804740546580) (lf 1515673)) (node (lf 5704818709) (lf 9150485864056349065240) (lf 5704818709) (lf 5704818709))) (node (node (lf 1695883) (lf 140203773452463) (lf 1035951066443415604) (lf 1695883)) (node (lf 15235113123) (lf 3424565) (lf 1035940071327170636) (lf 15235113123)) (node (lf 140200551833759) (lf 9060515892) (lf 6493992588950267789338) (lf 140200551833759)) (node (lf 1558297154224275482) (lf 1035927976698888220) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1220629) (lf 2023651) (lf 12214632502) (lf 1220629)) (node (lf 128654538793098) (lf 3408231) (lf 17046683748) (lf 128654538793098)) (node (lf 7822338331541218279556) (lf 1008922874092453972) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510338129) (lf 12214255660) (lf 6510338129) (lf 6510338129)))) (node (node (node (lf 1597603) (lf 1892553) (lf 900819985864507444) (lf 1597603)) (node (lf 720660063086346376) (lf 17114783975) (lf 9150503904843137646664) (lf 720660063086346376)) (node (lf 1387172460461703204) (lf 3539325) (lf 6272559594774731063308) (lf 1387172460461703204)) (node (lf 7449747535) (lf 1144050654123114616) (lf 7449747535) (lf 7449747535))) (node (node (lf 1155211) (lf 69826572574823) (lf 1008922871206674484) (lf 1155211)) (node (lf 4228112407) (lf 3383707) (lf 8634058121173113978952) (lf 4228112407)) (node (lf 32439015923739) (lf 100064618266668) (lf 6272613642368306118676) (lf 32439015923739)) (node (lf 14295793812) (lf 10201366552) (lf 14295793812) (lf 14295793812))) (node (node (lf 1695919) (lf 9372022478413690945710) (lf 1008906378532044854) (lf 1695919)) (node (lf 11074289796) (lf 3522875) (lf 128657088397396) (lf 11074289796)) (node (lf 1450145) (lf 981884783653765174) (lf 7305676355290286866468) (lf 1450145)) (node (lf 122060489244874) (lf 1080973869248479260) (lf 122060489244874) (lf 122060489244874))) (node (node (lf 46732801187861) (lf 1859763) (lf 8634085132875273601078) (lf 46732801187861)) (node (lf 26941055082509) (lf 3408241) (lf 1080990361923141732) (lf 26941055082509)) (node (lf 927851487757353094) (lf 15033491552) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 15101313184) (lf 13422362668) (lf 15101313184) (lf 15101313184))))) (node (node (node (node (lf 1106053) (lf 15772475619) (lf 13690830892) (lf 1106053)) (node (lf 819742003801809030) (lf 958549) (lf 109957874253882) (lf 819742003801809030)) (node (lf 12819226795) (lf 3473779) (lf 7305586267904576503816) (lf 12819226795)) (node (lf 4899512329) (lf 1008926172627337306) (lf 4899512329) (lf 4899512329))) (node (node (lf 188423) (lf 1925227) (lf 123151745237044) (lf 188423)) (node (lf 32437539397651) (lf 3113076) (lf 8634031099575349706824) (lf 32437539397651)) (node (lf 7010591510958326464662) (lf 3473791) (lf 6272586616372495335436) (lf 7010591510958326464662)) (node (lf 53331750395977) (lf 918817891967991832) (lf 53331750395977) (lf 53331750395977))) (node (node (lf 81000834017446539126980612) (lf 140203907735787) (lf 819252) (lf 81000834017446539126980612)) (node (lf 10805829785) (lf 3211535) (lf 8855473093253559795784) (lf 10805829785)) (node (lf 1564735) (lf 128652189450284) (lf 7305649325995941199894) (lf 1564735)) (node (lf 8120868889) (lf 123151745122332) (lf 8120868889) (lf 8120868889))) (node (node (lf 1543675923) (lf 16175186096) (lf 8855337975369133785142) (lf 1543675923)) (node (lf 1515685) (lf 3514795) (lf 15033204832) (lf 1515685)) (node (lf 1613893) (lf 1138746) (lf 1071961177267748926) (lf 1613893)) (node (lf 69825498701915) (lf 16107044892) (lf 69825498701915) (lf 69825498701915)))) (node (node (node (lf 1204359) (lf 1603345245796859940) (lf 1144030862041055276) (lf 1204359)) (node (lf 1677910037) (lf 8121147495) (lf 14227767354) (lf 1677910037)) (node (lf 1450159) (lf 3219847) (lf 720650712538939400) (lf 1450159)) (node (lf 58829979623499) (lf 123154631262304) (lf 58829979623499) (lf 58829979623499))) (node (node (lf 1368199) (lf 131407411962027) (lf 981894675969933364) (lf 1368199)) (node (lf 119857371897994) (lf 140204243271902) (lf 13422592072) (lf 119857371897994)) (node (lf 1515703) (lf 100064886702108) (lf 7010483400919983849484) (lf 1515703)) (node (lf 1728595) (lf 100065759117336) (lf 1728595) (lf 1728595))) (node (node (lf 1187975) (lf 140203773485287) (lf 16643981364) (lf 1187975)) (node (lf 15100813457) (lf 3178801) (lf 9150666034429723279432) (lf 15100813457)) (node (lf 17114325167) (lf 123151745187847) (lf 6272613645666841002010) (lf 17114325167)) (node (lf 8120770585) (lf 123151745187868) (lf 8120770585) (lf 8120770585))) (node (node (lf 14161207443) (lf 811059) (lf 954863183272247350) (lf 14161207443)) (node (lf 1400875) (lf 3457381) (lf 15435874404) (lf 1400875)) (node (lf 55531042054213) (lf 1008918476045942860) (lf 891820483728162884) (lf 55531042054213)) (node (lf 1008928926708908190) (lf 426028) (lf 1008928926708908190) (lf 1008928926708908190)))) (node (node (node (lf 1335435) (lf 9076870067985174806694) (lf 16643981356) (lf 1335435)) (node (lf 88520954929301) (lf 17114800375) (lf 8486421118188385828936) (lf 88520954929301)) (node (lf 3959857203) (lf 3441021) (lf 999900281473581064) (lf 3959857203)) (node (lf 1495239061920055308) (lf 136348770959460) (lf 1495239061920055308) (lf 1495239061920055308))) (node (node (lf 13490135177) (lf 1071985919098699946) (lf 13690830900) (lf 13490135177)) (node (lf 15944730714125) (lf 3195139) (lf 136352864600136) (lf 15944730714125)) (node (lf 2039993) (lf 128652189450268) (lf 6051225691885624573972) (lf 2039993)) (node (lf 14295908548) (lf 8486421091800106762264) (lf 14295908548) (lf 14295908548))) (node (node (lf 1302663) (lf 9372026984762366017742) (lf 1080987063388209204) (lf 1302663)) (node (lf 1351717) (lf 3473717) (lf 123159530176596) (lf 1351717)) (node (lf 1144019320927797406) (lf 126452897726516) (lf 828752501724708890) (lf 1144019320927797406)) (node (lf 1558295504352788506) (lf 954873077803057180) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 29139004497941) (lf 2023635) (lf 126456051843126) (lf 29139004497941)) (node (lf 26941055131685) (lf 3424615) (lf 131956831289446) (lf 26941055131685)) (node (lf 918844288368394372) (lf 1117009265149542484) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 6510338081) (lf 123151745237036) (lf 6510338081) (lf 6510338081)))) (node (node (node (lf 1409359877) (lf 2040049) (lf 954863182198259764) (lf 1409359877)) (node (lf 828746454143238280) (lf 17114783927) (lf 116561655005256) (lf 828746454143238280)) (node (lf 1387172460461703188) (lf 3359103) (lf 7010429357724455305228) (lf 1387172460461703188)) (node (lf 13893198023) (lf 10200776728) (lf 13893198023) (lf 13893198023))) (node (node (lf 1269899) (lf 62129856897103) (lf 1080980466318344244) (lf 1269899)) (node (lf 14966595743) (lf 3178761) (lf 9150566955237920948296) (lf 14966595743)) (node (lf 1414164371814629418) (lf 100064886702124) (lf 828750302298767380) (lf 1414164371814629418)) (node (lf 6510256201) (lf 126454038577176) (lf 6510256201) (lf 6510256201))) (node (node (lf 7600842271574581133446) (lf 62129856716849) (lf 7527172402059630149686) (lf 7600842271574581133446)) (node (lf 1368103) (lf 3547567) (lf 131955623329876) (lf 1368103)) (node (lf 104465954111648) (lf 100064618643510) (lf 7305766427282834440228) (lf 104465954111648)) (node (lf 122060489179290) (lf 1117002666804314140) (lf 122060489179290) (lf 122060489179290))) (node (node (lf 83572884127876) (lf 1728691) (lf 1144014369366769718) (lf 83572884127876)) (node (lf 1351106279510458380) (lf 3441009) (lf 828743704423596040) (lf 1351106279510458380)) (node (lf 1646665) (lf 15033524320) (lf 1646665) (lf 1646665)) (node (lf 1843360) (lf 981894675969933356) (lf 1843360) (lf 1843360))))) (node (node (node (node (lf 1138821) (lf 15772442787) (lf 1008918473160097836) (lf 1138821)) (node (lf 819742003734659206) (lf 958517) (lf 1053952271081603130) (lf 819742003734659206)) (node (lf 1450033) (lf 3408249) (lf 675614716265152520) (lf 1450033)) (node (lf 5436416009) (lf 1053962168901124186) (lf 5436416009) (lf 5436416009))) (node (node (lf 319495) (lf 1630363545429098570) (lf 918844280247222324) (lf 319495)) (node (lf 50031738724379) (lf 1720444884563640414) (lf 9150539933640156676168) (lf 50031738724379)) (node (lf 9076653869361651925158) (lf 83572212269080) (lf 6493947545257412608012) (lf 9076653869361651925158)) (node (lf 62127843418185) (lf 10200973336) (lf 62127843418185) (lf 62127843418185))) (node (node (lf 79174300680324) (lf 140203907735783) (lf 15435874356) (lf 79174300680324)) (node (lf 123705863954585) (lf 3162391) (lf 9150620998433449492552) (lf 123705863954585)) (node (lf 69823216705591) (lf 136348770959404) (lf 891813891356016662) (lf 69823216705591)) (node (lf 8120967241) (lf 139646432804892) (lf 8120967241) (lf 8120967241))) (node (node (lf 10134659219) (lf 974947) (lf 9150485880549023481910) (lf 10134659219)) (node (lf 1515697) (lf 3375461) (lf 128657893703776) (lf 1515697)) (node (lf 55530505150531) (lf 123154631229498) (lf 107764488208452) (lf 55530505150531)) (node (lf 140202833862875) (lf 17046683676) (lf 140202833862875) (lf 140202833862875)))) (node (node (node (lf 1335431) (lf 13208400242012121219142) (lf 15033172012) (lf 1335431)) (node (lf 18143619768329) (lf 8121147447) (lf 112163608428616) (lf 18143619768329)) (node (lf 1450129) (lf 3375485) (lf 7305658325498614562824) (lf 1450129)) (node (lf 8043708269824413548682) (lf 1117015862219309152) (lf 8043708269824413548682) (lf 8043708269824413548682))) (node (node (lf 1630343) (lf 130857656139978) (lf 1035937872303685684) (lf 1630343)) (node (lf 981871590588432522) (lf 140204243271870) (lf 126457259802696) (lf 981871590588432522)) (node (lf 12416639129) (lf 1105948) (lf 7231979437793722482700) (lf 12416639129)) (node (lf 6107603027) (lf 109961363914776) (lf 6107603027) (lf 6107603027))) (node (node (lf 1302667) (lf 140203773485231) (lf 17046683700) (lf 1302667)) (node (lf 11476983971) (lf 3375413) (lf 126457528238156) (lf 11476983971)) (node (lf 17114325151) (lf 123151745187851) (lf 6493974574551758274586) (lf 17114325151)) (node (lf 1794139) (lf 900819985864507420) (lf 1794139) (lf 1794139))) (node (node (lf 12013756563) (lf 679987) (lf 8486457137089800208438) (lf 12013756563)) (node (lf 58827831877675) (lf 3506533) (lf 16107044964) (lf 58827831877675)) (node (lf 55531042086981) (lf 1117004867103031372) (lf 55531042086981) (lf 55531042086981)) (node (lf 1144037465621381278) (lf 123151745187884) (lf 1144037465621381278) (lf 1144037465621381278)))) (node (node (node (lf 1597579) (lf 1974503) (lf 17046683692) (lf 1597579)) (node (lf 88520954929289) (lf 16712130791) (lf 8633995070778330677320) (lf 88520954929289)) (node (lf 3959873587) (lf 3473789) (lf 891787498379329544) (lf 3959873587)) (node (lf 13758972100) (lf 1117019160485757030) (lf 13758972100) (lf 13758972100))) (node (node (lf 106507) (lf 1957999) (lf 1008918473160097844) (lf 106507)) (node (lf 18143888187405) (lf 3416479) (lf 139651399532616) (lf 18143888187405)) (node (lf 16711622809) (lf 136348770959388) (lf 6272586620770541846548) (lf 16711622809)) (node (lf 14295908500) (lf 116558433779736) (lf 14295908500) (lf 14295908500))) (node (node (lf 1695879) (lf 9372026984762366017710) (lf 1117015860944044084) (lf 1695879)) (node (lf 55528357404707) (lf 3522869) (lf 14227898452) (lf 55528357404707)) (node (lf 1564857) (lf 136348502523956) (lf 828755800259641370) (lf 1564857)) (node (lf 122610245066955) (lf 13422362652) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 46731190542357) (lf 2023603) (lf 128655075131446) (lf 46731190542357)) (node (lf 26941055131661) (lf 3359083) (lf 139653412798566) (lf 26941055131661)) (node (lf 954875284410613892) (lf 14630838362) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1843422) (lf 918844280247222316) (lf 1843422) (lf 1843422)))) (node (node (node (lf 4630814725) (lf 1974473) (lf 12214255668) (lf 4630814725)) (node (lf 828750302635278472) (lf 2039929) (lf 8043735289215570313288) (lf 828750302635278472)) (node (lf 11363716796102272647188) (lf 3383707) (lf 5682272791614206427148) (lf 11363716796102272647188)) (node (lf 14966972619) (lf 918817891967926296) (lf 14966972619) (lf 14966972619))) (node (node (lf 1400971) (lf 62129856897071) (lf 1117009263874179124) (lf 1400971)) (node (lf 14966579355) (lf 3211529) (lf 8634085142770878251080) (lf 14966579355)) (node (lf 1414164371814629402) (lf 1138732) (lf 7010483405318030360596) (lf 1414164371814629402)) (node (lf 8120967253) (lf 136349643374616) (lf 8120967253) (lf 8120967253))) (node (node (lf 3288473609) (lf 202317723713616) (lf 7822320307239519846454) (lf 3288473609)) (node (lf 12282355879) (lf 3490125) (lf 136353669906516) (lf 12282355879)) (node (lf 13624713411) (lf 1053942377691824182) (lf 891803991053746214) (lf 13624713411)) (node (lf 120410617757850) (lf 15033171996) (lf 120410617757850) (lf 120410617757850))) (node (node (lf 84022336846697872777953286) (lf 135255098540210) (lf 954873077803057210) (lf 84022336846697872777953286)) (node (lf 1351104630041640972) (lf 3457393) (lf 7305577260705321746440) (lf 1351104630041640972)) (node (lf 44535120453701) (lf 15704612970) (lf 44535120453701) (lf 44535120453701)) (node (lf 1859683) (lf 1035937872303685676) (lf 1859683) (lf 1859683))))) (node (node (node (node (lf 1204357) (lf 1603345245797105732) (lf 14227767340) (lf 1204357)) (node (lf 18143619768341) (lf 2023543) (lf 1080973869248479290) (lf 18143619768341)) (node (lf 62125695672337) (lf 3449251) (lf 693629114774667272) (lf 62125695672337)) (node (lf 110514207752328) (lf 1117012563684425818) (lf 110514207752328) (lf 110514207752328))) (node (node (lf 1122439) (lf 1630363545429098538) (lf 954873077803057204) (lf 1122439)) (node (lf 86871821664394) (lf 1720444884563640382) (lf 119860189937736) (lf 86871821664394)) (node (lf 9076653869361651925142) (lf 10201653272) (lf 828747003226963980) (lf 9076653869361651925142)) (node (lf 62128917192781) (lf 1080947480969248792) (lf 62128917192781) (lf 62128917192781))) (node (node (lf 112159649513604) (lf 140203907735759) (lf 15704342580) (lf 112159649513604)) (node (lf 10805780625) (lf 3490077) (lf 8855491107652069310536) (lf 10805780625)) (node (lf 12819292319) (lf 139647305891884) (lf 891795194960723990) (lf 12819292319)) (node (lf 6510157849) (lf 116553870114844) (lf 6510157849) (lf 6510157849))) (node (node (lf 10403094675) (lf 974931) (lf 7822338321638029361206) (lf 10403094675)) (node (lf 1450121) (lf 3391845) (lf 136354475212896) (lf 1450121)) (node (lf 46734412161093) (lf 13422878792) (lf 108863999836230) (lf 46734412161093)) (node (lf 140202833862863) (lf 1035951066443415580) (lf 140202833862863) (lf 140202833862863)))) (node (node (node (lf 1597575) (lf 13208400242012121219110) (lf 15435874348) (lf 1597575)) (node (lf 1677910025) (lf 8523800679) (lf 8043699260418551283784) (lf 1677910025)) (node (lf 1974449) (lf 3391869) (lf 891813890416492552) (lf 1974449)) (node (lf 8634058124478159274122) (lf 131950724382820) (lf 8634058124478159274122) (lf 8634058124478159274122))) (node (node (lf 9739988966106397196292) (lf 130857656139946) (lf 1080973869248479284) (lf 9739988966106397196292)) (node (lf 18143888236565) (lf 140204243140798) (lf 128656283091016) (lf 18143888236565)) (node (lf 16711622839) (lf 1138716) (lf 891789697402585100) (lf 16711622839)) (node (lf 14698586323) (lf 8043681219631762702360) (lf 14698586323) (lf 14698586323))) (node (node (lf 1433739) (lf 140203773452495) (lf 1008926169741606964) (lf 1433739)) (node (lf 12013887651) (lf 3391797) (lf 8486511192379956658252) (lf 12013887651)) (node (lf 140200551833775) (lf 123154631229492) (lf 6272631660065350516762) (lf 140200551833775)) (node (lf 1558297154224275530) (lf 12214255644) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 14161240211) (lf 13651122103079349665842) (lf 123157516910646) (lf 14161240211)) (node (lf 95668988559498) (lf 3539301) (lf 16643981412) (lf 95668988559498)) (node (lf 117111747322053) (lf 14228185172) (lf 117111747322053) (lf 117111747322053)) (node (lf 1843297) (lf 954863182198259756) (lf 1843297) (lf 1843297)))) (node (node (node (lf 1597587) (lf 2040039) (lf 1035951066443415596) (lf 1597587)) (node (lf 101715631349909) (lf 16712130743) (lf 8855355999663247949896) (lf 101715631349909)) (node (lf 12282388627) (lf 3506557) (lf 5682263784414951669772) (lf 12282388627)) (node (lf 13758972044) (lf 1117024658312331376) (lf 13758972044) (lf 13758972044))) (node (node (lf 221195) (lf 62129856929895) (lf 14227767348) (lf 221195)) (node (lf 1279038238836817932) (lf 3482023) (lf 981894676641169480) (lf 1279038238836817932)) (node (lf 34638576050203) (lf 139647305891868) (lf 6493947549655459119124) (lf 34638576050203)) (node (lf 117112082825364) (lf 123155503644696) (lf 117112082825364) (lf 117112082825364))) (node (node (lf 1695903) (lf 8855513644349823500462) (lf 900819985864540214) (lf 1695903)) (node (lf 55528894341157) (lf 3359035) (lf 126458065109076) (lf 55528894341157)) (node (lf 1515681) (lf 12214951990) (lf 999900282681540634) (lf 1515681)) (node (lf 122610245066907) (lf 109957874253852) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 46732801155093) (lf 1859795) (lf 8486511180285328752694) (lf 46732801155093)) (node (lf 24741897609229) (lf 3441003) (lf 1035951066443448416) (lf 24741897609229)) (node (lf 1630279) (lf 14630871130) (lf 1630279) (lf 1630279)) (node (lf 15101313184) (lf 954873077803057196) (lf 15101313184) (lf 15101313184)))) (node (node (node (lf 13221601413) (lf 2040009) (lf 1008906378532012084) (lf 13221601413)) (node (lf 828750302635262088) (lf 206716307161204) (lf 954873078876897352) (lf 828750302635262088)) (node (lf 1387172460461588500) (lf 3408255) (lf 5903651734897633214476) (lf 1387172460461588500)) (node (lf 16040714443) (lf 10200907800) (lf 16040714443) (lf 16040714443))) (node (node (lf 1663115) (lf 69826438324327) (lf 14630469684) (lf 1663115)) (node (lf 14966579351) (lf 3195149) (lf 1053952271081832520) (lf 14966579351)) (node (lf 1414164371814563866) (lf 123154631229484) (lf 891794095449096212) (lf 1414164371814563866)) (node (lf 8120868937) (lf 139648178307096) (lf 8120868937) (lf 8120868937))) (node (node (lf 5436219409) (lf 202317723713584) (lf 109963377180726) (lf 5436219409)) (node (lf 15503646887) (lf 3359067) (lf 139652204838996) (lf 15503646887)) (node (lf 13624729795) (lf 1116992772475125814) (lf 855785095679164458) (lf 13624729795)) (node (lf 999919527894007962) (lf 819228) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 100615985504407) (lf 991349) (lf 13422362682) (lf 100615985504407)) (node (lf 7449485359) (lf 3482023) (lf 666607517010395144) (lf 7449485359)) (node (lf 5436416071) (lf 16644104312) (lf 5436416071) (lf 5436416071)) (node (lf 6913040483) (lf 1080973869248479276) (lf 6913040483) (lf 6913040483))))))
set_option maxRecDepth 524288 in
private def p10165 : Prog := (q (q (ReplayFast.packedGroup 6 0x15602a81c70346023c0ed81e102f6009c0bf81f501220de404b81cc83b700b401381e10a2a07c40fa8378811f071c0f0802d005206040c28547011e0c9c09a809706fe07e40e28378839b07cc28541c7805a071c0c081850acd01560ed818100a9021606b811f010a082a02ac1a300aa076c0168185039a159a0edc0550346071c0e6c1fb012e002c001807a838f00b4013850f02fe144208dc2690235048e016802b024615720d1c1a3005a009c27e81850a7d015602a837883470604013817f09fd01560f78055038a0dfa0bac0d70415059e0ff8206810f00a40138086824700b4015802702fe0614286405580aa04d40914155802a0b2a091c21f01230c9c1bc81c706cd015601380550a26015401685690302023610f836680ab015402982a1052607b2043c08d012213ec0148027010e1402048c029011a009c284408d824602340488530824714ec044854082130a6c15640ab839a0294055850681ef00a418440e1860a074c10340b1848a0a6415540518402081a027c29b02920aba026c169040d00f610082f5044900ee16d82fa80730804104801585d20bba009c3630026038400a8039054204241a1822300a2013c026829505260d0412c8153068e08fc0a285628073004c027804d007a00e4091833301da0a841498153066e05142af4039802600e405282a1021200ec076837c807700f401d85548073004c058803901da03dc091c2a1021300fc01e810881ef00fc01d8123070902c6058803f0076048a058c577060d00e6027804d007a157c2bb8152802b055407080f700260d1419a8315007200ec1b68041002a068c1c3401587260db4027804d00720054002831d01620dcc0ba8153073205b40a2852c82ab03dc0b3801302aa0c5418e8387068a0cd41b68039007601040d1c0a50a4d055618a815482e30a6418d4155802603dc0b38155071a05c410e839682e30db41b98015000a069c1c9817502da15920aac36d06e60e3400a800502aa0da20b3c32f0346004c0b38051009a00ec1bb81eb02e1068e01f803b03c2076c00981a30541077e0ff82810601068e149837706f6078c1c04171814a155a0b3c01305420144026803f007609cc14981ed03bd05560b881a302ce1592070c0f706be004c0aa832b014a038419d4155802600fc01d83590247077413982a081ef02d41ab40e1807e00e4002803d0076155429380ed01ee0d740918552816b0a340eb40af82da081a009c0130679021617582d280270d8c0ab832f002204c4002807b010a00e4009803b015e038428b80b50a3a147c043832501b20ca409bc0d70a4103860988011000a01ec0578039026e055413140b581ea03dc05a854d01c2152228bc0390076145c07a80f70a6e03842994315807e00e40cb40b1807e00ec0f281da815f00f418a80af016202cc29c40af862a00e401e8519015e14a21c4c039007a00ec0528041071214940798522863b00fc01d831c871300e401e803b0a42153c07a8550863b06bc0ee431985660adc12e42fd85fa0aca18bc2b305d6081a18ac039007a00ec291854b016a14d2183c389028a0d62131c3070a7a02cc29541d18ade0742042c011009a0212121c24304c50c1e05780b10a350c0e1428582854f033c068827c81770a3c15340ad8176016a036c06d01590b2e0ff8208814f07fc165406780ce029a17fc16f03710bde0d781b285eb081c16d82f685e70a1415942e985aa046213ac1af0369081614481d784fe0c3a094c16303650486124805a8173080c116406f83ae01ba011c0b90242008a032c0650109048e118820501b101f616f81ce8087048c13a8128806b00d40214023804601f208ec2850239046e142811a823f0a1408f429f84fe0a7a105c2810415081e140820684130a0410442e3860e0bca16dc30705d10b6616d82d885ab0b6c16a42c985b60b22170c2e305c10b7617182dc858f0b8c16342eb85fe0baa161c31d05e90a8e18c82a285830c5c15142b3862a0a8a137c30304dd096e142856c831b00f42bd4179807e0632023c039008d03be01e80ee81e300f407840cd807a0332042c0290109011601c8044810300a4040406f807601ba053c03b014d057e0af8178804b017401240838052020a084c27104610126024825b0211063e01f818e82130b0408440018002012416182b28b0b00a405f8080862303240fd430f853e0a8c1828311061d15b6089811a82330a1408c430d84fe0a2414f402f83fe0b9a012c025005d0b5e18e82d686170a1408c830d053d00be00d802e857f0c2c15f430184de0a8c2b683008597082413782cb05c915ce2bc82088613016c0088080858b0c2416242c386160b0a055c03b01550b2e18e830085830b2c18482c085fb097c15bc2b705f902b601d80ac8637091415642cd859a0b5a15ac305056a0c3c2b9430d860a0b3e18882ce85730c6c15c8297861a0a8a097c297025e0a82189c31305450b3618e82cc85a3046c0cdc2a303360b422c1c2b5061e0a8a2c0c133054115fe14982ac85bf0c7416f457d860e0b422bdc10301dd15d60af85748af30a8c174819b860e0c4a0bcc02d033605e22bbc293054115d601f819b031915ce13f82a28ae3073c2b7c2a305be15b618e830c819b033407742e784fe0a7c104830503a70c4417340a98316074a037c06f015111be22f81c508dd) (ReplayFast.packedGroup 6 0x8540164009801200640138217092a124c2488497017a0fd2013c00903ee009c015849d046e00a2015c0270032011c015849a808f009c0048019094604d412282170981009e0048019008e07dc013849e808f1214241847d090200ae0b6818b00fa03e401e4019891a006424d4029819a12e200cc1f7001211fc013816d019a132415982eb0031009e25f84b7035a071c05283d68013096c00482210496080c14c82ab055a0304030806d04f900660c180ae8013096c00480190496070c13b827303c615d40ce805900ae026415880df02a500660158029095605b412284ac8013009c035821700d2067c0bc8009003200b424e847d07ee127c1e98047084e036402080a5026d00b60fb802d095501ae0138575044204f4101824b00ba0262013c25b004d01a61fa8493092207dc15982eb0596035c212402d82da0acc12282eb07fa05d42164027804e0884101824b046500ae24c822d0925009e013802b052615fc153824d01dd00ae0e182208053129411684a0804f040c077808d019e01aa00dc16d011d003e0f281f4801b063c252400b80d20202001c00f001a00a4001800b003601ec013801b064d00a6072800c804f0564043401b801a00a4013815901390036129828f001a00b4013818702c6086400d8350801b094c12b800d02560ce400a835a801b00ac0138003001a03640744257816a094e147802d004e061c1c88219072a0d540b1822f02cd006e00d8352849f0a5415042458502023a120c2e505de0b5c16482d500a9088e13d81b483ab0454089841e8333088c2064049833201220a9c2ab02a506760ea819d03c508c606b81728047065c0118194845f0a142bc404d83fe01320d3c1a704c1024613f8090845b09fc0ab41c3849602e20bfc28902fd07060e181c08457037406f825683a302940e841fd81be02ea0fbc2810506127a01dc2390075070e12283ad0386126a08ec1130239079e14c81e7049e0aaa0b9c28b061502b60d3825c807f00fc0ce80ac816709cc13d8126807707fc01d40558226035c0b980ed00aa02cc08e406b855208ac13e406980d201aa090c19d0241031606281f68327078402740a38082064a000c0a1014600020eec27f05f907660e183a4834b086426b418f80f20f6a02fc1c30771012602f804882e7044c0b0c0ed028104f6101824b045d04860b081d5031d00d60ee803503b1005606b80148187030c0a4810902b6031c090407d835a08040b68207031601f2010c0210365046e101825281ff090405c4025804a095c0d082ae802f07f41184007800e005a078c1150279012607f8048802f005c0b9401581e2099400a40f182360a7a068c1a502d200ee12e803b040d030e061814702b5023607880ef01a208b2007c00f01190a3e007836684d7035c165409d8262027212dc2930b010946039825a848f0a6412882ac8243091c0904263829a052c02d4259845e0174109425583c207da129c241045d078e0b0817883b7078c0ed406b80d609f208bc11702490446089811108b1070626e83bd038212ca122c1bf03960ed211fc40703860e7a04bc09709b108de0b6816b091d089614080d70ae502f611b80bc841307241dc4015802a0822105c0710415088e0de84068417058c0dc41f3851a11c205ec2810b060a5c05e82f90586097c07981f280fb01f417241f98502160a037c28100dd07ce10082268073035c01c4119850a035c189857d05b60464135820882030a0405e40f9846a078407c40a985320ab2045c1ad0151019e0808067011613720f8c10100ce078c26e410189a60404273419f833a067c07c41ef851a10720f6c44103920e920f1c1c9038a0eb20edc3b7039612a20e6c1110319071e14b82df015106ee0e284b483470ae4152419b834e0c6200ac269002906460e284ae831b0a14168418585020332041c27f010611320c1c26503ad060610284f082ff0a2c27a415d835e06cc13a815d004205ca0bdc0710369055e145830e826b05b40b5849482470b541348118805f035c148802e82370c14167811904d60b9a080c1bf095103f603c8283012103e614982aa81eb0a0418740e385160a7a070c111023103361008316817b08042b940bb8256010a055c1c509c9026e0de84e281330a641094097837e12ba048c58306260c142be811b053d023e0ff83168117071424d404b80960272044c2390175020e2c18305061901be0cd811e80cf06ec0de84b280cb06f42254063851e023a030c0bd00dd017608080cc80ab035c07e405382920422022c0610089012e0418065013d00d605e8066804b094c02c82548047007c022401b851607fc070829e801f003c00d81810052009c0bf85048037003c0c080550116071c00d837f026a0c9a00dc00f02fe015403881bf012e014c0138375065a02ac1b0400f81320154014802d001e1514044802700e2026c193400f813200b4072800f030a1582007c0f900aa026402580630112017400d817b005a048c01282bb057a0b1415f80e3001e0614297400f801e000c011819102e5008e016800d006a024407a8023031a1562031c02d005206142a34023805a00a42a1855b00c6008a07cc099005a06140c1856a8133009c01680550a1e055c013802d0052140c04580710131012e02580030089026604c8326812f09d41b7409181f200d2047c2390419)) (q (ReplayFast.packedGroup 6 0x2009c273036610da003c0070016003c00280130036101401284ce80370014005800f000e004c13f8015082e0fcc145811303be006c04781ab02521022009c27f08a60fb4228843507960a2c0ff80410026014c11a80d103f2002404782f10066058c043820c80270a2c1e5827f0846075400d82c1011e077c21c82c702c606ac17b81b7089e01c405280b6800f002c007800504fe004c0298235003e0724010800707660e74012c1ff0449001e0cd822f000d00861d3819b0745007e0028029002a08b420b40138042012c0eb400b801e0014087800b043a00240e281bf002600dc19f833106d60d941c48383063a0dc2009c00b0026003c087821d001207140028111003e103406b802502e6133a012c1690049004e007821d0012071400280c1017a004c1e5400b800a002a010c1c9004100a600281ec804b035c0ba82ef05aa090c07084790482116200fc3e704620f0a009c1ff07da01041a6834b069e043c10e80370012107c2118169009a0b9417682ef05ae0b0c16e82c90146090c22380ed00da089c07d80a1009100460de83c6801f027410c8005013d003604981ff0999002e10e81da800f0f0413583a0800b0c440068005000e052414d804f0026026c0eb400783020016003800d025600bc0078149008a009c0058029000a004403d8223015d002e0a4829b009e004c029812b049a0374012800a802704ac06f81fd022e1612007c083040a005420a400786220034053800f0256043c0a48045004e01540ad80cb043a03dc0598006801f0874102803e801b003403e803c801b00bc009800f040a003404b400f802600bc01e801f001b003c006401380b200bc009803d003e081427080fd07d1007e00a82050122102c03c83c4802704c414c81e7049602a40a6802d002600c4046801e807b07bc0eb4013821a042c009802a805f08fc0288015007900861d2839f07560ee401783ba800f06d401081b3000e01ea062c4f709f202b426840c383e6075a054c24b015102ae22981bd0875026604c81d6813f081404f40478156011a01fc03f077d02560968094813f06ec2744095812a03a2012c12b04e209e40a4809f00490256096815b012a02ea036c3ed00da108a025c28b051a11da011c43f014a0f22007c131019200cc011804a801b003c00680b508ce06fc22d400d84fe030c05a847508c211741e681ad001a071a061c1bf016a11a2060c435038a109205ec42d038a114205cc441038a10a2058c14b048d02be14d81270b0a0aba053c29d043a0702045c08b0955027e14d814f01ba049204ec17f03ad026e14584ea81330994049403582ba00d200cc2030031025e05a847a81270a042b9408d842203a2045c1cb077100e60b7803880b301640eb408782ee061a03ec07d0103082c04840018002050201cc1b3032a04840fa4037825a00e2000c037000101fe05a846e80fb09fc18981d705b60994146820708e101ce10484e280db04540b0406180da018421c406d837a10da035c41f037a106a034c0c9013d01860de844080bf06f426c405b8136135202cc28b051a11ca01ac03504e9015e145844480ab053c1248108808704b40a3807f0085011614d81510089014602f84d4808f064425e4035835e00d2010c021036900fe0e584b4807b076421b4029807a00aa013c04f0342014a00cc02701710026004821b003212ca011c1e901890066004827f0b060c1407182150959002612d8008801b029422b40098012132c00680b508c50036004842f07b2132c255828105460b54164829705ae014c24383ff00aa131c125815709850026255828105660bac15182d505920a5c16b800907b610c42448401007e015416584c9098a092c10181c305320032004c009004612ac14082b3056e0bac0eb8265040e00640b1814900a604b411a825f020a06cc0dc815b012602ca011c4ab050200241ea82a305aa008c1d8843100e600fc08f402385020acc17582a305aa075c1328267051a081c0b182f7005211fc0118046805310ac01483ae804b009415640478752094420c400b8016010a016c149002600b2022c1e9055d00fe21880d7080100f606581fa8007000c01f40398006030a016c00304c500ae001805a805301cc048402782be084a004c0090aee04cc004c067001e009c10d8008804f019c0fd80c90381008e0c981d0803f080c12c4009801215dc0998008801b057c12c40098012127c2528427002a0fda004c1f7095611fc00484bb035a10c4089840101ae009c00f802308ca035c0a1800c804f0a1c14c80a70989007e00f82ac801b0f6c00680a5023a0b3407840238226014c00fc0d700720554264824b098900260fb8009095612c400f842b002a0fea00fc1ad05660adc00c8149009e014c0f082350ae2097c0c481050046009c0ad8195032e007c0224027825a07c2011c149004e056c0658022804f04b40e04019816a117a004c0190436002200cc48d094e11fc00481f70956006401384a3094a062c16082e102ae128405881e1039e099c0eb4027804e02c40f0807d012e1322013c1f7035a05b4014818b040201f4028802703c20b94175823505560b7c1618287011608a409c826e8053023c2604027831600f200cc47f001207dc00c84a505460b640ab84a1016203fc0b8811b03c206240a180eb0ae209b409d40198012) (q (ReplayFast.packedGroup 5 0x1112002c005054201c4139824f000e06d426b4007849e0014222807907c1001610d821f000e0014150807104e615dc0da84df09b6006426a801f028a122a003c007001201e42bb83e48013001c2bb844c800f001c038800900f201dc1cd80c900d2086c10f80e707c600641ef815b0286007a004c00705060a8414383c900ea0e9410d84490472005a003c0090882086c10f84490032001c221400980f2086c10f801907ba0f7c1f1800782d60042002c12f000a001c03c83ce800f00240038005025e11ac01283ee8013001c002824f025e11b403c83d0800f0a84139817a800b04bc20e400180020c4400240018002016c000800d053a004c033818503ae024414581b10349000e00180c280030024000807103ae02440034009800201c404880b8800300240e2801905fe0004069801b088e040422140098882007417f81b9008e058c0c284e2800b00140398005011600bc01c80050002034c00d8442800b00240028446801300bc0108023030a02640b180d3037201c404883a50396002401c8000804700bc102818502c606e403880910899008601781ed01020612002c005005d007e04481ff04720c7c190832303a60b8c15b816700c605f412e401380c2004a00ec00101a6006e13f82a30246075a00cc429095611fc0898019095a055406b83f88033085c2598009096a0c3418283030851005e06482550345004e22a8065087900460d4803a801f035c037400d80be1392001c00d000a000a006c00f001a00540cc400f801a02d4035400d862200ba005c29b0496037c10c8018800b020400240078432015a002c27f01ea099418b400383de03d2000c00f000602c40008215000e002c06f814900a6009c0218095046a041408681dd071e00aa001c0050002003c003800b001a014c11a8027009e052413f83130b060b8c17c80c50516000c082825f09d9000e11a8131012a056c06d80dd00ba08ac063820f0006005a006c10f043a00dc00481c50715002e00080c2800f00140398001801e001414e8001000e037c0a4804f004e02ec05f821900ce00d40f540078002001410c807e8003003c005800700020044009840301ae0032009c053046a004c06b82f3056e02b4208401383f20be4056809303fe13ca008c001002a02d41f84001801e001c005800100a608d4219827f0b060be40568448800300140078007001610cc1f58421088a09fc18982db052e0b5c0fc82f9037a023c16581630026000417b8449015a069c11a80f3055a050c011813e800309fc18982db059603540478165003a0a5c16b81f905f206f4055801100d60d2405681a7022a08ec11e80f3020e) (ReplayFast.packedGroup 3 0xa00040018119000d000600084ee800f000422540038826000600182b5000e0004005800901360a7a004c009053e0004003828b00161112004c0010012002c0034009853e0a2c1348265031a01c4117820702c606c40dc84d6800f0c342268415061a005427840058266086c002812f083a00142bb844d0012087c0068007000a006400f814508410036002844280131124002c009000a058c003812f050a023c2384005801200141508273025e087c238801903660fc4234816b0109002600281cc800f001c002824f09d6003c2074007849e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10165 : (runProg 5 (evenMask 217) (s10165,get4 s10165 0) p10165).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  intro h28 h30 h43 h44 h46 h54 h61 h64 h84 h94 h96 h104 h107 h108 h114 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u96 (R u94 Z1530 94) 96) 126)
  have u90 := (R u126 (R u96 (R u94 Z1539 94) 96) 126)
  have u86 := (R u126 (R u96 (R u94 Z1541 94) 96) 126)
  have u78 := (R u126 (R u96 (R u94 Z1542 94) 96) 126)
  have good : Claims4 f s10165 := ⟨⟨⟨⟨⟨(R u1 Z18 1),(R u57 Z2512 57),(R Z5256 u86 86),(R u1 Z18 1)⟩,⟨(R Z541 u107 107),(R u62 (R u57 Z2970 57) 62),(R Z5524 u93 93),(R Z541 u107 107)⟩,⟨(R u71 Z1167 71),Z3833,(R Z6754 u28 28),(R u71 Z1167 71)⟩,⟨(R u44 Z1827 44),(R (R Z4620 u43 43) u107 107),(R u44 Z1827 44),(R u44 Z1827 44)⟩⟩,⟨⟨(R u65 Z70 65),(R u116 (R Z2713 u114 114) 116),(R (R (R (R Z5331 u43 43) u90 90) u93 93) u107 107),(R u65 Z70 65)⟩,⟨Z602,(R (R (R Z3120 u108 108) u122 122) u128 128),Z5667,Z602⟩,⟨Z1358,Z3883,Z6918,Z1358⟩,⟨(R u71 Z2023 71),(R Z4781 u86 86),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨Z267,Z2852,(R (R (R Z5383 u43 43) u90 90) u107 107),Z267⟩,⟨(R u71 Z751 71),Z3382,Z5698,(R u71 Z751 71)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4236 u86 86),(R Z7192 u28 28),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2257 44),Z4895,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z2904 u52 52) u54 54) u64 64),Z5446,(R u71 Z362 71)⟩,⟨(R u84 Z1007 84),Z3739,(R Z5778 u114 114),(R u84 Z1007 84)⟩,⟨(R u65 Z1703 65),(R (R (R Z4386 u43 43) u93 93) u107 107),(R Z7713 u104 104),(R u65 Z1703 65)⟩,⟨Z2401,(R (R (R Z5024 u43 43) u78 78) u107 107),Z2401,Z2401⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z2582 u52 52) u54 54),(R Z5270 u86 86),(R u65 Z23 65)⟩,⟨Z548,(R u57 Z3019 57),(R Z5530 u93 93),Z548⟩,⟨(R (R Z1207 u20 20) u32 32),Z3866,(R Z6783 u28 28),(R (R Z1207 u20 20) u32 32)⟩,⟨Z1871,Z4648,Z1871,Z1871⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z2744 u54 54) u61 61),(R (R (R Z5354 u43 43) u90 90) u107 107),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z647 u78 78),Z3255,(R (R Z5673 u43 43) u107 107),(R Z647 u78 78)⟩,⟨Z1392,(R Z4028 u114 114),Z6934,Z1392⟩,⟨Z2047,Z4801,Z2047,Z2047⟩⟩,⟨⟨(R u7 Z317 7),Z2860,(R (R (R Z5387 u43 43) u90 90) u107 107),(R u7 Z317 7)⟩,⟨(R u96 Z803 96),Z3534,Z5703,(R u96 Z803 96)⟩,⟨(R u96 Z1586 96),(R Z4273 u90 90),Z7293,(R u96 Z1586 96)⟩,⟨(R u44 Z2261 44),(R (R (R (R Z4943 u43 43) u78 78) u90 90) u107 107),(R u44 Z2261 44),(R u44 Z2261 44)⟩⟩,⟨⟨(R u65 Z427 65),(R u57 Z2941 57),(R (R Z5464 u43 43) u107 107),(R u65 Z427 65)⟩,⟨(R u84 Z1017 84),Z3778,(R (R Z5801 u43 43) u107 107),(R u84 Z1017 84)⟩,⟨Z1724,Z4508,(R Z7751 u28 28),Z1724⟩,⟨Z2437,(R (R Z5046 u78 78) u114 114),Z2437,Z2437⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u116 Z2649 116),(R (R (R Z5282 u43 43) u86 86) u107 107),(R u65 Z28 65)⟩,⟨Z557,(R u57 Z3033 57),(R Z5657 u114 114),Z557⟩,⟨(R u57 Z1239 57),Z3875,(R (R Z6843 u28 28) u104 104),(R u57 Z1239 57)⟩,⟨Z1924,(R Z4686 u114 114),Z1924,Z1924⟩⟩,⟨⟨(R u84 Z184 84),(R (R Z2770 u118 118) u125 125),(R Z5361 u90 90),(R u84 Z184 84)⟩,⟨Z654,(R Z3263 u125 125),(R (R Z5677 u43 43) u107 107),Z654⟩,⟨(R u96 (R u84 Z1437 84) 96),(R Z4096 u78 78),(R Z7043 u28 28),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u44 Z2151 44),Z4847,(R u44 Z2151 44),(R u44 Z2151 44)⟩⟩,⟨⟨(R u71 Z326 71),Z2869,(R Z5398 u90 90),(R u71 Z326 71)⟩,⟨(R u65 Z856 65),Z3566,(R Z5738 u114 114),(R u65 Z856 65)⟩,⟨Z1598,(R (R Z4290 u90 90) u114 114),Z7309,Z1598⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z4961 u78 78),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨Z440,(R u121 Z2955 121),(R (R (R Z5475 u43 43) u107 107) u114 114),Z440⟩,⟨(R (R Z1073 u86 86) u93 93),Z3786,(R (R (R Z5806 u43 43) u107 107) u114 114),(R (R Z1073 u86 86) u93 93)⟩,⟨Z1760,Z4564,Z1760,Z1760⟩,⟨(R u44 Z2459 44),(R (R (R Z5213 u43 43) u86 86) u107 107),(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u116 (R u84 Z2702 84) 116),(R Z5315 u90 90),(R u65 Z33 65)⟩,⟨(R Z594 u108 108),(R u121 Z3055 121),Z5661,(R Z594 u108 108)⟩,⟨(R (R Z1310 u28 28) u30 30),Z3879,Z6889,(R (R Z1310 u28 28) u30 30)⟩,⟨(R u7 Z1987 7),Z4732,(R u7 Z1987 7),(R u7 Z1987 7)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z2830,(R Z5375 u90 90),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z722 7),Z3341,Z5683,(R u7 Z722 7)⟩,⟨Z1464,(R Z4194 u86 86),Z7070,Z1464⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z4870 u43 43) u107 107) u114 114),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩⟩,⟨⟨(R u71 Z332 71),Z2877,(R Z5424 u93 93),(R u71 Z332 71)⟩,⟨(R (R (R Z915 u86 86) u90 90) u114 114),Z3596,(R (R Z5757 u43 43) u107 107),(R (R (R Z915 u86 86) u90 90) u114 114)⟩,⟨(R u96 (R u94 Z1646 94) 96),Z4340,Z7505,(R u96 (R u94 Z1646 94) 96)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z4999 u78 78),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩⟩,⟨⟨Z459,(R u121 Z2962 121),Z5490,Z459⟩,⟨Z1088,Z3827,(R Z5854 u114 114),Z1088⟩,⟨(R Z1813 u107 107),(R (R Z4594 u43 43) u107 107),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z5249 u43 43) u86 86) u107 107),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R (R Z2505 u104 104) u108 108) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u121 Z2544 121),(R (R (R Z5259 u43 43) u86 86) u107 107),(R u65 Z19 65)⟩,⟨(R Z544 u107 107),(R u62 (R u57 Z2971 57) 62),(R (R Z5526 u93 93) u114 114),(R Z544 u107 107)⟩,⟨(R u71 Z1169 71),Z3839,Z6757,(R u71 Z1169 71)⟩,⟨(R u44 Z1833 44),Z4624,(R u44 Z1833 44),(R u44 Z1833 44)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z2719,(R (R Z5333 u90 90) u93 93),(R u7 (R u1 Z99 1) 7)⟩,⟨Z605,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z5668,Z605⟩,⟨Z1388,Z3884,Z6920,Z1388⟩,⟨Z2041,(R Z4788 u90 90),Z2041,Z2041⟩⟩,⟨⟨Z270,Z2853,(R (R (R (R Z5384 u43 43) u90 90) u107 107) u114 114),Z270⟩,⟨(R u96 Z790 96),Z3384,Z5699,(R u96 Z790 96)⟩,⟨Z1553,(R Z4240 u86 86),Z7208,Z1553⟩,⟨(R u44 Z2258 44),(R (R Z4930 u78 78) u86 86),(R u44 Z2258 44),(R u44 Z2258 44)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z2928 u104 104) u118 118) u128 128),Z5451,(R u1 Z389 1)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z3763,(R (R (R Z5796 u43 43) u107 107) u114 114),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1712,(R (R (R Z4388 u43 43) u93 93) u107 107),(R Z7740 u28 28),Z1712⟩,⟨Z2404,(R (R (R Z5026 u43 43) u78 78) u107 107),Z2404,Z2404⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z2586 u52 52) u54 54),(R Z5276 u86 86),(R u65 Z25 65)⟩,⟨(R u44 Z550 44),(R u57 Z3020 57),(R (R (R Z5542 u43 43) u93 93) u107 107),(R u44 Z550 44)⟩,⟨(R u96 (R u84 Z1213 84) 96),Z3868,(R Z6788 u104 104),(R u96 (R u84 Z1213 84) 96)⟩,⟨Z1879,(R Z4652 u114 114),Z1879,Z1879⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z2758,(R Z5355 u90 90),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z649 u78 78) u93 93),(R (R Z3258 u125 125) u128 128),(R (R (R Z5674 u43 43) u107 107) u114 114),(R (R Z649 u78 78) u93 93)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z4064 u78 78),Z6937,(R u96 (R u84 Z1425 84) 96)⟩,⟨Z2083,(R (R Z4804 u43 43) u107 107),Z2083,Z2083⟩⟩,⟨⟨(R u71 Z319 71),Z2862,(R (R (R Z5388 u43 43) u90 90) u107 107),(R u71 Z319 71)⟩,⟨(R u96 Z804 96),Z3545,Z5705,(R u96 Z804 96)⟩,⟨(R u96 Z1588 96),(R Z4285 u90 90),Z7295,(R u96 Z1588 96)⟩,⟨(R u44 Z2262 44),(R (R Z4945 u78 78) u90 90),(R u44 Z2262 44),(R u44 Z2262 44)⟩⟩,⟨⟨(R u65 Z428 65),(R u57 Z2946 57),(R Z5467 u114 114),(R u65 Z428 65)⟩,⟨Z1023,Z3780,(R (R (R Z5802 u43 43) u107 107) u114 114),Z1023⟩,⟨Z1726,Z4528,(R Z7798 u104 104),Z1726⟩,⟨(R Z2449 u107 107),(R (R (R (R Z5199 u43 43) u86 86) u90 90) u107 107),(R Z2449 u107 107),(R Z2449 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2665,(R (R (R Z5283 u43 43) u86 86) u107 107),(R u65 Z29 65)⟩,⟨Z573,(R u121 Z3045 121),Z5658,Z573⟩,⟨(R u57 Z1242 57),Z3876,(R Z6845 u28 28),(R u57 Z1242 57)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z4688 u114 114),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩⟩,⟨⟨(R u84 Z187 84),(R Z2771 u125 125),(R (R (R Z5364 u43 43) u90 90) u107 107),(R u84 Z187 84)⟩,⟨Z657,Z3319,(R (R Z5678 u43 43) u107 107),Z657⟩,⟨(R u96 (R u84 Z1438 84) 96),(R Z4108 u78 78),Z7054,(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),Z4854,(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩⟩,⟨⟨(R u71 Z327 71),Z2872,(R Z5400 u90 90),(R u71 Z327 71)⟩,⟨Z864,Z3568,(R (R Z5754 u43 43) u107 107),Z864⟩,⟨(R Z1605 u93 93),(R Z4294 u90 90),(R Z7310 u28 28),(R Z1605 u93 93)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z4992 u78 78),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨Z452,(R u121 Z2956 121),(R (R Z5476 u43 43) u107 107),Z452⟩,⟨Z1077,Z3787,(R (R Z5808 u43 43) u107 107),Z1077⟩,⟨(R Z1761 u114 114),Z4584,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u44 Z2461 44),(R (R Z5228 u86 86) u93 93),(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u116 (R u84 Z2710 84) 116),(R Z5317 u90 90),(R u1 Z37 1)⟩,⟨(R Z596 u108 108),(R u121 Z3057 121),(R (R Z5663 u43 43) u107 107),(R Z596 u108 108)⟩,⟨(R (R Z1311 u28 28) u30 30),Z3880,Z6892,(R (R Z1311 u28 28) u30 30)⟩,⟨(R u71 Z2016 71),(R (R (R Z4742 u43 43) u78 78) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z2831,(R Z5379 u90 90),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z740 71),Z3351,Z5685,(R u71 Z740 71)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4196 u86 86),(R Z7072 u28 28),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2253 44),(R (R Z4871 u43 43) u107 107),(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R u71 Z333 71),Z2888,Z5443,(R u71 Z333 71)⟩,⟨Z917,Z3620,(R (R Z5758 u43 43) u107 107),Z917⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z4346 u114 114),Z7532,(R (R u96 Z1657 96) u128 128)⟩,⟨(R (R Z2345 u110 110) u125 125),(R Z5000 u78 78),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R u121 Z2963 121),(R Z5498 u114 114),(R (R Z487 u78 78) u90 90)⟩,⟨(R (R Z1100 u30 30) u54 54),Z3828,(R Z6738 u28 28),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1818,(R (R Z4596 u43 43) u107 107),Z1818,Z1818⟩,⟨(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R Z5250 u86 86),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2506 u104 104) u108 108) u110 110) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u121 Z2551 121),(R Z5261 u86 86),(R u65 Z20 65)⟩,⟨(R Z545 u107 107),(R u62 (R u57 Z2972 57) 62),(R Z5528 u93 93),(R Z545 u107 107)⟩,⟨Z1182,Z3859,(R Z6759 u104 104),Z1182⟩,⟨(R u44 Z1836 44),Z4636,(R u44 Z1836 44),(R u44 Z1836 44)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z2740 u54 54) u61 61),(R Z5352 u90 90),(R u7 (R u1 Z100 1) 7)⟩,⟨Z609,(R (R Z3232 u61 61) u64 64),Z5670,Z609⟩,⟨Z1389,(R Z3988 u90 90),Z6921,Z1389⟩,⟨Z2042,(R (R (R Z4790 u43 43) u90 90) u107 107),Z2042,Z2042⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z2856,(R (R (R Z5385 u43 43) u90 90) u107 107),(R (R Z294 u78 78) u86 86)⟩,⟨Z791,Z3422,Z5700,Z791⟩,⟨Z1566,(R Z4248 u86 86),(R Z7250 u28 28),Z1566⟩,⟨(R u44 Z2259 44),(R (R Z4936 u78 78) u86 86),(R u44 Z2259 44),(R u44 Z2259 44)⟩⟩,⟨⟨(R u65 Z415 65),(R u57 Z2939 57),Z5452,(R u65 Z415 65)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z3775,(R (R Z5798 u43 43) u107 107),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1718,(R Z4396 u93 93),(R (R Z7743 u28 28) u104 104),Z1718⟩,⟨Z2430,(R (R (R Z5028 u43 43) u78 78) u107 107),Z2430,Z2430⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z2634 u52 52),(R (R (R Z5278 u43 43) u86 86) u107 107),(R u65 Z26 65)⟩,⟨Z551,(R u57 Z3022 57),(R (R Z5654 u43 43) u107 107),Z551⟩,⟨(R u96 (R u84 Z1225 84) 96),Z3873,Z6811,(R u96 (R u84 Z1225 84) 96)⟩,⟨Z1919,Z4668,Z1919,Z1919⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z2766 u118 118) u125 125),(R Z5358 u90 90),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z651 u93 93),(R (R Z3259 u125 125) u128 128),(R (R Z5675 u43 43) u107 107),(R Z651 u93 93)⟩,⟨(R u96 Z1426 96),(R (R (R Z4086 u43 43) u78 78) u107 107),Z7001,(R u96 Z1426 96)⟩,⟨(R u57 Z2089 57),(R (R Z4840 u43 43) u107 107),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u71 Z324 71),Z2866,(R (R (R Z5389 u43 43) u90 90) u107 107),(R u71 Z324 71)⟩,⟨(R u65 Z849 65),Z3563,(R (R Z5720 u43 43) u107 107),(R u65 Z849 65)⟩,⟨(R u96 Z1589 96),(R Z4287 u90 90),Z7296,(R u96 Z1589 96)⟩,⟨Z2295,(R Z4954 u78 78),Z2295,Z2295⟩⟩,⟨⟨(R u65 Z430 65),(R u57 Z2947 57),Z5468,(R u65 Z430 65)⟩,⟨Z1032,Z3782,(R (R (R Z5804 u43 43) u107 107) u114 114),Z1032⟩,⟨Z1729,Z4548,Z1729,Z1729⟩,⟨(R Z2452 u107 107),(R (R Z5201 u86 86) u90 90),(R Z2452 u107 107),(R Z2452 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u116 (R u84 Z2699 84) 116),(R (R (R Z5284 u43 43) u86 86) u107 107),(R u65 Z30 65)⟩,⟨Z577,(R u121 Z3046 121),Z5659,Z577⟩,⟨(R u57 Z1248 57),Z3877,(R Z6864 u104 104),(R u57 Z1248 57)⟩,⟨(R (R (R Z1971 u104 104) u110 110) u118 118),Z4702,(R (R (R Z1971 u104 104) u110 110) u118 118),(R (R (R Z1971 u104 104) u110 110) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z2825,(R Z5366 u90 90),(R u7 (R u1 Z195 1) 7)⟩,⟨Z663,Z3331,(R (R Z5679 u43 43) u107 107),Z663⟩,⟨(R u84 Z1440 84),(R Z4116 u78 78),Z7056,(R u84 Z1440 84)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R Z4859 u43 43) u107 107),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩⟩,⟨⟨(R u71 Z329 71),Z2873,(R Z5401 u90 90),(R u71 Z329 71)⟩,⟨Z871,Z3570,(R (R (R Z5755 u43 43) u107 107) u114 114),Z871⟩,⟨(R u96 (R u94 Z1633 94) 96),(R Z4306 u90 90),(R Z7333 u28 28),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2332,(R (R (R Z4993 u43 43) u78 78) u107 107),Z2332,Z2332⟩⟩,⟨⟨Z453,(R u121 Z2957 121),(R (R Z5477 u43 43) u107 107),Z453⟩,⟨Z1079,Z3801,(R (R Z5810 u43 43) u107 107),Z1079⟩,⟨(R Z1763 u114 114),(R (R Z4590 u43 43) u107 107),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R Z5247 u86 86),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R u116 (R u84 Z2711 84) 116),(R (R (R Z5318 u43 43) u90 90) u107 107),(R u1 Z45 1)⟩,⟨(R Z597 u108 108),Z3071,Z5664,(R Z597 u108 108)⟩,⟨(R Z1312 u28 28),Z3881,Z6901,(R Z1312 u28 28)⟩,⟨(R u71 Z2018 71),(R Z4773 u86 86),(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z2832,(R Z5380 u90 90),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z746 71),Z3352,Z5689,(R u71 Z746 71)⟩,⟨(R (R Z1470 u30 30) u61 61),(R (R (R Z4220 u43 43) u86 86) u107 107),Z7073,(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2254 44),(R (R Z4874 u43 43) u107 107),(R u44 Z2254 44),(R u44 Z2254 44)⟩⟩,⟨⟨(R u7 Z340 7),(R (R (R Z2899 u52 52) u54 54) u64 64),Z5444,(R u7 Z340 7)⟩,⟨(R u84 Z948 84),Z3677,(R (R Z5759 u43 43) u107 107),(R u84 Z948 84)⟩,⟨(R u65 Z1692 65),Z4356,(R Z7613 u104 104),(R u65 Z1692 65)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R (R Z5022 u43 43) u78 78) u107 107),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩⟩,⟨⟨Z514,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z5522 u93 93),Z514⟩,⟨(R (R Z1101 u30 30) u54 54),Z3829,Z6741,(R (R Z1101 u30 30) u54 54)⟩,⟨Z1819,(R (R Z4608 u43 43) u107 107),Z1819,Z1819⟩,⟨Z2507,(R Z5253 u86 86),Z2507,Z2507⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2581 u52 52) u54 54),(R (R (R Z5268 u43 43) u86 86) u107 107),(R u65 Z21 65)⟩,⟨Z547,Z3018,(R Z5529 u93 93),Z547⟩,⟨Z1198,Z3861,(R Z6774 u104 104),Z1198⟩,⟨(R (R Z1866 u104 104) u108 108),Z4644,(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z2741 u54 54) u61 61),(R Z5353 u90 90),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z646 u78 78) u93 93),(R (R Z3233 u61 61) u64 64),(R (R Z5672 u43 43) u107 107),(R (R Z646 u78 78) u93 93)⟩,⟨Z1390,(R (R Z4014 u43 43) u107 107),(R Z6922 u28 28),Z1390⟩,⟨Z2044,(R Z4796 u90 90),Z2044,Z2044⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z2859,(R (R (R Z5386 u43 43) u90 90) u107 107),(R (R Z298 u78 78) u86 86)⟩,⟨(R u96 Z801 96),Z3456,Z5702,(R u96 Z801 96)⟩,⟨(R u96 Z1585 96),(R Z4252 u86 86),(R Z7273 u104 104),(R u96 Z1585 96)⟩,⟨(R u44 Z2260 44),(R (R Z4942 u78 78) u90 90),(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R u65 Z418 65),(R u57 Z2940 57),Z5454,(R u65 Z418 65)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z3776,(R (R Z5800 u43 43) u107 107),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1723,(R (R Z4478 u43 43) u107 107),(R (R Z7749 u28 28) u104 104),Z1723⟩,⟨Z2435,(R Z5037 u78 78),Z2435,Z2435⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z2635 u52 52),(R (R (R Z5280 u43 43) u86 86) u107 107),(R u65 Z27 65)⟩,⟨(R u44 Z555 44),(R u57 Z3029 57),Z5655,(R u44 Z555 44)⟩,⟨(R u96 (R u84 Z1226 84) 96),Z3874,(R Z6841 u28 28),(R u96 (R u84 Z1226 84) 96)⟩,⟨Z1923,(R Z4684 u114 114),Z1923,Z1923⟩⟩,⟨⟨(R Z162 u20 20),(R (R Z2767 u118 118) u125 125),(R Z5360 u90 90),(R Z162 u20 20)⟩,⟨Z653,(R (R Z3260 u125 125) u128 128),(R (R Z5676 u43 43) u107 107),Z653⟩,⟨(R u96 Z1427 96),(R (R (R Z4088 u43 43) u78 78) u107 107),(R Z7017 u104 104),(R u96 Z1427 96)⟩,⟨(R u121 Z2115 121),Z4841,(R u121 Z2115 121),(R u121 Z2115 121)⟩⟩,⟨⟨(R u71 Z325 71),Z2868,(R Z5390 u90 90),(R u71 Z325 71)⟩,⟨(R u65 Z854 65),Z3564,Z5733,(R u65 Z854 65)⟩,⟨Z1597,(R Z4288 u90 90),Z7308,Z1597⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R (R Z4957 u43 43) u78 78) u107 107),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),(R (R u57 Z2948 57) u61 61),(R (R Z5474 u43 43) u107 107),(R u65 Z431 65)⟩,⟨(R (R Z1070 u86 86) u93 93),Z3783,(R (R (R Z5805 u43 43) u107 107) u114 114),(R (R Z1070 u86 86) u93 93)⟩,⟨Z1749,(R (R Z4554 u43 43) u107 107),Z1749,Z1749⟩,⟨Z2454,(R Z5212 u86 86),Z2454,Z2454⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u116 (R u84 Z2701 84) 116),(R Z5293 u86 86),(R u65 Z32 65)⟩,⟨Z584,(R u121 Z3048 121),Z5660,Z584⟩,⟨(R u121 Z1277 121),Z3878,Z6885,(R u121 Z1277 121)⟩,⟨(R (R (R Z1974 u104 104) u110 110) u118 118),Z4724,(R (R (R Z1974 u104 104) u110 110) u118 118),(R (R (R Z1974 u104 104) u110 110) u118 118)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z2826,(R (R (R Z5373 u43 43) u90 90) u107 107),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z677 u30 30) u46 46),Z3335,(R Z5681 u114 114),(R (R Z677 u30 30) u46 46)⟩,⟨Z1461,(R Z4120 u78 78),Z7057,Z1461⟩,⟨(R (R Z2186 u108 108) u122 122),(R (R Z4869 u43 43) u107 107),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩⟩,⟨⟨(R u71 Z331 71),Z2874,(R Z5419 u93 93),(R u71 Z331 71)⟩,⟨Z882,Z3589,(R (R Z5756 u43 43) u107 107),Z882⟩,⟨(R u96 (R u94 Z1644 94) 96),(R (R Z4336 u43 43) u107 107),(R Z7359 u28 28),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2334,(R (R Z4996 u78 78) u114 114),Z2334,Z2334⟩⟩,⟨⟨Z456,(R u121 Z2961 121),Z5489,Z456⟩,⟨Z1082,Z3805,(R Z5838 u114 114),Z1082⟩,⟨Z1765,(R (R Z4592 u43 43) u107 107),Z1765,Z1765⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z5248 u86 86),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u116 (R u84 Z2712 84) 116),(R Z5320 u90 90),(R u65 Z68 65)⟩,⟨(R Z598 u108 108),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5666 u114 114),(R Z598 u108 108)⟩,⟨(R (R Z1314 u28 28) u30 30),Z3882,Z6917,(R (R Z1314 u28 28) u30 30)⟩,⟨(R u71 Z2019 71),(R (R (R Z4775 u43 43) u86 86) u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z2836,(R (R (R Z5382 u43 43) u90 90) u107 107),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z749 71),Z3373,(R Z5694 u114 114),(R u71 Z749 71)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z4228 u86 86),(R Z7153 u104 104),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2256 44),(R (R Z4875 u43 43) u107 107),(R u44 Z2256 44),(R u44 Z2256 44)⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5445 u43 43) u107 107),(R u7 Z344 7)⟩,⟨(R u84 Z952 84),Z3733,(R (R Z5760 u43 43) u107 107),(R u84 Z952 84)⟩,⟨(R u65 Z1698 65),Z4364,(R Z7643 u28 28),(R u65 Z1698 65)⟩,⟨(R Z2347 u125 125),(R (R (R (R Z5023 u43 43) u78 78) u107 107) u114 114),(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨Z525,(R u62 (R u57 Z2966 57) 62),(R (R (R Z5523 u43 43) u93 93) u107 107),Z525⟩,⟨(R u7 Z1139 7),Z3830,(R Z6743 u104 104),(R u7 Z1139 7)⟩,⟨(R u44 Z1823 44),(R (R Z4614 u43 43) u107 107),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u57 Z2509 57),(R Z5255 u86 86),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10165 ok10165)
