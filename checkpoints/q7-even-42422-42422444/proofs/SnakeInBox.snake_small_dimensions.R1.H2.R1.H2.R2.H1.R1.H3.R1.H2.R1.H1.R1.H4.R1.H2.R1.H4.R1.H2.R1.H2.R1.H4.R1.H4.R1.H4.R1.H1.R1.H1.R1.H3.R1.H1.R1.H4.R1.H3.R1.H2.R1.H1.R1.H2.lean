import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def s35950 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3391829) (lf 7305658333195195957270) (lf 90117)) (node (lf 2214846491) (lf 7822338305145354944536) (lf 2214846491) (lf 2214846491)) (node (lf 1564847) (lf 1080969471202164800) (lf 1564847) (lf 1564847)) (node (lf 23891583044) (lf 134704671424600) (lf 23891583044) (lf 23891583044))) (node (node (lf 106507) (lf 1080947482513244184) (lf 972878685319921696) (lf 106507)) (node (lf 10773348923200854310916) (lf 1026906483658915868) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503777987) (lf 1026937269984690260) (lf 15503777987) (lf 15503777987)) (node (lf 1648378493358686254) (lf 7231799291609604079624) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 14027202705) (lf 119859652853771) (lf 972885284000301124) (lf 14027202705)) (node (lf 1351106279510409228) (lf 8486421102795223040044) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 108860778528776) (lf 7449862223) (lf 7449862223)) (node (lf 17181819070) (lf 7453340364479616499720) (lf 17181819070) (lf 17181819070))) (node (node (lf 48930482233367) (lf 128658162089995) (lf 48930482233367) (lf 48930482233367)) (node (lf 20669964308) (lf 1035926877187604532) (lf 20669964308) (lf 20669964308)) (node (lf 14564352151) (lf 1103489671180615706) (lf 14564352151) (lf 14564352151)) (node (lf 3195173) (lf 972878683977744396) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1204359) (lf 3506533) (lf 7969876227838769135638) (lf 1204359)) (node (lf 12819095703) (lf 1080983767537811480) (lf 12819095703) (lf 12819095703)) (node (lf 141300197630113) (lf 116554675683400) (lf 141300197630113) (lf 141300197630113)) (node (lf 16040911075) (lf 1103492972668338246) (lf 16040911075) (lf 16040911075))) (node (node (lf 112710479126669) (lf 1116978477548142603) (lf 891813892295540772) (lf 112710479126669)) (node (lf 125905692565637) (lf 119857237196828) (lf 125905692565637) (lf 125905692565637)) (node (lf 12175202411205714526218) (lf 1035953273251348580) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1974385) (lf 7010483398720960593928) (lf 1974385) (lf 1974385))) (node (node (lf 29139004465171) (lf 126452897726536) (lf 7969885257028256448574) (lf 29139004465171)) (node (lf 3288719399) (lf 128654403960876) (lf 3288719399) (lf 3288719399)) (node (lf 62127843434569) (lf 90169349013516) (lf 62127843434569) (lf 62127843434569)) (node (lf 3326211) (lf 7969930263337716285448) (lf 3326211) (lf 3326211))) (node (node (lf 119307817394327) (lf 702645109585575960) (lf 119307817394327) (lf 119307817394327)) (node (lf 105015777091735) (lf 954863182198407222) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972287513) (lf 1103496268653133856) (lf 48933972287513) (lf 48933972287513)) (node (lf 3506477) (lf 828747003763834900) (lf 3506477) (lf 3506477)))) (node (node (node (lf 2483134469) (lf 3408249) (lf 7453250302382673575962) (lf 2483134469)) (node (lf 88521357631641) (lf 7822194192156302082076) (lf 88521357631641) (lf 88521357631641)) (node (lf 14161633475) (lf 1117019159478976584) (lf 14161633475) (lf 14161633475)) (node (lf 2040037) (lf 1103512765085892696) (lf 2040037) (lf 2040037))) (node (node (lf 1187975) (lf 1080958477897957420) (lf 7674728331454972461094) (lf 1187975)) (node (lf 1450151) (lf 9150666010240467468316) (lf 1450151) (lf 1450151)) (node (lf 44535388921925) (lf 1080992568731107428) (lf 44535388921925) (lf 44535388921925)) (node (lf 16174948529) (lf 6494001586253917896712) (lf 16174948529) (lf 16174948529))) (node (node (lf 99516071190661) (lf 116557293027412) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446959) (lf 864790090944610356) (lf 62126769446959) (lf 62126769446959)) (node (lf 131955422773452) (lf 1103464382010146836) (lf 131955422773452) (lf 131955422773452)) (node (lf 3162383) (lf 7969669056758351577100) (lf 3162383) (lf 3162383))) (node (node (lf 1269787) (lf 1053936881005592600) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 1053967669344895030) (lf 16711622837) (lf 16711622837)) (node (lf 122060489244826) (lf 114360215797796) (lf 122060489244826) (lf 122060489244826)) (node (lf 3244351) (lf 7674638249566820237332) (lf 3244351) (lf 3244351)))) (node (node (node (lf 188423) (lf 131950455947275) (lf 7674584212968361459744) (lf 188423)) (node (lf 11476967587) (lf 9150395794262824747036) (lf 11476967587) (lf 11476967587)) (node (lf 125907840311429) (lf 1026932871938179148) (lf 125907840311429) (lf 125907840311429)) (node (lf 16175177963) (lf 5903624711100845686792) (lf 16175177963) (lf 16175177963))) (node (node (lf 3288473613) (lf 128654941184052) (lf 909828291610361904) (lf 3288473613)) (node (lf 129204361732267) (lf 981890283426283564) (lf 129204361732267) (lf 129204361732267)) (node (lf 130306155323533) (lf 1103463281693196296) (lf 130306155323533) (lf 130306155323533)) (node (lf 3080313) (lf 7010555456314998652936) (lf 3080313) (lf 3080313))) (node (node (lf 84022336846697872777953286) (lf 15705260043) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 132503030833297) (lf 8412634130898297126964) (lf 132503030833297) (lf 132503030833297)) (node (lf 48933972254741) (lf 118757188632596) (lf 48933972254741) (lf 48933972254741)) (node (lf 3490073) (lf 828753600296828940) (lf 3490073) (lf 3490073))) (node (node (lf 15944730714125) (lf 7527136356769936703512) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564735) (lf 8855355995265201438784) (lf 1564735) (lf 1564735)) (node (lf 1585320401457315920) (lf 1103486374122078256) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3457353) (lf 8781541973183208931348) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 155659) (lf 3162463) (lf 7305703369191469744150) (lf 155659)) (node (lf 2080595991) (lf 1053954473191899160) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 9150611986836148224064) (lf 1581121) (lf 1581121)) (node (lf 195719848296484) (lf 1103490773108179006) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1155211) (lf 864776894657298443) (lf 7305793446681575456800) (lf 1155211)) (node (lf 15369281699) (lf 7822338307344378200092) (lf 15369281699) (lf 15369281699)) (node (lf 48933166964805) (lf 1053967671358160980) (lf 48933166964805) (lf 48933166964805)) (node (lf 132507192090799) (lf 5903651732698609958920) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1812127763) (lf 128655746457664) (lf 972886383511928902) (lf 1812127763)) (node (lf 130303739125901) (lf 981901278542725164) (lf 130303739125901) (lf 130303739125901)) (node (lf 16040730831) (lf 1103500665089097736) (lf 16040730831) (lf 16040730831)) (node (lf 2105593) (lf 7453367386077380771848) (lf 2105593) (lf 2105593))) (node (node (lf 48929945329673) (lf 1117018059967332363) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 8486529193584326639668) (lf 99517816152213) (lf 99517816152213)) (node (lf 14967005383) (lf 1103500666297057306) (lf 14967005383) (lf 14967005383)) (node (lf 3211559) (lf 7969876222341210996748) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1335435) (lf 3162479) (lf 7969885235038023893014) (lf 1335435)) (node (lf 1318945) (lf 1080947480969609240) (lf 1318945) (lf 1318945)) (node (lf 1153027619828400288) (lf 1117009263874179144) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16040911015) (lf 118760544075846) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835717) (lf 918828887084204043) (lf 7674728330355460833316) (lf 112711552835717)) (node (lf 30239724199971) (lf 1117012564825276444) (lf 30239724199971) (lf 30239724199971)) (node (lf 120410282221763) (lf 1117019166055792742) (lf 120410282221763) (lf 120410282221763)) (node (lf 1657386792661942320) (lf 7674566185375712411656) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 46732801187861) (lf 136347495497739) (lf 8191246189211708604484) (lf 46732801187861)) (node (lf 4228243495) (lf 8855464070661142249516) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 12349177868) (lf 62128917192781) (lf 62128917192781)) (node (lf 3514795) (lf 8781623031379431981064) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349909) (lf 8412417942723020161048) (lf 101715631349909) (lf 101715631349909)) (node (lf 855785096552431766) (lf 1053954475205165110) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526963769369) (lf 1103503965234642976) (lf 66526963769369) (lf 66526963769369)) (node (lf 3244337) (lf 7305631310497920057364) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9463472261) (lf 3506553) (lf 936849887898239002) (lf 9463472261)) (node (lf 106113677893785) (lf 1053936881274028060) (lf 106113677893785) (lf 106113677893785)) (node (lf 55530505150531) (lf 981901280690208844) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407546245291) (lf 6124949611188743929864) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1302667) (lf 98960878764043) (lf 7969885243834116915238) (lf 1302667)) (node (lf 1450149) (lf 810742497369554988) (lf 1450149) (lf 1450149)) (node (lf 1495239061920104516) (lf 9150666050922397696102) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007251) (lf 7305658325498614562824) (lf 2007251) (lf 2007251))) (node (node (lf 117108525670533) (lf 128657088634964) (lf 117108525670533) (lf 117108525670533)) (node (lf 11216124826914795126800) (lf 9150449850652492824628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 131955422773392) (lf 1103473178103300116) (lf 131955422773392) (lf 131955422773392)) (node (lf 3293455) (lf 7453178237092054122508) (lf 3293455) (lf 3293455))) (node (node (lf 10671595675) (lf 810731500642664472) (lf 10671595675) (lf 10671595675)) (node (lf 136902151184537) (lf 954868679756546112) (lf 136902151184537) (lf 136902151184537)) (node (lf 1826911) (lf 1103478676869480486) (lf 1826911) (lf 1826911)) (node (lf 3408193) (lf 936849887495585812) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1237127) (lf 819738704125280280) (lf 7305658338692754096160) (lf 1237127)) (node (lf 12013854883) (lf 864776895194464284) (lf 12013854883) (lf 12013854883)) (node (lf 1026932878448541828) (lf 8855464088253328293964) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16175177957) (lf 828743704423596040) (lf 16175177957) (lf 16175177957))) (node (node (lf 5435957257) (lf 1116991672695062580) (lf 7674728336952530599984) (lf 5435957257)) (node (lf 11745452195) (lf 8855301941074556616748) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697804) (lf 1103469878763061256) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 141303956054201) (lf 7674638242969750470664) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 100615582834835) (lf 136354072715384) (lf 100615582834835) (lf 100615582834835)) (node (lf 8855301943827497320592) (lf 981901279079596084) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 186922681532436) (lf 134702523662358) (lf 186922681532436) (lf 186922681532436)) (node (lf 3244315) (lf 828755799320117260) (lf 3244315) (lf 3244315))) (node (node (lf 1279038238836817932) (lf 8412580072309605793816) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1432179870104141854) (lf 8412670166292385923136) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 1585320401054597152) (lf 1103496269726875696) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3244363) (lf 8781587009179482718228) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 548883) (lf 3440993) (lf 891813891356016662) (lf 548883)) (node (lf 6375858207) (lf 954846690329395224) (lf 6375858207) (lf 6375858207)) (node (lf 1441187619047604256) (lf 9150666030031676768320) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15906676933) (lf 1103490773510832196) (lf 15906676933) (lf 15906676933))) (node (node (lf 1155085) (lf 1026906483658555399) (lf 8191246169420499304480) (lf 1155085)) (node (lf 12148121765) (lf 8855355975473992138780) (lf 12148121765) (lf 12148121765)) (node (lf 48933166964745) (lf 9150621005030519259220) (lf 48933166964745) (lf 48933166964745)) (node (lf 16040943847) (lf 7305604282303086018568) (lf 16040943847) (lf 16040943847))) (node (node (lf 14161191059) (lf 1116998268757737483) (lf 972888582535184458) (lf 14161191059)) (node (lf 130303739076749) (lf 8855392013067104190508) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 130851011411976) (lf 14966972615) (lf 14966972615)) (node (lf 17249018049) (lf 8781532959386884407304) (lf 17249018049) (lf 17249018049))) (node (node (lf 10330573015638421454856) (lf 131957099913328) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 9002839869819446395028) (lf 9150620987438333214772) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 118761350283414) (lf 1103478676466827296) (lf 118761350283414) (lf 118761350283414)) (node (lf 3326247) (lf 8191246158425383026700) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597603) (lf 3408241) (lf 8781623039076013375510) (lf 1597603)) (node (lf 53328528777241) (lf 9150611964845915668504) (lf 53328528777241) (lf 53328528777241)) (node (lf 5033746499) (lf 131956025983048) (lf 5033746499) (lf 5033746499)) (node (lf 127008828350631) (lf 1103500669518282826) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 7527046280383705464964) (lf 119858310512651) (lf 7969930278730879074340) (lf 7527046280383705464964)) (node (lf 10847144907794593103878) (lf 1116978477548699676) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 128658162090080) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194321) (lf 828752500516749320) (lf 16175194321) (lf 16175194321))) (node (node (lf 99516071190675) (lf 1026932871938015243) (lf 7969930297422576746566) (lf 99516071190675)) (node (lf 16040468655) (lf 9150666019036560490540) (lf 16040468655) (lf 16040468655)) (node (lf 62127843385361) (lf 1103492968776024076) (lf 62127843385361) (lf 62127843385361)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 119307817394313) (lf 6641602569237720039448) (lf 119307817394313) (lf 119307817394313)) (node (lf 136901614297269) (lf 119858982027318) (lf 136901614297269) (lf 136901614297269)) (node (lf 16711884953) (lf 134702523777060) (lf 16711884953) (lf 16711884953)) (node (lf 3424565) (lf 7674584206371291693076) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11074117765) (lf 3416479) (lf 7674737332057157451802) (lf 11074117765)) (node (lf 725166411895472272) (lf 810733699665920028) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 55531042054213) (lf 1053958874728136780) (lf 55531042054213) (lf 55531042054213)) (node (lf 131407411962027) (lf 7010393326728413020168) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1695879) (lf 954862082686615563) (lf 891813892698193962) (lf 1695879)) (node (lf 1450121) (lf 9150395803058917769260) (lf 1450121) (lf 1450121)) (node (lf 1495239061920055308) (lf 16443015204) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1728691) (lf 8781397851398063046664) (lf 1728691) (lf 1728691))) (node (node (lf 7822122132367603810436) (lf 1080980466318344203) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 132503030849709) (lf 98962489540660) (lf 132503030849709) (lf 132503030849709)) (node (lf 14295916739) (lf 104463537258516) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 6493974566855176880140) (lf 3227925) (lf 3227925))) (node (node (lf 14698127515) (lf 810731502253277208) (lf 14698127515) (lf 14698127515)) (node (lf 12819259547) (lf 128655745941568) (lf 12819259547) (lf 12819259547)) (node (lf 14967070927) (lf 1103490771497566246) (lf 14967070927) (lf 14967070927)) (node (lf 3522881) (lf 7674701299961603538964) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9739988966106397196292) (lf 954846692946640920) (lf 828759099197227040) (lf 9739988966106397196292)) (node (lf 8338730055520019054755) (lf 8412580074508629049372) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1630279) (lf 1080992567120494668) (lf 1630279) (lf 1630279)) (node (lf 15906676909) (lf 7674512142180183867400) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731940489) (lf 100064618610742) (lf 7969930285327948841008) (lf 9731940489)) (node (lf 1417261) (lf 119858310742060) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 1103475376321282056) (lf 5436465223) (lf 5436465223)) (node (lf 2105581) (lf 891813890416492552) (lf 2105581) (lf 2105581))) (node (node (lf 12282159251) (lf 125353654517856) (lf 12282159251) (lf 12282159251)) (node (lf 12148170899) (lf 8855392017465150701620) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1103490770423824406) (lf 117112149942421) (lf 117112149942421)) (node (lf 3440925) (lf 7674611223571009454092) (lf 3440925) (lf 3440925))) (node (node (lf 86322065875085) (lf 918817891968155672) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575583) (lf 9150539929242110165056) (lf 12953575583) (lf 12953575583)) (node (lf 15369789603) (lf 1103512762401538096) (lf 15369789603) (lf 15369789603)) (node (lf 3440973) (lf 7305631311597431685142) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 7674701301061115166742) (lf 1138821)) (node (lf 14966595743) (lf 9150539907251877609496) (lf 14966595743) (lf 14966595743)) (node (lf 106115691323553) (lf 128656551280712) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808136231) (lf 1103500669115629636) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 128653329661963) (lf 828755800930730020) (lf 81000834017446539126980612)) (node (lf 15369412773) (lf 8412670146501176623132) (lf 15369412773) (lf 15369412773)) (node (lf 48933703852041) (lf 125358956118112) (lf 48933703852041) (lf 48933703852041)) (node (lf 16040943791) (lf 6051252706886319079432) (lf 16040943791) (lf 16040943791))) (node (node (lf 12013756563) (lf 14630322187) (lf 7305793463174249873470) (lf 12013756563)) (node (lf 1062944631225090188) (lf 128657491591212) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 84671790792716) (lf 1712209) (lf 1712209)) (node (lf 3227907) (lf 8781541966586139164680) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 1117024657037197323) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638307581975) (lf 864791188845625398) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332425) (lf 1103489671583268896) (lf 53332287332425) (lf 53332287332425)) (node (lf 3309867) (lf 7305586274501646270484) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3506545) (lf 7305649328194964455450) (lf 1409359877)) (node (lf 87045020344130017658339344) (lf 6641602571436743295004) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15235326147) (lf 131948912312392) (lf 15235326147) (lf 15235326147)) (node (lf 1974503) (lf 118761215164496) (lf 1974503) (lf 1974503))) (node (node (lf 647199) (lf 1026915279751708683) (lf 936849888703545382) (lf 647199)) (node (lf 15503646887) (lf 9150611967044938924060) (lf 15503646887) (lf 15503646887)) (node (lf 8634058124478226456714) (lf 131957099724896) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 16175177905) (lf 7453223270889304653832) (lf 16175177905) (lf 16175177905))) (node (node (lf 117110136283283) (lf 1080976069815566412) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 864790089333997620) (lf 16040452263) (lf 16040452263)) (node (lf 101553901350691461298487312) (lf 1103500665357533196) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178765) (lf 7231799293808627335180) (lf 3178765) (lf 3178765))) (node (node (lf 7969822190145161576596) (lf 7822194189957278826520) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16711622839) (lf 1117012566570106934) (lf 16711622839) (lf 16711622839)) (node (lf 122610245066907) (lf 107763145932836) (lf 122610245066907) (lf 122610245066907)) (node (lf 3359031) (lf 8781397857995132813332) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221798021) (lf 105562176487435) (lf 6493992592248802672672) (lf 13221798021)) (node (lf 864779649611399312) (lf 810733701276532764) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 125907840311491) (lf 1026940575498928204) (lf 125907840311491) (lf 125907840311491)) (node (lf 1071986469458690218) (lf 7674476113383164837896) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 7600842271574581133446) (lf 98965375418420) (lf 7969885246033140170794) (lf 7600842271574581133446)) (node (lf 10994466657705893576714) (lf 8412535047308448284716) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 112713566560397) (lf 16443375696) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007253) (lf 7305676339897124077576) (lf 2007253) (lf 2007253))) (node (node (lf 7822230220957885309060) (lf 14630518795) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879686289) (lf 1116991671688036404) (lf 11879686289) (lf 11879686289)) (node (lf 1728659) (lf 1103492969312894996) (lf 1728659) (lf 1728659)) (node (lf 3227927) (lf 7453205258689818394636) (lf 3227927) (lf 3227927))) (node (node (lf 8043492070650799079562) (lf 9150395792063801491480) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142490) (lf 981896881838325824) (lf 12752142490) (lf 12752142490)) (node (lf 53332690018385) (lf 118758396592166) (lf 53332690018385) (lf 53332690018385)) (node (lf 3227975) (lf 7453376399873705295892) (lf 3227975) (lf 3227975)))) (node (node (node (lf 10268778629) (lf 83569326358539) (lf 882806692772347936) (lf 10268778629)) (node (lf 55528894275619) (lf 918820090991411228) (lf 55528894275619) (lf 55528894275619)) (node (lf 98531217785703672605851654) (lf 1026940576035799124) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 62129856897103) (lf 6051207670890045292552) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 10805715081) (lf 1116992771199516683) (lf 972881985465417790) (lf 10805715081)) (node (lf 26941055082509) (lf 7822338316140471222316) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103486371437723656) (lf 6375989323) (lf 6375989323)) (node (lf 17248936127) (lf 999900281473581064) (lf 17248936127) (lf 17248936127))) (node (node (lf 18143619768341) (lf 131950455947360) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466531) (lf 128657491656756) (lf 1466531) (lf 1466531)) (node (lf 1098995421161226388) (lf 1103469879971020826) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3178785) (lf 882806691430170636) (lf 3178785) (lf 3178785))) (node (node (lf 87971467575436) (lf 1026904284635660312) (lf 87971467575436) (lf 87971467575436)) (node (lf 12953575583) (lf 1080983770222166080) (lf 12953575583) (lf 12953575583)) (node (lf 15772442819) (lf 134703731900490) (lf 15772442819) (lf 15772442819)) (node (lf 3178833) (lf 7674584207470803320854) (lf 3178833) (lf 3178833)))))) (node (node (node (node (node (lf 155653) (lf 3473749) (lf 7674593214670058078230) (lf 155653)) (node (lf 2214846487) (lf 981896879153971224) (lf 2214846487) (lf 2214846487)) (node (lf 1564831) (lf 1116998268757999680) (lf 1564831) (lf 1564831)) (node (lf 23891583012) (lf 14497022040) (lf 23891583012) (lf 23891583012))) (node (node (lf 221195) (lf 1116976279532273688) (lf 999900283084193824) (lf 221195)) (node (lf 10773348927598900822020) (lf 128653330022428) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503843527) (lf 128657088315476) (lf 15503843527) (lf 15503843527)) (node (lf 132507192090855) (lf 7305586267904576503816) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 7674638256168252833928) (lf 105562176749632) (lf 1071964475802632260) (lf 7674638256168252833928)) (node (lf 97318390292621) (lf 1053954474534076460) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448523) (lf 1103492968507588616) (lf 14027448523) (lf 14027448523)) (node (lf 17181687998) (lf 7674701293364533772296) (lf 17181687998) (lf 17181687998))) (node (node (lf 48929945346057) (lf 1080989263955099748) (lf 48929945346057) (lf 48929945346057)) (node (lf 169328347742228) (lf 128654940831796) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967054535) (lf 1103492969715548186) (lf 14967054535) (lf 14967054535)) (node (lf 3227941) (lf 1071957875780075532) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1335431) (lf 3539301) (lf 8781532967083465801750) (lf 1335431)) (node (lf 14966579351) (lf 1117012564556840984) (lf 14966579351) (lf 14966579351)) (node (lf 1153027620231119024) (lf 1026937269984591944) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007367) (lf 1103496271203270726) (lf 15504007367) (lf 15504007367))) (node (node (lf 112711552868493) (lf 810742494416699403) (lf 936849888569327652) (lf 112711552868493)) (node (lf 125906229436549) (lf 1026940572277702684) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486229663507824650) (lf 128658163056740) (lf 1486229663507824650) (lf 1486229663507824650)) (node (lf 62129856716849) (lf 7231844327605877866504) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 29139004497941) (lf 15704064011) (lf 7969930293024530235454) (lf 29139004497941)) (node (lf 4228259887) (lf 1080958476085887020) (lf 4228259887) (lf 4228259887)) (node (lf 62128917192783) (lf 1103473177566429196) (lf 62128917192783) (lf 62128917192783)) (node (lf 3350935) (lf 8191291192222633558024) (lf 3350935) (lf 3350935))) (node (node (lf 119307280507017) (lf 7822122132363240767512) (lf 119307280507017) (lf 119307280507017)) (node (lf 855785096552530086) (lf 100062001168438) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 66526426865689) (lf 114359947362336) (lf 66526426865689) (lf 66526426865689)) (node (lf 3522861) (lf 7305604288900155785236) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483200005) (lf 3424633) (lf 7305703371390492999706) (lf 2483200005)) (node (lf 106113677910173) (lf 981879287236100124) (lf 106113677910173) (lf 106113677910173)) (node (lf 15235375299) (lf 131957099724872) (lf 15235375299) (lf 15235375299)) (node (lf 2040049) (lf 5460866824533992112136) (lf 2040049) (lf 2040049))) (node (node (lf 1302673) (lf 1116987274648551468) (lf 7969876236634862157862) (lf 1302673)) (node (lf 1515687) (lf 7527082324569524437036) (lf 1515687) (lf 1515687)) (node (lf 44535388921869) (lf 1117021365750136932) (lf 44535388921869) (lf 44535388921869)) (node (lf 141303419117745) (lf 828753600028393480) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 117108257235077) (lf 116554675683339) (lf 117108257235077) (lf 117108257235077)) (node (lf 62126769446957) (lf 8412580087702768582708) (lf 62126769446957) (lf 62126769446957)) (node (lf 114912791199888) (lf 1103469879568367636) (lf 114912791199888) (lf 114912791199888)) (node (lf 3211535) (lf 6272586616372495335436) (lf 3211535) (lf 3211535))) (node (node (lf 10404098780955983101962) (lf 8855211858086892765208) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 136901614280857) (lf 8855464076158700388406) (lf 136901614280857) (lf 136901614280857)) (node (lf 122060489179290) (lf 1103500666968145956) (lf 122060489179290) (lf 122060489179290)) (node (lf 3277119) (lf 882806691967041556) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 774702707851493400) (lf 7969732118148251156512) (lf 319495)) (node (lf 12013838499) (lf 981884784794320924) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 128656551444556) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906726117) (lf 6051198663690790535176) (lf 15906726117) (lf 15906726117))) (node (node (lf 5435957261) (lf 1080962875676033076) (lf 936849889374634032) (lf 5435957261)) (node (lf 11611234467) (lf 864785692898099244) (lf 11611234467) (lf 11611234467)) (node (lf 130305886822541) (lf 81372987424776) (lf 130305886822541) (lf 130305886822541)) (node (lf 25233924184) (lf 7231916385199915925512) (lf 25233924184) (lf 25233924184))) (node (node (lf 10256524826167014998022) (lf 131956025982987) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12953460881) (lf 1053954475070947380) (lf 12953460881) (lf 12953460881)) (node (lf 186922882998340) (lf 1103512760522489876) (lf 186922882998340) (lf 186922882998340)) (node (lf 3522841) (lf 7305658327697637818380) (lf 3522841) (lf 3522841))) (node (node (lf 18143888187405) (lf 7822284261949826400280) (lf 18143888187405) (lf 18143888187405)) (node (lf 35738356211759) (lf 9150503900445091135552) (lf 35738356211759) (lf 35738356211759)) (node (lf 1585320401457315872) (lf 1103489672657010736) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490121) (lf 7674755343157132083220) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 286731) (lf 3318163) (lf 7674638250666331865110) (lf 286731)) (node (lf 4228112411) (lf 8855355973274968883224) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 9150620994035402981440) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789637) (lf 1103492972131467326) (lf 15369789637) (lf 15369789637))) (node (node (lf 1269899) (lf 918820090991050763) (lf 7674728328156437577760) (lf 1269899)) (node (lf 99517413499043) (lf 918820092333621276) (lf 99517413499043) (lf 99517413499043)) (node (lf 40136939708425) (lf 8855464092651374805076) (lf 40136939708425) (lf 40136939708425)) (node (lf 16175194343) (lf 6125012661583527231496) (lf 16175194343) (lf 16175194343))) (node (node (lf 10134659219) (lf 128655745875979) (lf 999907981276201030) (lf 10134659219)) (node (lf 97318390243469) (lf 954857685445673004) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 118756383326216) (lf 13893198023) (lf 13893198023)) (node (lf 2105585) (lf 7674728314962298044424) (lf 2105585) (lf 2105585))) (node (node (lf 48930482233353) (lf 1117018061242564708) (lf 48930482233353) (lf 48930482233353)) (node (lf 101716973625493) (lf 1053967669210677300) (lf 101716973625493) (lf 101716973625493)) (node (lf 14966907031) (lf 1103472079396962336) (lf 14966907031) (lf 14966907031)) (node (lf 3227943) (lf 7453376395475658784780) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1597579) (lf 3285391) (lf 8191246163922941165590) (lf 1597579)) (node (lf 35736342749213) (lf 1116976278525444120) (lf 35736342749213) (lf 35736342749213)) (node (lf 1597507) (lf 14630518856) (lf 1597507) (lf 1597507)) (node (lf 15503777959) (lf 1103503967784779846) (lf 15503777959) (lf 15503777959))) (node (node (lf 112711552966797) (lf 918828891312324652) (lf 7969876235535350530084) (lf 112711552966797)) (node (lf 56628540137507) (lf 1026906483659112476) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206375243971) (lf 131957100593264) (lf 129206375243971) (lf 129206375243971)) (node (lf 202317723467824) (lf 7969714090555602108424) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 83418980732527781374738436) (lf 954875276826345483) (lf 7969930296323065118788) (lf 83418980732527781374738436)) (node (lf 7449468967) (lf 9150611975841031946284) (lf 7449468967) (lf 7449468967)) (node (lf 62127843418129) (lf 1103486371706159116) (lf 62127843418129) (lf 62127843418129)) (node (lf 3547567) (lf 828743704692031500) (lf 3547567) (lf 3547567))) (node (node (lf 119307817394325) (lf 1053928084912439320) (lf 119307817394325) (lf 119307817394325)) (node (lf 855784546461073558) (lf 954863183003811894) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 66526426767385) (lf 1103512761327796256) (lf 66526426767385) (lf 66526426767385)) (node (lf 3309873) (lf 7674566191972782178324) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10000343173) (lf 3539321) (lf 7674701303260138422298) (lf 10000343173)) (node (lf 106113677893777) (lf 8855211860285916020764) (lf 106113677893777) (lf 106113677893777)) (node (lf 55531042021443) (lf 954875277631717452) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307900334251) (lf 6272523563778688778248) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 1695883) (lf 918833285130780683) (lf 7969930279830390702118) (lf 1695883)) (node (lf 1515685) (lf 8412526040109193527340) (lf 1515685) (lf 1515685)) (node (lf 12248998395249496195084) (lf 1117024664687673456) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2007219) (lf 7453232278088559411208) (lf 2007219) (lf 2007219))) (node (node (lf 117110136348821) (lf 128657088217099) (lf 117110136348821) (lf 117110136348821)) (node (lf 11216124835161333678096) (lf 918833285130944564) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 131955422757008) (lf 1103478675661520916) (lf 131955422757008) (lf 131955422757008)) (node (lf 3326223) (lf 6051252709085342334988) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 7527082313574408159256) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711622809) (lf 119859652919360) (lf 16711622809) (lf 16711622809)) (node (lf 1576312652513787934) (lf 134702523793446) (lf 1576312652513787934) (lf 1576312652513787934)) (node (lf 3440961) (lf 972878684514615316) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1368199) (lf 864774700399067160) (lf 7674593220167616217120) (lf 1368199)) (node (lf 15235080355) (lf 7527136358968959959068) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276495052932) (lf 9150611993433217990732) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16175177933) (lf 7231790284410349322248) (lf 16175177933) (lf 16175177933))) (node (node (lf 3288604689) (lf 1116991671687872523) (lf 7969876242132420296752) (lf 3288604689)) (node (lf 15772016811) (lf 9150449846254446313516) (lf 15772016811) (lf 15772016811)) (node (lf 1062962225558880396) (lf 87970057289736) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16711884985) (lf 7969786148149640167432) (lf 16711884985) (lf 16711884985))) (node (node (lf 10268893331) (lf 125351037239303) (lf 10268893331) (lf 10268893331)) (node (lf 12282405043) (lf 954862083492184116) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 12349259798) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3277083) (lf 7010528436916257636364) (lf 3277083) (lf 3277083))) (node (node (lf 1279039888305586188) (lf 1053947876122034200) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 1432179319744348190) (lf 8486457142587358347328) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 15504023779) (lf 114361021104176) (lf 15504023779) (lf 15504023779)) (node (lf 3293515) (lf 7305604289999667413014) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548899) (lf 3473761) (lf 936849887629803542) (lf 548899)) (node (lf 10805829787) (lf 8412670144302153367576) (lf 10805829787) (lf 10805829787)) (node (lf 1441187619047604256) (lf 954875276826345544) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15369543845) (lf 1103492972534120516) (lf 15369543845) (lf 15369543845))) (node (node (lf 42334217805837) (lf 1026906486007955484) (lf 7674755349754201849888) (lf 42334217805837)) (node (lf 11611185285) (lf 9150503880653881835548) (lf 11611185285) (lf 11611185285)) (node (lf 48933703852101) (lf 1080992567657365588) (lf 48933703852101) (lf 48933703852101)) (node (lf 131407411994831) (lf 7453178234893030866952) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 10403111059) (lf 116557292929096) (lf 972891881070067792) (lf 10403111059)) (node (lf 792728653582860428) (lf 9150539918246993887276) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 81373255860236) (lf 16040714439) (lf 16040714439)) (node (lf 17248952513) (lf 7453376393276635529224) (lf 17248952513) (lf 17248952513))) (node (node (lf 10330573015638421438472) (lf 131957099724811) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 1098977826827436180) (lf 1080992565509881908) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 122060287819926) (lf 96767761055776) (lf 122060287819926) (lf 122060287819926)) (node (lf 3162411) (lf 7969930265536739541004) (lf 3162411) (lf 3162411)))) (node (node (node (lf 7158066364012550996100) (lf 3441009) (lf 6051252716781923729434) (lf 7158066364012550996100)) (node (lf 53330676293661) (lf 1080992563630833688) (lf 53330676293661) (lf 53330676293661)) (node (lf 13356277955) (lf 136354072559688) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 1103503968053215306) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 7527046286980976582794) (lf 119858311290924) (lf 7305703377987562766374) (lf 7527046286980976582794)) (node (lf 10847144912193109417990) (lf 8486529180390187106332) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129207314768067) (lf 1080989262411497568) (lf 129207314768067) (lf 129207314768067)) (node (lf 16175194289) (lf 7010501413119470108680) (lf 16175194289) (lf 16175194289))) (node (node (lf 117108257235091) (lf 1026932874555457612) (lf 8191327255104513048646) (lf 117108257235091)) (node (lf 11745452199) (lf 819754093060210740) (lf 11745452199) (lf 11745452199)) (node (lf 62128917192721) (lf 111060070252556) (lf 62128917192721) (lf 62128917192721)) (node (lf 3260681) (lf 7674512144379207122956) (lf 3260681) (lf 3260681))) (node (node (lf 119309428072601) (lf 7084324427007554584600) (lf 119309428072601) (lf 119309428072601)) (node (lf 12953526455) (lf 1026940574022533174) (lf 12953526455) (lf 12953526455)) (node (lf 136903762026649) (lf 12349374500) (lf 136903762026649) (lf 136903762026649)) (node (lf 3473717) (lf 828753600833699860) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13221601413) (lf 3383707) (lf 7969885237237047148570) (lf 13221601413)) (node (lf 864779649745649816) (lf 7527082315773431414812) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 55531042086981) (lf 8855392030659290234956) (lf 55531042086981) (lf 55531042086981)) (node (lf 131407411765419) (lf 7231754255613330292744) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1433759) (lf 119858847449099) (lf 936849888971980842) (lf 1433759)) (node (lf 1515657) (lf 819749695013699628) (lf 1515657) (lf 1515657)) (node (lf 114912724082885) (lf 16443113520) (lf 114912724082885) (lf 114912724082885)) (node (lf 134155586912434) (lf 6494019600652427411464) (lf 134155586912434) (lf 134155586912434))) (node (node (lf 7822230220957885309074) (lf 1117009264881107028) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12953460911) (lf 1026919677798449204) (lf 12953460911) (lf 12953460911)) (node (lf 14295916691) (lf 1103489670777962516) (lf 14295916691) (lf 14295916691)) (node (lf 3293461) (lf 828750301761896460) (lf 3293461) (lf 3293461))) (node (node (lf 10671579283) (lf 8412526029114077249560) (lf 10671579283) (lf 10671579283)) (node (lf 12819194011) (lf 1080969471201968192) (lf 12819194011) (lf 12819194011)) (node (lf 14967070879) (lf 1103492970520854566) (lf 14967070879) (lf 14967070879)) (node (lf 3547567) (lf 7305793440084505690132) (lf 3547567) (lf 3547567)))) (node (node (node (lf 79791760533807327459983364) (lf 119856969080856) (lf 7674638256163890004000) (lf 79791760533807327459983364)) (node (lf 1351717) (lf 1053947876390469660) (lf 1351717) (lf 1351717)) (node (lf 56629748359235) (lf 1117021364139524172) (lf 56629748359235) (lf 56629748359235)) (node (lf 15906480301) (lf 7969660047360073564168) (lf 15906480301) (lf 15906480301))) (node (node (lf 10805715085) (lf 128655074705415) (lf 891817192172601406) (lf 10805715085)) (node (lf 26941055131685) (lf 94564443029548) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1103478674856214536) (lf 6376005711) (lf 6376005711)) (node (lf 2007277) (lf 909828288926007304) (lf 2007277) (lf 2007277))) (node (node (lf 12282224791) (lf 126452897726560) (lf 12282224791) (lf 12282224791)) (node (lf 1499315) (lf 9150539922645040398388) (lf 1499315) (lf 1499315)) (node (lf 119311307415701) (lf 108861718052886) (lf 119311307415701) (lf 119311307415701)) (node (lf 3473693) (lf 828759097855049740) (lf 3473693) (lf 3473693))) (node (node (lf 88521223348365) (lf 954846689523990552) (lf 88521223348365) (lf 88521223348365)) (node (lf 1581247) (lf 119859653115968) (lf 1581247) (lf 1581247)) (node (lf 15772475619) (lf 134703329247300) (lf 15772475619) (lf 15772475619)) (node (lf 3457357) (lf 7674566193072293806102) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1204357) (lf 3391845) (lf 7305793441184017317910) (lf 1204357)) (node (lf 10671579287) (lf 119856968761368) (lf 10671579287) (lf 10671579287)) (node (lf 141300197744801) (lf 1080976068271767624) (lf 141300197744801) (lf 141300197744801)) (node (lf 196819964190790) (lf 118760409858116) (lf 196819964190790) (lf 196819964190790))) (node (node (lf 95117487743109) (lf 128653330571292) (lf 7305676355290286866468) (lf 95117487743109)) (node (lf 15369281669) (lf 1053958871506911260) (lf 15369281669) (lf 15369281669)) (node (lf 12101460473106039095364) (lf 15705260128) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 16040911055) (lf 6125039683181291503624) (lf 16040911055) (lf 16040911055))) (node (node (lf 14161240211) (lf 14630871112) (lf 7674728344649111994430) (lf 14161240211)) (node (lf 1062946280693858444) (lf 1080983768879988780) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 44535523156041) (lf 1103469879031496716) (lf 44535523156041) (lf 44535523156041)) (node (lf 3252619) (lf 7674755336560062316552) (lf 3252619) (lf 3252619))) (node (node (lf 119307280507029) (lf 6346382606463792283672) (lf 119307280507029) (lf 119307280507029)) (node (lf 170428463505430) (lf 981890284097372214) (lf 170428463505430) (lf 170428463505430)) (node (lf 66526963769429) (lf 1103490771094913056) (lf 66526963769429) (lf 66526963769429)) (node (lf 3391789) (lf 7674521155976508391444) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2483101701) (lf 3539313) (lf 7674584209669826576410) (lf 2483101701)) (node (lf 87046200935750735069642768) (lf 7084324429206577840156) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624729795) (lf 136347495694408) (lf 13624729795) (lf 13624729795)) (node (lf 2040039) (lf 1103503968455868496) (lf 2040039) (lf 2040039))) (node (node (lf 647215) (lf 128654403534855) (lf 972878685722574886) (lf 647215)) (node (lf 8486322024707295297670) (lf 9150620974244193681436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058123378647646346) (lf 136355146301536) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 132507057660081) (lf 7674584199774221926408) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 86321931657349) (lf 1117004865827602443) (lf 86321931657349) (lf 86321931657349)) (node (lf 16040583343) (lf 7527136372163099492404) (lf 16040583343) (lf 16040583343)) (node (lf 101553901350691461298454544) (lf 118756651761676) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195149) (lf 7305586270103599759372) (lf 3195149) (lf 3195149))) (node (node (lf 7969822186296669536392) (lf 981879286967664664) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 136901614297241) (lf 1026920777310273590) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245001371) (lf 1103490771363348516) (lf 122610245001371) (lf 122610245001371)) (node (lf 3424567) (lf 7305676346494193844244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7231862348606289805445) (lf 9060286475) (lf 828752502127362080) (lf 7231862348606289805445)) (node (lf 1335331) (lf 8412526031313100505116) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 128657491853388) (lf 125908377182403) (lf 125908377182403)) (node (lf 1071986469458493610) (lf 7969624018563054534664) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1187857) (lf 1026919677798285323) (lf 7674755355251759988778) (lf 1187857)) (node (lf 1342097980609806346) (lf 1053942379905990700) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 130305886871693) (lf 16443441240) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007221) (lf 7453250292487068925960) (lf 2007221) (lf 2007221))) (node (node (lf 1237015) (lf 125358956118023) (lf 1237015) (lf 1237015)) (node (lf 16174686381) (lf 7822338320538517733428) (lf 16174686381) (lf 16174686381)) (node (lf 14698569923) (lf 1103496267847827476) (lf 14698569923) (lf 14698569923)) (node (lf 3277079) (lf 7674566187574735667212) (lf 3277079) (lf 3277079))) (node (node (lf 1286173) (lf 7084369463003828371480) (lf 1286173) (lf 1286173)) (node (lf 12752076954) (lf 918839883542921280) (lf 12752076954) (lf 12752076954)) (node (lf 53332690018337) (lf 1103512761730449446) (lf 53332690018337) (lf 53332690018337)) (node (lf 3260743) (lf 7674737328758622568468) (lf 3260743) (lf 3260743)))) (node (node (node (lf 10268844169) (lf 83572212629528) (lf 891813892027105312) (lf 10268844169)) (node (lf 55528894341157) (lf 954848888547246108) (lf 55528894341157) (lf 55528894341157)) (node (lf 12027736542807803314182) (lf 128657491918932) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 62129856897071) (lf 6124994647185017716744) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14026940553) (lf 105562176553024) (lf 891820490707484740) (lf 14026940553)) (node (lf 1351106279510458404) (lf 981896880496148524) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449731147) (lf 104462731952136) (lf 7449731147) (lf 7449731147)) (node (lf 17248805055) (lf 1071957875511640072) (lf 17248805055) (lf 17248805055))) (node (node (lf 13745439023113) (lf 136348502524000) (lf 13745439023113) (lf 13745439023113)) (node (lf 1466515) (lf 1080983769416859700) (lf 1466515) (lf 1466515)) (node (lf 1098997070629994644) (lf 1103475377529241626) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 3211553) (lf 891813890684928012) (lf 3211553) (lf 3211553))) (node (node (lf 86321998758028) (lf 128653061586968) (lf 86321998758028) (lf 86321998758028)) (node (lf 12819292335) (lf 1117012567241195584) (lf 12819292335) (lf 12819292335)) (node (lf 15772442787) (lf 13557497930) (lf 15772442787) (lf 15772442787)) (node (lf 3244369) (lf 7969732112650693017622) (lf 3244369) (lf 3244369)))))) (node (node (node (node (node (lf 286725) (lf 3490133) (lf 7969741119849947774998) (lf 286725)) (node (lf 4228128799) (lf 918817893310365720) (lf 4228128799) (lf 4228128799)) (node (lf 12819292335) (lf 1053967670015983680) (lf 12819292335) (lf 12819292335)) (node (lf 195719848296484) (lf 134706147819630) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 352267) (lf 1116976279800709144) (lf 1071957877122252832) (lf 352267)) (node (lf 11611185315) (lf 1080949679992668188) (lf 11611185315) (lf 11611185315)) (node (lf 1035941177349128326) (lf 1080980466318442580) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16175194347) (lf 7674521149379438624776) (lf 16175194347) (lf 16175194347))) (node (node (lf 1543675923) (lf 1026926274868150283) (lf 909835988728627270) (lf 1543675923)) (node (lf 95119232770189) (lf 8855355984270085161004) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448519) (lf 1103496267042521096) (lf 14027448519) (lf 14027448519)) (node (lf 140753462083774) (lf 7969849198544423469064) (lf 140753462083774) (lf 140753462083774))) (node (node (lf 18143619751945) (lf 1080989262411497483) (lf 18143619751945) (lf 18143619751945)) (node (lf 169328347742228) (lf 1080962874132398132) (lf 169328347742228) (lf 169328347742228)) (node (lf 14967054487) (lf 111061009776666) (lf 14967054487) (lf 14967054487)) (node (lf 3309861) (lf 7674701295563557027852) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1597575) (lf 3359079) (lf 7453376400973216923670) (lf 1597575)) (node (lf 14966841503) (lf 1026904284635856920) (lf 14966841503) (lf 14966841503)) (node (lf 1153027620231119008) (lf 128657088217160) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15504007335) (lf 114362497499206) (lf 15504007335) (lf 15504007335))) (node (node (lf 95118293049477) (lf 864785690750451723) (lf 972878685588357156) (lf 95118293049477)) (node (lf 8412526040113556504708) (lf 128657491460124) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 1080989269525135460) (lf 120410416455883) (lf 120410416455883)) (node (lf 202317723713616) (lf 7305631303900850290696) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 46731190542357) (lf 131950455947336) (lf 7674737355146901635140) (lf 46731190542357)) (node (lf 7449485359) (lf 1116987273641721900) (lf 7449485359) (lf 7449485359)) (node (lf 53331750395977) (lf 96766418878476) (lf 53331750395977) (lf 53331750395977)) (node (lf 3449251) (lf 8781587002582412951560) (lf 3449251) (lf 3449251))) (node (node (lf 119309428007063) (lf 981870490874511384) (lf 119309428007063) (lf 119309428007063)) (node (lf 855785096552530070) (lf 128655074852918) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 66526963769417) (lf 1103500666699710496) (lf 66526963769417) (lf 66526963769417)) (node (lf 3178801) (lf 7674539170375017906196) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630683653) (lf 3449251) (lf 891813891624452122) (lf 4630683653)) (node (lf 106113677910169) (lf 774704904257503260) (lf 106113677910169) (lf 106113677910169)) (node (lf 8338874188302428700867) (lf 136355146301512) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 136355549855972) (lf 5534653800828964536328) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 1433745) (lf 1116987273641295883) (lf 7453376409769309945894) (lf 1433745)) (node (lf 1368201) (lf 7822230229749414133804) (lf 1368201) (lf 1368201)) (node (lf 42336231399437) (lf 9150666049822886068324) (lf 42336231399437) (lf 42336231399437)) (node (lf 9445818464107209818288) (lf 7010510420318724866056) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 117110136316053) (lf 116557561462868) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695672337) (lf 1053947878001082420) (lf 62125695672337) (lf 62125695672337)) (node (lf 1080978823360118928) (lf 87970862596116) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3244303) (lf 828747003226963980) (lf 3244303) (lf 3244303))) (node (node (lf 10404098780955983101962) (lf 9150359763266782461976) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12953526425) (lf 1080992565644099638) (lf 12953526425) (lf 12953526425)) (node (lf 120410617757850) (lf 1103503965503078436) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309887) (lf 891813891221798932) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 810731499300257799) (lf 6494001599448057430048) (lf 581639)) (node (lf 15235063971) (lf 1053942378832248860) (lf 15235063971) (lf 15235063971)) (node (lf 1026937276964839618) (lf 1117004865827766348) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 15906726093) (lf 6124985639985762959368) (lf 15906726093) (lf 15906726093))) (node (node (lf 2214731785) (lf 1080962874132037643) (lf 972878686393663536) (lf 2214731785)) (node (lf 129204227498147) (lf 8412580083304722071596) (lf 129204227498147) (lf 129204227498147)) (node (lf 1062963875027697860) (lf 1103464381204840456) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 25233924184) (lf 7305703361494888349704) (lf 25233924184) (lf 25233924184))) (node (node (lf 10256632915856673923078) (lf 131956026204272) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16174817457) (lf 8855355988668131672116) (lf 16174817457) (lf 16174817457)) (node (lf 186922882998292) (lf 1103472078725873686) (lf 186922882998292) (lf 186922882998292)) (node (lf 3162395) (lf 7674593209172499939340) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635348) (lf 981890282084106264) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 35738356211743) (lf 981901279884902464) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457250336) (lf 1103490772168654896) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3162443) (lf 7969930269934786052116) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 548875) (lf 3342687) (lf 7969786155846221561878) (lf 548875)) (node (lf 4228112407) (lf 9150503878454858579992) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028272) (lf 1080992566315188288) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789605) (lf 1103496270666399806) (lf 15369789605) (lf 15369789605))) (node (node (lf 1400971) (lf 119857236639755) (lf 7674737335355692335136) (lf 1400971)) (node (lf 125905692565667) (lf 8412634117704157593628) (lf 125905692565667) (lf 125905692565667)) (node (lf 48933703852103) (lf 9150611997831264501844) (lf 48933703852103) (lf 48933703852103)) (node (lf 16175194319) (lf 828747002958528520) (lf 16175194319) (lf 16175194319))) (node (node (lf 10403094675) (lf 1080969472745799744) (lf 1071965575314260038) (lf 10403094675)) (node (lf 130304007577765) (lf 8412670155297269645356) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 1103503963624030216) (lf 14966972619) (lf 14966972619)) (node (lf 2105537) (lf 7969876220142187741192) (lf 2105537) (lf 2105537))) (node (node (lf 10330573015638421454868) (lf 1117019160485757030) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1098979476296319140) (lf 8855464075059188760628) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122060287918278) (lf 1103473178908606496) (lf 122060287918278) (lf 122060287918278)) (node (lf 3260711) (lf 7674737324360576057356) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335443) (lf 3309935) (lf 7674755344256643710998) (lf 1335443)) (node (lf 53328528793625) (lf 1053967667331629080) (lf 53328528793625) (lf 53328528793625)) (node (lf 4765294659) (lf 125358956118088) (lf 4765294659) (lf 4765294659)) (node (lf 131407143526599) (lf 1103512763877933126) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 6346382602072256233604) (lf 954857684640038919) (lf 7674737337554715590692) (lf 6346382602072256233604)) (node (lf 56628540203047) (lf 128653330219036) (lf 56628540203047) (lf 56628540203047)) (node (lf 129207314784459) (lf 136355147104376) (lf 129207314784459) (lf 129207314784459)) (node (lf 16175194349) (lf 8191075019440519381000) (lf 16175194349) (lf 16175194349))) (node (node (lf 83418980840614172431630340) (lf 119860458258443) (lf 8781623064364780814404) (lf 83418980840614172431630340)) (node (lf 7449600047) (lf 9150620983040286703660) (lf 7449600047) (lf 7449600047)) (node (lf 62128917192777) (lf 1103489670241091596) (lf 62128917192777) (lf 62128917192777)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 119307280490633) (lf 8855139800492854706200) (lf 119307280490633) (lf 119307280490633)) (node (lf 12416639157) (lf 1053958873251741750) (lf 12416639157) (lf 12416639157)) (node (lf 16711885013) (lf 1103473179177041956) (lf 16711885013) (lf 16711885013)) (node (lf 3375413) (lf 7969714097152671875092) (lf 3375413) (lf 3375413)))) (node (node (node (lf 13221568645) (lf 3187075) (lf 7305793443383040573466) (lf 13221568645)) (node (lf 106113677861009) (lf 9150359765465805717532) (lf 106113677861009) (lf 106113677861009)) (node (lf 46734412161093) (lf 8412670172889455689804) (lf 46734412161093) (lf 46734412161093)) (node (lf 130307900137643) (lf 6493884492663606050824) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 1302663) (lf 918833289358835764) (lf 828759099868315690) (lf 1302663)) (node (lf 1351817) (lf 1053941280394346540) (lf 1351817) (lf 1351817)) (node (lf 1495239061920104460) (lf 16442785800) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1859795) (lf 7674593206973476683784) (lf 1859795) (lf 1859795))) (node (node (lf 117110136283269) (lf 128657088667732) (lf 117110136283269) (lf 117110136283269)) (node (lf 11879702701) (lf 954862082686779444) (lf 11879702701) (lf 11879702701)) (node (lf 1745107) (lf 12349243412) (lf 1745107) (lf 1745107)) (node (lf 3178773) (lf 6125039685380314759180) (lf 3178773) (lf 3178773))) (node (node (lf 10537361555) (lf 7822230218754297856024) (lf 10537361555) (lf 10537361555)) (node (lf 9150449853405433594008) (lf 105559559307328) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 1827035) (lf 1103486373450989606) (lf 1827035) (lf 1827035)) (node (lf 3473729) (lf 1071957876316946452) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1630343) (lf 83571943997464) (lf 7969741125347505913888) (lf 1630343)) (node (lf 12013887651) (lf 7822284264148849655836) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1053968770332934220) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177901) (lf 7305577260705321746440) (lf 16175177901) (lf 16175177901))) (node (node (lf 5436088337) (lf 1116991672963498036) (lf 7674737344151785357360) (lf 5436088337)) (node (lf 15771984035) (lf 918828887084433452) (lf 15771984035) (lf 15771984035)) (node (lf 1062963875027648652) (lf 1103472077786349576) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1153058410180837560) (lf 855785093397463048) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 10671562903) (lf 125353386082400) (lf 10671562903) (lf 10671562903)) (node (lf 1482931) (lf 8412670159695316156468) (lf 1482931) (lf 1482931)) (node (lf 119311307530437) (lf 104463671476246) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293467) (lf 7305676342096147333132) (lf 3293467) (lf 3293467))) (node (node (lf 88521223397525) (lf 8855301930079440338968) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953575607) (lf 1053958873922830400) (lf 12953575607) (lf 12953575607)) (node (lf 15772459235) (lf 1103500667773452336) (lf 15772459235) (lf 15772459235)) (node (lf 3342667) (lf 7674539171474529533974) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 972878684648833046) (lf 77978150488493595035746308)) (node (lf 10805829783) (lf 1053958871238475800) (lf 10805829783) (lf 10805829783)) (node (lf 175926222913568) (lf 119860458258504) (lf 175926222913568) (lf 175926222913568)) (node (lf 9003074083391570215076) (lf 1103496271069052996) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 80999653353768227677749252) (lf 1026906483658555403) (lf 7969930276531855818784) (lf 80999653353768227677749252)) (node (lf 15369347237) (lf 981901277468983324) (lf 15369347237) (lf 15369347237)) (node (lf 44535120437257) (lf 1117021364676395092) (lf 44535120437257) (lf 44535120437257)) (node (lf 131407411994799) (lf 7674539163777948139528) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12013723795) (lf 14630322183) (lf 999913478834339920) (lf 12013723795)) (node (lf 1062946280693907620) (lf 119858310938668) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 1103464381473275916) (lf 16040845519) (lf 16040845519)) (node (lf 3162371) (lf 7674737322161552801800) (lf 3162371) (lf 3162371))) (node (node (lf 88520954929301) (lf 136355146301451) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098979476296204436) (lf 1117021362528911412) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 122059885166742) (lf 12349341728) (lf 122059885166742) (lf 122059885166742)) (node (lf 3195179) (lf 828744804740546580) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1089541) (lf 3457393) (lf 828750302701420570) (lf 1089541)) (node (lf 35736342700049) (lf 1117021360649863192) (lf 35736342700049) (lf 35736342700049)) (node (lf 13624713411) (lf 125351037239368) (lf 13624713411) (lf 13624713411)) (node (lf 16175128805) (lf 1103512764146368586) (lf 16175128805) (lf 16175128805))) (node (node (lf 7527046286980775231620) (lf 94567060471852) (lf 882806693175001126) (lf 7527046286980775231620)) (node (lf 12282290339) (lf 1053967667600064540) (lf 12282290339) (lf 12282290339)) (node (lf 8043708269824413548682) (lf 1117018059967332448) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 132507191877809) (lf 7231862342004387381256) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 99516339626131) (lf 128656551280647) (lf 8781623065464292442182) (lf 99516339626131)) (node (lf 12819226795) (lf 819754094670823476) (lf 12819226795) (lf 12819226795)) (node (lf 101553310987325458780586000) (lf 1103496267310956556) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293449) (lf 6272568601973985820684) (lf 3293449) (lf 3293449))) (node (node (lf 6789122479188201341064) (lf 774702703623634968) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115288719513) (lf 128657491673142) (lf 106115288719513) (lf 106115288719513)) (node (lf 136354006204568) (lf 1103486373316771876) (lf 136354006204568) (lf 136354006204568)) (node (lf 3506485) (lf 7305658332095684329492) (lf 3506485) (lf 3506485)))) (node (node (node (lf 11074183301) (lf 83571943604235) (lf 6125057710773940551712) (lf 11074183301)) (node (lf 864779649745649808) (lf 7822230220953321111580) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 55531042021381) (lf 9150539935839179931724) (lf 55531042021381) (lf 55531042021381)) (node (lf 129207851638955) (lf 7305541231908302716936) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1695903) (lf 98962489376775) (lf 7453376411968333201450) (lf 1695903)) (node (lf 828759099600830600) (lf 7822239236948668891180) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082829) (lf 2007224) (lf 114912724082829) (lf 114912724082829)) (node (lf 2040053) (lf 828755799051681800) (lf 2040053) (lf 2040053))) (node (node (lf 7822230218758660702340) (lf 14630518791) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16174686383) (lf 128654940635188) (lf 16174686383) (lf 16174686383)) (node (lf 1794259) (lf 1103490770289606676) (lf 1794259) (lf 1794259)) (node (lf 3162391) (lf 7231844329804901122060) (lf 3162391) (lf 3162391))) (node (node (lf 14698143899) (lf 1053941279052169240) (lf 14698143899) (lf 14698143899)) (node (lf 12013887643) (lf 1116998268757803072) (lf 12013887643) (lf 12013887643)) (node (lf 1827023) (lf 1103496269055787046) (lf 1827023) (lf 1827023)) (node (lf 3162439) (lf 7453367392674450538516) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9740205138888510980100) (lf 83569326358535) (lf 7969786161343779700768) (lf 9740205138888510980100)) (node (lf 29140078338083) (lf 8855301932278463594524) (lf 29140078338083) (lf 29140078338083)) (node (lf 56630151028807) (lf 9150666036628746534988) (lf 56630151028807) (lf 56630151028807)) (node (lf 8855504637150434525356) (lf 8781316786604770230280) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11879456909) (lf 128655074705419) (lf 909831590682116158) (lf 11879456909)) (node (lf 26941055131661) (lf 128654403764268) (lf 26941055131661) (lf 26941055131661)) (node (lf 7449747535) (lf 134702523547656) (lf 7449747535) (lf 7449747535)) (node (lf 17181868268) (lf 936849886690279432) (lf 17181868268) (lf 17181868268))) (node (node (lf 6715326495144419672198) (lf 15704580192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388643) (lf 119858847809588) (lf 12282388643) (lf 12282388643)) (node (lf 1098997070630109380) (lf 1103496267982045206) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 3490077) (lf 7305703363693911605260) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 119856968564760) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12953575607) (lf 1026940574693621824) (lf 12953575607) (lf 12953575607)) (node (lf 15504007363) (lf 13154844740) (lf 15504007363) (lf 15504007363)) (node (lf 3490125) (lf 7969714098252183502870) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1335429) (lf 3424613) (lf 7453367393773962166294) (lf 1335429)) (node (lf 12819095707) (lf 1026940572009267224) (lf 12819095707) (lf 12819095707)) (node (lf 106115288670369) (lf 1117004865827602504) (lf 106115288670369) (lf 106115288670369)) (node (lf 196819964190758) (lf 1103503967650562116) (lf 196819964190758) (lf 196819964190758))) (node (node (lf 112709673787525) (lf 1080949679992307723) (lf 7305703376888051138596) (lf 112709673787525)) (node (lf 99517413499013) (lf 8855392004271011168284) (lf 99517413499013) (lf 99517413499013)) (node (lf 12101460473106039078920) (lf 131956025983072) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 16040911023) (lf 6493974564656153624584) (lf 16040911023) (lf 16040911023))) (node (node (lf 7748434236364146507923) (lf 9060483144) (lf 7453376422963449479230) (lf 7748434236364146507923)) (node (lf 1433647) (lf 1117012565899018284) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 87970325725196) (lf 62127843434573) (lf 62127843434573)) (node (lf 3293443) (lf 7969903241739952013320) (lf 3293443) (lf 3293443))) (node (node (lf 88520954929289) (lf 6641530511643681980440) (lf 88520954929289) (lf 88520954929289)) (node (lf 170427993604118) (lf 8412580088802280210486) (lf 170427993604118) (lf 170427993604118)) (node (lf 53332287332377) (lf 108862389141536) (lf 53332287332377) (lf 53332287332377)) (node (lf 3440941) (lf 7969669061156398088212) (lf 3440941) (lf 3440941)))) (node (node (node (lf 4630585349) (lf 3252619) (lf 7305658335394219212826) (lf 4630585349)) (node (lf 87046201075363972919787536) (lf 774704902646890524) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 14161600707) (lf 128658162090056) (lf 14161600707) (lf 14161600707)) (node (lf 16712081637) (lf 1103512764549021776) (lf 16712081637) (lf 16712081637))) (node (node (lf 81605370723245044590002182) (lf 128654403534859) (lf 7305766428382346068006) (lf 81605370723245044590002182)) (node (lf 1368229) (lf 1080992563899269148) (lf 1368229) (lf 1368229)) (node (lf 8634058124478159274122) (lf 1117024657037197408) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 17248952529) (lf 7969732104954111623176) (lf 17248952529) (lf 17248952529))) (node (node (lf 99516339658901) (lf 119860995612756) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 7822284277342989189172) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 1103503963892465676) (lf 132505178595533) (lf 132505178595533)) (node (lf 3244301) (lf 7453160222693544607756) (lf 3244301) (lf 3244301))) (node (node (lf 7969822190145161576584) (lf 774702705234247704) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12953526453) (lf 128655075049526) (lf 12953526453) (lf 12953526453)) (node (lf 120410684874907) (lf 1103492970386636836) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522871) (lf 7674611227969055965204) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1105927) (lf 112159246352395) (lf 7010501426313609642016) (lf 1105927)) (node (lf 2617548835) (lf 1053941279320604700) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 1080983771027472460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1062978719843958954) (lf 8781280757807751200776) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1140957193) (lf 128654941151284) (lf 882806693846089776) (lf 1140957193)) (node (lf 96218878664867) (lf 7527136367765052981292) (lf 96218878664867) (lf 96218878664867)) (node (lf 130306155323589) (lf 16443490398) (lf 130306155323589) (lf 130306155323589)) (node (lf 2039929) (lf 7674611221371986198536) (lf 2039929) (lf 2039929))) (node (node (lf 30238247673875) (lf 125358956118027) (lf 30238247673875) (lf 30238247673875)) (node (lf 106114751766673) (lf 981896881033019444) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569875) (lf 114359142055956) (lf 14698569875) (lf 14698569875)) (node (lf 3293463) (lf 7969714092754625363980) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236565) (lf 819738701508034584) (lf 18143888236565) (lf 18143888236565)) (node (lf 11946770586) (lf 8412634137495366893632) (lf 11946770586) (lf 11946770586)) (node (lf 53332689952801) (lf 111062083518506) (lf 53332689952801) (lf 53332689952801)) (node (lf 3293511) (lf 7969885233938512265236) (lf 3293511) (lf 3293511)))) (node (node (node (lf 684626317392527492) (lf 1026904286984699928) (lf 909828290536620064) (lf 684626317392527492)) (node (lf 55528357404677) (lf 119857237000220) (lf 55528357404677) (lf 55528357404677)) (node (lf 12027736546106405347334) (lf 1080983771564343380) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 13503521126143398363182) (lf 6493929528659879837704) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 11879587985) (lf 954868683179196480) (lf 909834889216999492) (lf 11879587985)) (node (lf 1351106279510458380) (lf 918828888426643500) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6375989319) (lf 1103489669972656136) (lf 6375989319) (lf 6375989319)) (node (lf 16040845503) (lf 7231979435594699227144) (lf 16040845503) (lf 16040845503))) (node (node (lf 48929945346069) (lf 136347495694347) (lf 48929945346069) (lf 48929945346069)) (node (lf 1482805) (lf 1117012566435889204) (lf 1482805) (lf 1482805)) (node (lf 14967054547) (lf 93468823470106) (lf 14967054547) (lf 14967054547)) (node (lf 3244321) (lf 909828289194442764) (lf 3244321) (lf 3244321))) (node (node (lf 87971467526284) (lf 1080947480969412632) (lf 87971467526284) (lf 87971467526284)) (node (lf 12819292319) (lf 1026926274868412480) (lf 12819292319) (lf 12819292319)) (node (lf 8634112179769926238370) (lf 134704134553680) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3260753) (lf 828753600967917590) (lf 3260753) (lf 3260753)))))) (node (node (node (node (node (lf 548869) (lf 3539285) (lf 7453250300183650320406) (lf 548869)) (node (lf 6375612447) (lf 8412634115505134338072) (lf 6375612447) (lf 6375612447)) (node (lf 12819292319) (lf 8855464081656258527296) (lf 12819292319) (lf 12819292319)) (node (lf 195719848296484) (lf 1103489673596534846) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 614411) (lf 774704900767711243) (lf 7305766425083811184672) (lf 614411)) (node (lf 12148056227) (lf 1116978477548503068) (lf 12148056227) (lf 12148056227)) (node (lf 44535120453701) (lf 1117009263874277460) (lf 44535120453701) (lf 44535120453701)) (node (lf 132507192090831) (lf 7969669054559328321544) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812111379) (lf 128655745875975) (lf 936857586492899398) (lf 1812111379)) (node (lf 130303739125925) (lf 9150503889449974857772) (lf 130303739125925) (lf 130303739125925)) (node (lf 14966989007) (lf 114358336749576) (lf 14966989007) (lf 14966989007)) (node (lf 15973728446) (lf 7305793433487435923464) (lf 15973728446) (lf 15973728446))) (node (node (lf 48930482233365) (lf 1117018060974129252) (lf 48930482233365) (lf 48930482233365)) (node (lf 101716973740181) (lf 1116991671688233012) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564253847) (lf 114359544709146) (lf 14564253847) (lf 14564253847)) (node (lf 3162407) (lf 7674728317161321299980) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1204363) (lf 3457383) (lf 7674737329858134196246) (lf 1204363)) (node (lf 8191210140627843104918) (lf 128653061783576) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231053472) (lf 1080980466318344264) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 16040911047) (lf 1103500669249847366) (lf 16040911047) (lf 16040911047))) (node (node (lf 112710479093893) (lf 918828891043889196) (lf 7305766427282834440228) (lf 112710479093893)) (node (lf 1368103) (lf 1080983767806246940) (lf 1368103) (lf 1368103)) (node (lf 129206509478091) (lf 1117018066544164964) (lf 129206509478091) (lf 129206509478091)) (node (lf 202317723713584) (lf 7453205256490795139080) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 46732801155093) (lf 131948912115723) (lf 7969885260326791331908) (lf 46732801155093)) (node (lf 3154468903) (lf 1053967668673806380) (lf 3154468903) (lf 3154468903)) (node (lf 62127843418185) (lf 134702523580428) (lf 62127843418185) (lf 62127843418185)) (node (lf 3482023) (lf 8191327221019652587528) (lf 3482023) (lf 3482023))) (node (node (lf 88520954912905) (lf 702645111196188696) (lf 88520954912905) (lf 88520954912905)) (node (lf 828762948696850582) (lf 1116992771199664182) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 53332287234073) (lf 118757993938976) (lf 53332287234073) (lf 53332287234073)) (node (lf 3211569) (lf 828750302298767380) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630814725) (lf 3473785) (lf 909828290133966874) (lf 4630814725)) (node (lf 88521223381137) (lf 8412490002516081475612) (lf 88521223381137) (lf 88521223381137)) (node (lf 1613893) (lf 1117024657037197384) (lf 1613893) (lf 1613893)) (node (lf 131407546245323) (lf 5903588682303826657288) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 1695889) (lf 864790088797028363) (lf 7674737338654227218470) (lf 1695889)) (node (lf 12416589989) (lf 981883686356418604) (lf 12416589989) (lf 12416589989)) (node (lf 44535388872717) (lf 1117021365884354662) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007267) (lf 7231871349203642138632) (lf 2007267) (lf 2007267))) (node (node (lf 99516339626117) (lf 1026937269984591883) (lf 99516339626117) (lf 99516339626117)) (node (lf 11215908654132681342992) (lf 8855301945472603127860) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1080978823360118928) (lf 1103472078591655956) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 3260687) (lf 7305604284502109274124) (lf 3260687) (lf 3260687))) (node (node (lf 1270031589404983306) (lf 7084360455804573614104) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 16711688377) (lf 918839882200711232) (lf 16711688377) (lf 16711688377)) (node (lf 999919527894007962) (lf 1103512761596231716) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3350935) (lf 909828289731313684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1122439) (lf 810731505138958360) (lf 828753601639006240) (lf 1122439)) (node (lf 11476983971) (lf 8855256896282189807644) (lf 11476983971) (lf 11476983971)) (node (lf 954875284410613892) (lf 1053967670821290060) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 15906726061) (lf 6493920521460625080328) (lf 15906726061) (lf 15906726061))) (node (node (lf 3288473609) (lf 1080962875944468532) (lf 7305766433879904206896) (lf 3288473609)) (node (lf 15772000427) (lf 1053947877464211500) (lf 15772000427) (lf 15772000427)) (node (lf 936861435992506508) (lf 82472499068936) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 17249018073) (lf 7453277314084833198088) (lf 17249018073) (lf 17249018073))) (node (node (lf 10256632915856606773254) (lf 136354072559627) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16174686353) (lf 9150503893848021368884) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522401300) (lf 1103478675795738646) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3195163) (lf 6494019602851450667020) (lf 3195163) (lf 3195163))) (node (node (lf 1279039888305635340) (lf 864774697781821464) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11732417495893667069982) (lf 954868680561950784) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12986944728738332016672) (lf 1103492971191943216) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195211) (lf 8191291198819703324692) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3408225) (lf 882806692101259286) (lf 286739)) (node (lf 6375596055) (lf 981901277200547864) (lf 6375596055) (lf 6375596055)) (node (lf 175926223028256) (lf 1117021363334217792) (lf 175926223028256) (lf 175926223028256)) (node (lf 125909316706469) (lf 118760007204926) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 85770967449628) (lf 7969885240535582031904) (lf 1663115)) (node (lf 125906229436579) (lf 1053954473460334620) (lf 125906229436579) (lf 125906229436579)) (node (lf 44535120453641) (lf 1053968770869805140) (lf 44535120453641) (lf 44535120453641)) (node (lf 16175194287) (lf 7231817306008113594376) (lf 16175194287) (lf 16175194287))) (node (node (lf 12013707411) (lf 1116998269764829248) (lf 936859785516154954) (lf 12013707411)) (node (lf 130304007577741) (lf 1053958872580653100) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 1103512759717183496) (lf 16040714443) (lf 16040714443)) (node (lf 17249018097) (lf 8191237149027105013768) (lf 17249018097) (lf 17249018097))) (node (node (lf 10330573011789929414664) (lf 1117019160754192486) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1098979476296319124) (lf 9150611980239078457396) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 122060287918230) (lf 91270202834976) (lf 122060287918230) (lf 122060287918230)) (node (lf 3309863) (lf 7969885229540465754124) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597587) (lf 3342703) (lf 7969930271034297679894) (lf 1597587)) (node (lf 35736342732825) (lf 8855464059666025971736) (lf 35736342732825) (lf 35736342732825)) (node (lf 5033730115) (lf 15705260104) (lf 5033730115) (lf 5033730115)) (node (lf 131407143526567) (lf 1103496271471706186) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 7526974222789667537028) (lf 954857684640038923) (lf 7969885242734605287460) (lf 7526974222789667537028)) (node (lf 10846928735012479320070) (lf 1080949679992864796) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129206509461699) (lf 1117024663613931632) (lf 129206509461699) (lf 129206509461699)) (node (lf 17248952559) (lf 6493992579054663139336) (lf 17248952559) (lf 17248952559))) (node (node (lf 86321931657363) (lf 112159246516300) (lf 8781560015069509140550) (lf 86321931657363)) (node (lf 11879702699) (lf 1117021361992040492) (lf 11879702699) (lf 11879702699)) (node (lf 53331750363153) (lf 1103490769752735756) (lf 53331750363153) (lf 53331750363153)) (node (lf 3211529) (lf 7305577262904345001996) (lf 3211529) (lf 3211529))) (node (node (lf 119309428007061) (lf 9150287705672744402968) (lf 119309428007061) (lf 119309428007061)) (node (lf 101717107974297) (lf 9150539923744552026166) (lf 101717107974297) (lf 101717107974297)) (node (lf 14564368537) (lf 1103478676735262756) (lf 14564368537) (lf 14564368537)) (node (lf 3391797) (lf 7305649324896429572116) (lf 3391797) (lf 3391797)))) (node (node (node (lf 10000375941) (lf 3219847) (lf 7453376403172240179226) (lf 10000375941)) (node (lf 7084274890716363292816) (lf 7084360458003596869660) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55530505183301) (lf 8486457149184428113996) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407411962059) (lf 828739306377019400) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 954862082686615559) (lf 7305703380186586021930) (lf 1433735)) (node (lf 1515697) (lf 8855247897879028072492) (lf 1515697) (lf 1515697)) (node (lf 1495237412451287052) (lf 16442884116) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1859763) (lf 7969741112153366380552) (lf 1859763) (lf 1859763))) (node (node (lf 6641530511650192507012) (lf 1080980467862077524) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 106114751783085) (lf 119858847612980) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586323) (lf 1103486372243030036) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 6272613637970259607564) (lf 3195157) (lf 3195157))) (node (node (lf 120407060603027) (lf 981883685014241304) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259563) (lf 1026926274868215872) (lf 12819259563) (lf 12819259563)) (node (lf 14967070879) (lf 1103489671985922086) (lf 14967070879) (lf 14967070879)) (node (lf 3506497) (lf 7305766418486741418004) (lf 3506497) (lf 3506497)))) (node (node (node (lf 40133852274697) (lf 918817895927611416) (lf 7453250305681208459296) (lf 40133852274697)) (node (lf 15235113123) (lf 981890282352541724) (lf 15235113123) (lf 15235113123)) (node (lf 1026937276964839556) (lf 9150621000632472748108) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 15906676941) (lf 7453151213295266594824) (lf 15906676941) (lf 15906676941))) (node (node (lf 5436219409) (lf 100064618414134) (lf 7969885249331675054128) (lf 5436219409)) (node (lf 8633859947400709554314) (lf 954857684640268332) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436465227) (lf 1103473177297993736) (lf 5436465227) (lf 5436465227)) (node (lf 2105589) (lf 882806691161735176) (lf 2105589) (lf 2105589))) (node (node (lf 12282175639) (lf 125351037239307) (lf 12282175639) (lf 12282175639)) (node (lf 12148170915) (lf 1053958873117524020) (lf 12148170915) (lf 12148170915)) (node (lf 119311307530389) (lf 1103489670912180246) (lf 119311307530389) (lf 119311307530389)) (node (lf 3391773) (lf 7453250294686092181516) (lf 3391773) (lf 3391773))) (node (node (lf 88521223397517) (lf 9150449835259330035736) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953575599) (lf 8855392024062220468288) (lf 12953575599) (lf 12953575599)) (node (lf 15369789635) (lf 118759067680816) (lf 15369789635) (lf 15369789635)) (node (lf 3391821) (lf 828750302432985110) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 7305766419586253045782) (lf 1106053)) (node (lf 12819112095) (lf 8855392002071987912728) (lf 12819112095) (lf 12819112095)) (node (lf 106115691389089) (lf 112156629106760) (lf 106115691389089) (lf 106115691389089)) (node (lf 1892455) (lf 114362363281476) (lf 1892455) (lf 1892455))) (node (node (lf 81000833945388945089052676) (lf 128653330538524) (lf 7305658340891777351716) (lf 81000833945388945089052676)) (node (lf 12148056197) (lf 954848889352650780) (lf 12148056197) (lf 12148056197)) (node (lf 48933166948361) (lf 9150666041026793046100) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040943823) (lf 7969687068957837836296) (lf 16040943823) (lf 16040943823))) (node (node (lf 14161207443) (lf 14630838344) (lf 1071975470918910040) (lf 14161207443)) (node (lf 1062946280693907596) (lf 1026940573351444524) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 1103466580496564236) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3195139) (lf 7969885227341442498568) (lf 3195139) (lf 3195139))) (node (node (lf 84122774184073) (lf 1117024658043895920) (lf 84122774184073) (lf 84122774184073)) (node (lf 1499191) (lf 9150666023434607001652) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 104464342564896) (lf 1777753) (lf 1777753)) (node (lf 3244331) (lf 7231799298206673846292) (lf 3244331) (lf 3244331)))) (node (node (node (lf 872488965) (lf 3482023) (lf 7305631313796454940698) (lf 872488965)) (node (lf 53330676293657) (lf 9150666008041444212760) (lf 53330676293657) (lf 53330676293657)) (node (lf 14161584323) (lf 15704260680) (lf 14161584323) (lf 14161584323)) (node (lf 1892581) (lf 1103500669920936016) (lf 1892581) (lf 1892581))) (node (node (lf 385055) (lf 94564442800139) (lf 891813892429758502) (lf 385055)) (node (lf 15503515811) (lf 8855464061865049227292) (lf 15503515811) (lf 15503515811)) (node (lf 8634004080183119200394) (lf 1117019159478976608) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16175177937) (lf 7305649318299359805448) (lf 16175177937) (lf 16175177937))) (node (node (lf 117108525670547) (lf 128656551280651) (lf 8781623070961850581072) (lf 117108525670547)) (node (lf 16040452267) (lf 8412535051706494795828) (lf 16040452267) (lf 16040452267)) (node (lf 101553901283135817486237712) (lf 114358605185036) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326217) (lf 828744804203675660) (lf 3326217) (lf 3326217))) (node (node (lf 7969714099905612644488) (lf 7527046284777389129752) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 12416639129) (lf 1080983769551077430) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066955) (lf 1103489671851704356) (lf 122610245066955) (lf 122610245066955)) (node (lf 3522869) (lf 7674593213570546450452) (lf 3522869) (lf 3522869)))) (node (node (node (lf 13221666949) (lf 100064618266635) (lf 6272631663363885400096) (lf 13221666949)) (node (lf 864779649745617040) (lf 981883685282676764) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 117111747289283) (lf 119860458422348) (lf 117111747289283) (lf 117111747289283)) (node (lf 1071986469458690250) (lf 7453115184498247565320) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1695919) (lf 98962489376779) (lf 7674737340853250474026) (lf 1695919)) (node (lf 1400875) (lf 981884785868062764) (lf 1400875) (lf 1400875)) (node (lf 130305886871749) (lf 16443277380) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007269) (lf 7231889363602151653384) (lf 2007269) (lf 2007269))) (node (node (lf 7822230220957683957892) (lf 14630838368) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953460909) (lf 1080962874132201524) (lf 12953460909) (lf 12953460909)) (node (lf 1728707) (lf 108861583835156) (lf 1728707) (lf 1728707)) (node (lf 3211543) (lf 7305631306099873546252) (lf 3211543) (lf 3211543))) (node (node (lf 14698111123) (lf 8855247886883911794712) (lf 14698111123) (lf 14698111123)) (node (lf 12752142506) (lf 7822338327135587500096) (lf 12752142506) (lf 12752142506)) (node (lf 1826975) (lf 1103500667102363686) (lf 1826975) (lf 1826975)) (node (lf 3211591) (lf 7674728321559367811092) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9740205143286557491204) (lf 83571944194072) (lf 855785095008075808) (lf 9740205143286557491204)) (node (lf 55528357404707) (lf 9150449837458353291292) (lf 55528357404707) (lf 55528357404707)) (node (lf 12027628456416746422278) (lf 119860995293268) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 1957999) (lf 5903633718300100444168) (lf 1957999) (lf 1957999))) (node (node (lf 14026940557) (lf 1080963975187660854) (lf 936853188446388286) (lf 14026940557)) (node (lf 24741897609229) (lf 1116987273641525292) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 12349145096) (lf 5302214727) (lf 5302214727)) (node (lf 17248936159) (lf 972878683709308936) (lf 17248936159) (lf 17248936159))) (node (node (lf 1253401) (lf 15704260619) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 1026940573888315444) (lf 12282388627) (lf 12282388627)) (node (lf 1098997070630109332) (lf 1103500666028621846) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 3522845) (lf 7674638245168773726220) (lf 3522845) (lf 3522845))) (node (node (lf 87971467575444) (lf 83569326751768) (lf 87971467575444) (lf 87971467575444)) (node (lf 12953575599) (lf 128657491755072) (lf 12953575599) (lf 12953575599)) (node (lf 15504007331) (lf 134703463465030) (lf 15504007331) (lf 15504007331)) (node (lf 3539277) (lf 7305649325995941199894) (lf 3539277) (lf 3539277))))) (node (node (node (node (lf 1597573) (lf 3457381) (lf 7674728322658879438870) (lf 1597573)) (node (lf 14966579355) (lf 128657491427352) (lf 14966579355) (lf 14966579355)) (node (lf 141300197695649) (lf 119860995194952) (lf 141300197695649) (lf 141300197695649)) (node (lf 196819494158374) (lf 1103512763743715396) (lf 196819494158374) (lf 196819494158374))) (node (node (lf 95118293082253) (lf 1116978478555529244) (lf 882806693040783396) (lf 95118293082253)) (node (lf 125906229502117) (lf 9150539909450900865052) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 136354072559712) (lf 1663051) (lf 1663051)) (node (lf 8855513644349823500462) (lf 828750301493461000) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1220629) (lf 125353386082376) (lf 7674737351848366751806) (lf 1220629)) (node (lf 3288719403) (lf 1026915279752134700) (lf 3288719403) (lf 3288719403)) (node (lf 53331750412361) (lf 1103472078054785036) (lf 53331750412361) (lf 53331750412361)) (node (lf 3318163) (lf 8781559980984648679432) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349911) (lf 7084252369413516525592) (lf 101715631349911) (lf 101715631349911)) (node (lf 101717107957911) (lf 1053947878135300150) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865737) (lf 1103492970118201376) (lf 66526426865737) (lf 66526426865737)) (node (lf 3457325) (lf 8191029990041315360788) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409392645) (lf 3375481) (lf 7674593216869081333786) (lf 1409392645)) (node (lf 87046201075363972785569808) (lf 7527046286976412385308) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 15235342531) (lf 1117018059967332424) (lf 15235342531) (lf 15235342531)) (node (lf 1974501) (lf 1103503968992739416) (lf 1974501) (lf 1974501))) (node (node (lf 1187979) (lf 1080958476085461003) (lf 7305793449980110340134) (lf 1187979)) (node (lf 12416589991) (lf 1117021360918298652) (lf 12416589991) (lf 12416589991)) (node (lf 1679437) (lf 9150621013826612281444) (lf 1679437) (lf 1679437)) (node (lf 17248952497) (lf 6272640657369000624136) (lf 17248952497) (lf 17248952497))) (node (node (lf 117108525703317) (lf 119860995194891) (lf 117108525703317) (lf 117108525703317)) (node (lf 62125695688749) (lf 981890283963154484) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178579089) (lf 1103512759985618956) (lf 132505178579089) (lf 132505178579089)) (node (lf 3293453) (lf 7674521151578461880332) (lf 3293453) (lf 3293453))) (node (node (lf 7969822190145161560200) (lf 8412490000317058220056) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12416622745) (lf 1116992771199860790) (lf 12416622745) (lf 12416622745)) (node (lf 122060489244874) (lf 1103496268921569316) (lf 122060489244874) (lf 122060489244874)) (node (lf 3162431) (lf 7305703368091958116372) (lf 3162431) (lf 3162431)))) (node (node (node (lf 73735) (lf 9060483083) (lf 7231862355198526914592) (lf 73735)) (node (lf 2886000675) (lf 8855247889082935050268) (lf 2886000675) (lf 2886000675)) (node (lf 117111747289221) (lf 1117012568046501964) (lf 117111747289221) (lf 117111747289221)) (node (lf 1071985919098699946) (lf 5534689829625983565832) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 2214731789) (lf 128654940471307) (lf 891813893100847152) (lf 2214731789)) (node (lf 11745468587) (lf 7822284272944942678060) (lf 11745468587) (lf 11745468587)) (node (lf 114912724033677) (lf 1103458883646619656) (lf 114912724033677) (lf 114912724033677)) (node (lf 25233924184) (lf 828759097586614280) (lf 25233924184) (lf 25233924184))) (node (node (lf 30238650343447) (lf 15705260167) (lf 30238650343447) (lf 30238650343447)) (node (lf 132504104607917) (lf 918833286473154612) (lf 132504104607917) (lf 132504104607917)) (node (lf 1744981) (lf 1103500665894404116) (lf 1744981) (lf 1744981)) (node (lf 3424537) (lf 828752500785184780) (lf 3424537) (lf 3424537))) (node (node (lf 18143888236557) (lf 1053942378563813400) (lf 18143888236557) (lf 18143888236557)) (node (lf 104465551409306) (lf 1053954475876253760) (lf 104465551409306) (lf 104465551409306)) (node (lf 53332287299617) (lf 12349472816) (lf 53332287299617) (lf 53332287299617)) (node (lf 3342663) (lf 8191246162823429537812) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1138699) (lf 1035911486239457304) (lf 936849888300892192) (lf 1138699)) (node (lf 10773132750418740527108) (lf 85768350007324) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12027736546106338197510) (lf 1117012568583372884) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13503521126143398363182) (lf 828744803935240200) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14027071633) (lf 954868679756480523) (lf 936856486981271620) (lf 14027071633)) (node (lf 1351104630041640972) (lf 8412634126500250615852) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 1103490769484300296) (lf 7449731143) (lf 7449731143)) (node (lf 17181819102) (lf 7305766411889671651336) (lf 17181819102) (lf 17181819102))) (node (node (lf 18143619768329) (lf 1035953267949748324) (lf 18143619768329) (lf 18143619768329)) (node (lf 20669964324) (lf 1026919677798645812) (lf 20669964324) (lf 20669964324)) (node (lf 14564352199) (lf 12349292570) (lf 14564352199) (lf 14564352199)) (node (lf 3277089) (lf 936849886958714892) (lf 3277089) (lf 3277089))) (node (node (lf 1302559) (lf 1116976278525247512) (lf 1302559) (lf 1302559)) (node (lf 1564855) (lf 128655746138176) (lf 1564855) (lf 1564855)) (node (lf 1876069) (lf 13960151120) (lf 1876069) (lf 1876069)) (node (lf 3342673) (lf 7231871356900223533078) (lf 3342673) (lf 3342673)))))))
set_option maxRecDepth 524288 in
private def p35950 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17c8f941c38402070a8c5c08d231546260469188871301541c4515181f64542924c0ff22b912d604784b4816b022405a40b1811202c21c8c6db07210e4e36d8392896f023c25b44bb811e12ea15dc06b05750bbe04682ee8aef1b642bb448580da12120bac06902e901f6033807c815f022405740ad811202b2059c0890165185636b86148af71b642bd45758db215d22bcc6d90af10e3e36d838e872b1b6c1ca438d8db60e3208dc08b0235076604581d8a423066490851718db645c2923c04d036144f6035913ca48b19bc37a5243831608ea906c069042a067c0ba51f3a41a01c28e0c21500d206548e041c38106041c0ee81c28ff317e4019479f906e1e7a3bcc0e723e51d0620f86f50cde0ef415240bd817a13cc2ee8741109a1de43fc823d068614e2920c21904a148fe2aa85c6a47b15542e2523b8cce0c5a91cc6850f8b1c2c38247c190161f123c5c3eb0f1620f43e051bf841a46fa3f6c7c70fd91d9642687648f1f020407082f90082025238ec0150e3a1e3a91bc10502f2058291ac10d006505a60b4811ca3c7478c158c063056102f607784f3017948ce2c583aa8e8f1d1c05e52318202141406c522f8a0e036290dc01524361cf28f7d1ef01310d561aa80d8a45b1a8c29b522b8faa1cb241dc83b0fa61f4420a5229876e0e8a8e9d1d30179489e3eb87e7909e1f9a8f4c08d065e036225cc08f09710d861b080d88fb318648f44745817a1d043a2884d107a1cb43ec922708ed12f604784bca447082c0419222a44f001c03a5225873246fa911c10907321c6a8f0c0bd0e8a20f43ec91e0a44300dc04c47978e621e5a90fc7f90a6d487629f80d88e971d2c05e521b907a1c6290cc05f02fe058a8f4d1e908f9485e3a080bca36f46dc158473f8e7e1e3a909c05f2425485639887a8a42700ec03851df88160d2a8dfc05f23be202c3c782af001e00148df51df80be1cd43ae91dea3a7474c15947c390561f0a8e5c015017a472c38b479990161e62908c10b23f91f7e3e387dea3df47bc05e47438e8602f2907d209082948368fb8238a4171cc439e42d9810a0b628f8d1d70ef91cfe405873e8617022407a830b23e1482642187ca8e471c8c3ff5207a40a27545b7812514b948169028123024e2a6a902ca15025226aa38ec80b0e391ca63948804a407152c2f14843908a210a3a4c749017920064288800a403144c2ca51d181e647428ffc50901b147ae07891ea8f7b030c06487bca3fb01a411083a102e91e4e4268792a3f7089406c51f9907a1e2a8fbc77d0e6320f439851f380c647ca38dc0610e3547d61bf8759a3561b8238dc0bd0e8a1c6c3ac8166834f012c0d351f3807201c239dc84f0e7545d68ba8348a3e301440564795909e1e528e9d1d30f1547be3a0884d0e7147b607082f9069147ae0448049015947a63ef8723817a1c8c3a551e78e8a02f28f2c83d0fb1478e3c7880b0fb9478630c843108fd477e038800302c1477604a834723b71cec42787a6a3b3140c06c51d5a3aa02f23d5c7ab0179475e41e8758a3ab1d648e9c83d0e891eae3a3875b02c11c7e38f87aaa3a302240f987bc8eab21343aa51c580c247128e7c061007603940bf91bd80e220d605e88350e591dae415876a8f0f46f43c351cd909a1e1a3b3c84f0ecd1f5642687d4a397213c3a151c98ef208ea8e3c0eb047202f441a8778a38b04248e1c0bd0e8a1c6c3ac8162a383042c0ba51bf82c201c43aa91bd909a1cb23a7c84f0e9d46ee07591b4a2d7023c8b551b98e3e1e3a8dbc78f017a1c7c3a451b5868e45d605e87a5106b21343a047bd809e02b2393c72710691cae14c91748ddb1cac3de426b8db216b4376426984d209ac36947298e5221228d9c2310bc546c60b783a6a35f028427651ad888e13b28d5c8410f5f21443d751a78db6469a392c8430e4a1f2c20651a9867a10328d3c36b071d46968b68032a347205439487cf081d0f0e09e83c2a34308dc20747b990a61ee21e1c6d506da0f0c1c7519f8466103a8cec6d90a9a16bc09f85768f631ec420787250f95466e36c836d028a0e3a8ccc7110daa0f1c376519782321b4a3b0c7290ec146561ec83db06f20bba8c9c771232321143d8518f8d5a1bd28c6c02d005e17f28c5c26f066e0bba8c4c33305dd461e337845d09c946163329183895a13928c0c6df0bc2152e4218845102115062a080c70a9545fe00d802f08cd3e267c482f921d545f6131826107b945ee1ec83dd011a098419a82eea2f30fcc1ec43898712043c0a751578876455a8bbc08f0a1610ec25e51758db60ef41c647bf8f4a21343df51738e1a1bd20d3c06701f2069c03e475b90561d6a311c6230da545c61b6838ca2df032c0688032a2db098c13286d2a2d7143425e51698dd6459e0d985b4a2cb145406c51638d9a163a0d8c0f900ce06c403e5161835616d2404c5390b961fe4426880884b30304066825484a709640618252a2bf1b54376515d8a0e15228adc0fd06d1456629a87d5109a1fe28abc08f0a1612d28a6c08f086a45328aac50522a701b42198484a2a314142a4514f80ce03ec03e514d89a6140c25a428f85460a3c019514b8b521b8a8a4c6c90de9451e37091458c06210440dc8511035450e33986f48237046c0ec51418aa2154c019513f86861aaa89ec26706660aea89dc34305f544e6293852d18c9) (ReplayFast.packedGroup 6 0x1a143625145a28a1b7a9cec5b127371c448af539980a602c29cbc6ef272b09b413786d2a7271b4c13783dca723203c2f1538f810a0c7c3a4538d8202151a9c5c06304ba1c529c4c4fb0862186423f5387810e13e440b5385865208448f3538381c203ac723427f84ba09fa9c0c0fd26ff086406c537da2021254889537b883a105c873537180d24dc29bcd36901b2022c1ee4f2d8986130479653778d4e4dd63938846a5574aac23b537382f60624806537180da164a9b7c5130dfd4db6278848f256611f27dcc321064a3ee2316c583087e1bfc3168484a49b05ec926536b80aa05520e2c20902120712757c2cb1d5d488e911873ca49b00dc06e924c8d87037401b92b50a86076c3615369811a0cd406c53678cca19629b2c0e700e14d8e38b872ea6c300e403851c380c2470a9afc25f05b14d7602c8032a6b717d4369535981460c5a9abc6a306954cee285933a9f3f3e747cf85831f31475610191d502c90ec61d8915ea5eb4bd42f0535587c20b5c1eb5353a3221f2a9a8c0ab03f94d3e11485e2a69b206c301534b87820e3a9a4c13d071d4d1e148838c82b31c4437a415382b2006c0a9534587620e929a1c54f0ae94d062d6932ea67f198437a533d81ee151a99dc43b09094ce6293912a88df1c3c37a446588ca007c237533780a6136421a8466a66b1edc1bf53338d9e1852998c3cb22bd4cbe2a78576a65b0db41ee532b90361802994c453099d4c9e2a78578a64b020404292dca6470a7c1c9532186da0e4a98fc0ab263b07440fd531b88ba15e298cc7ef101d4c5e0b78594a62b15342bb531388ba1852988c16f07494c3e17383dca61b17242e0530b8bda195a984c4ad0b7d4c1e40785e0a60b111c2ba530382de16bc2c7530183a2170297fc5e90a97152c37152fd900a212437152fb8e260d9421452f990821b8a922c6d724894bde38986f4a5eb203c4008564a5e708dc2f452f1888e1802977c1490af14bb62f885ef00654bae2cd85650ac6047c22381fd09da08a428c85e8a5d3153c2df52e783a20d862aa85c086a30d441b052e58d1e0362971c6e325c3482420752df82960e4a96ec34305f94b6e09481e8a5b308a40f352d78fee1e8c17f52d585320e32969c2e70cb14b462e68702a59f0b9c1eb52cd810e020496352cb86ae108a964d2bf0ee14b1e29484cca58b0cf41148426a587020c04092c18466079a95fc8430dc54af63f987728017018c3ee91e52372479c00582b0a577021c27d8816a573022407980d8a56f014c05752b581fe0952959d22b00e948be10c80ff245d4ac619183e788160f9a957c5f30cad4ab63e083e6a55748ac03950eb8916124487552a9809202ba953c5550b7d4a9633984eaa54716e408d52a1833205d2100c40b040a080294fc20d07320582938c66324e14a7605581f88ff317ec3fc529b8bfa1b4a21ec43f087a1b4a94cd1df08cd108621086f4a52f141424252958a9a15d2949c68d0dfd4a4612e92130f0e0aba947c36b07194a360cc814ea517088c0ba52898cca1972943c661250b1a1432d46c3897e025a35dc6c30d761bd2941c0dd006e01c2940c70d0e0149fe33586f4a4fb1b042a4527b8dd616d293cc20b038949de336831887e30fc406c433b844a0cea93ac5f30cb949ce34380d88ef708ec04b873b0ef545968ef846a86770cec8b252718bda19723a8c7510e7949be330865ca3ef47dc11d526d898e025a926c0710e5a1d54926526b86fe1ebc3e4840ca4d3177c11d5265a4c64992933c5050a8549960798548a4c71af435b86f4a4c300c423451f1a3e2058a8e4c8172391487e40b921ea4bf04d41438032a4bb076c0ab525b85e202c23cbc79705b149668b682a4a4af1cc403a52558a26454a8eec0e709324772929c6db0daa0f32928c221249f042c0ba524d841204240b1524b8cca1bd291bc20902c548c6309846aa4471cc4038522181ee137c0585219886611aa90bc07123e71cb43aa882aa3df475c0b151df887210dc369431180a20c4427180b0a3bb1a8c27a8536a3a71c248af51b78642214e070804105f2214a3c6d1b70f19473e8fc82aea36f1f0c1f340bd81de02f2429c08123b9214604091ee909f018c8db484d80c6474a422c203239d20f619191de906f0ca4911482f840648da416c06d246120ae101921890530204910407580be01d2038c05f00e101de02f807680e7017c03942af80c60aba04cc0810131071604181c4838f020c0e3447b80ca11ea23cc06508f10256040809488ef019423b447f80ca11fa23ec06508f90ace03182b282cf01840b3416380c2058a0b2c06102c9058603081608943021c25044a3810e128a04bc081012d209e29484c885b7021416d47bb908a1eea3afc8450ebd2076422881c8fdf21443f7479b90a21e6a3b7c8510edd1c6641e87188f0720f43c14751907a1d4240bc84d242d1c5642687148fcb213441447d3909a1f923e8c7d30fa11ede3e987b68f471f4c3d147778fa61dda3b1c7d30ec5205640b8814900b205c40247f5902e1fd23f1c8170fc51dd640b8774904b20dc41347f3906e1fca3f0c8370fc1207e41b881e901b214c41247c78f8e20ba405c7c710191ffe3e387fe8f0b202c416478190161e123bfc82b0efd1c5e42787168e43213c3c040158e42005238cc71900291c5e38b80148e2b1c5400a420181ca)) (q (ReplayFast.packedGroup 6 0x247e03380691cfe39a4082806b1d86165c28f852f0a5a057402e8921123e265c3ec88810dca06d442582290fa2103c106839906521eaa48fc92100d6019c76187d7123d248606680c102ee095c155491f80ce01a473f8e69020a033406085af11de095c1018e9e8ea3025c3a8812a923b19ac33084b690bb019c040808710ba393c26c8ef291df470c2d788548faf0cac1908efb0d663b7a0aed43127361bac0ae85ad00da019c01280170fae3bc4a168ffc8faf019c0128017091e121c3eb486d9ffa3bc242dd26d11e11f66481852d121905769cd886d27361bac035806902ba0dcc1d3415d819a0574060817704ae4e6c375943100da01ac034806700ba216ca2088ef20f6419c74f8fef210613c41cc80e902be41dc37e908506561f62489c66b0cca2642436c5b110d90576a18815d122616c49cd49138c86518c43647d7a85a3bba22ac87728c61494335886e82bb4e6c03580690dd605741f683a88897019c77742ad80da0ab424784951fa50ab603680671cda121c73542ab80d2019c7ca415da73616b49cd86eb00ce009400b87d70c8235cc235815d123a250422a896c82bb4e6c01280172862190423586eb00d2019c02e863b2722216c4778913123e248432182ad0556249429985231cfe3bbc0af815d08954e46296864300ce253c22a8982a4db14b447b445588a23bba225c4550896472a6b9d43101d21f5c320939b0dd6165c0348025002e11ac936885b123a23bc489891f0c76190c4908925055a0aac291939100da01a402e803d089601d4a36872d0faa11dc6b9546d82be05748e55391a01e4cac0bf9390a4db01b47fec48f092a43ea3ebd39b0dd650c4a3687d700d6009400b942d21691f5e0748177019a0304036806b00d2125401e8ffd216e05fc0bd84f1085a419c7d9847704a207cc3eb81db1ec21cec936546d80d6019c761546b804a005c308846aa8d319c437a5459824e15aa9cdd3af28b250c49cd91d3078e51a2793c06d00ce3c9c2479132a8d30334060825700da019c01280170c861904a3194651e2e121c7869467a8ba11aaa32c06d00d2123c814817f211d518e43b852d11014e6e9d79459019a030403480670042005c436939b078e0f0412b94411fea3aac0bd8fad28ba0552a30d2130e5a0ab440b5459a75e5162a23c06d00d6019c24684991d9150c6a1883cb288d517e99a8602a8af01b40338f290c323c5a89bc06d00d240bc89883990c32448c37e9136a88f511ca2b943101a20334060806d00d601a40338257059e0b2c31d86430a925164790902f219644c4858909521e205fca20832110aa21fc23a8844a8b3517ca2e9458a8bf21dc436945d0b3221c2831cffb1d7a05fc831545d80da01a4a2dc54d0b215166a2c85a10b3a2472a2cc9410b4e244aa2bc3c728615156332869ea7370334060806902ee5154a2b818303164e6c7f75457a8aa05dc06680c100d240540bf939b210151560bb80cd018251549cdd39b04ad5156a2a806900ce3bdc0c08e7e9f2b3e54a2b8e6900d2019c0bc8e7ea8af01a47ca945580ce3a7a7cad45502fe06147ca54559f4e05ec7f754539d0a05e473854518cc612daa27c17b20251ade06880c10d6d513606080d12897498c2a45449a88a1bd2a23c6eb2861511600b80230cde19cc152544383a207daa20c91d10da08dc47d543f820a470aa1ec17f030a3e6aa1dc38128734644408543787e6109aa1ac06b00d20ffc1b983aaa86701b4034806720223bc40bf907aa6674ccc1c654318c86034406085491bfd50be034806720263bd40bf907ea85b19042355307a7e64c1a9e7c0d101824f3aa15c7330fb6123c23b800700e54ac610292b0a8530c8400554278642213aa12c37307b1508e12e925786560ac229ac5350ff7495c3fd5421809203c403e541f8a261212a0ec5f30cbd4a4e3859292a837136421a84b4a83303f420c82548fd7128433e87850fd5505e04280831dba3a561e98e94a82b01841078748a82703cc0f780aca823155c22186d2a81f118c02a8614a81b08dc971540b8a1e193c22184b6a8135024a0589a9024e2a62a05c1230252284aa04c9d314b604945b65407a6562102345c68b0dfd50162a686d2a80705bc9ff540187ea4eca9ffc5550b7e4ff699d8594a7f7113c30053f7a7ee4fe640f8602a35746ac1c153f78f660e0a9fac21726d14fce228932aa7e320c435553ef83f207dc02780b0a7db12b427553eb86e204e41c953e98ce602ac18b53e780a602d293ac08f011a49d29f2d1031df6122c88653e384e6180a9f0c81d10654cd699a8822a7bf02240468671053e0c629eec29107294f6e2e485e4a7b30f8438053d785f23da29eac71104d54f4e29386a4a7a3023c04585c29e734f4479f84c11e714f4626184c5203d4f3e35885488d6f1adc2a453cd8b9219dc38252858cc24a127d0c4530c013cae402856283bf3e9c7d081df1e554f2e2d18127278d4f2609493c787021edc9e2c84b0dc54f0e40f87b2a783048c1c053bf8cfe1e143a453bd811e022c9da53bb8aca4ee61c087b7100d4ede044808b03f14ed62a785c4a7671c3438146218c421b4a9d8c5b1275f1c2499853ad8cda0c5a376c39b0dda1b82942c08f011a4a129d5c29106314ea61cd86e30ddb1bb442553a78db61bd29d2d2fd0ac94e8e2a484e8a743023c045923ca73f) (ReplayFast.packedGroup 6 0x440c86e807109fe0cac30c873123ce3d7ea14800d08fd3d1e01b803b1e8e37cc7abc6bd0de93d1e012801708d6137c3098f5e9a0301b4883886181a203042a4806d1bee498a0e1c15d00da01ac0348067004a005c2978191038637dc77890b72022442c24c8ffd221221847e285730b6a458423581770afa41ec305861304061b4c85092130e5a1d54415816502120e6482283d121e521860e1806d0322019c778849922123ff4034901100d642dc28f85250a5e14b40ae80cd023e05ec0828d010e5a1cbc39a87550e761d3c38f929f21e63d1c7bd8f5710c206d4a0c81ef246e4112430c19100ce01b40e18ef100d240440bd811f10c13d5e034806d202204140338ef1007205ec08f806b216e030402e801721be0c841a482f1016202b426c81db220a04ac043855f102e16d410481b503de41127a3c06700da3bc401c80cd012e20a40ed81e303c241ec82283d32832434417a90de9a03019c0368ef1007201a4808817b00e11d460f1875090fb21f481b81e11ead21f60f181dd1e8d1e1631f846883871e1424a84990322147c292852f0a5a05740368069038605dc680887d28ca49b480d817f211121f60ae80cd018201b40358069004a005c128825703da107c20b893910fa1b6437a891308d2406c85f8837a23220dc82649398dae1bd43378669127134060e181770f0a125424c81910a5a057406680c100da01a47cf8fbb04ae107c7ef817b1ae240a480d85b50ada34027efc1910f0a070c03484991f3e3eec06681770182095c20f852d02ba01b41568fdf1aaa3f742be85b51a0334047f8c6110de93e7e0c2817f1f3d3eee03680691fe205ec7d44d018db203340608025002e095c20f857919c71bd448984689103501c372487d80da009400b85b508d6449a0e1c785092a12640c8851f0a4a14bc296806d00d2009400b888110c226440e1846b10f9264603680690b5e516a0e1c1c3092a1264036806910fb449c156901b036600e408292172111070e24c85ff00da01ac034861310fa06cc0e1900120d23ed401c8765820a485a0e1c1b30c26182c36b806d00d2260c7cf8ff120563fdc2be92130da61cb439a87650e3e264480b83d103863faa4c8c06d00d220f4167900893071b5c4c1806d13221cb490993611f5d2646036805d0eaa058c0b28009020a04241cc88171f463f3c19383d31f75260e0d9806d041a08241019087206e42442be891f87a21b4a43ec06d00d601a40338017205243247ee81b7215e00e4082825d24261cb439787550e761c840b1929f0502082489082f120a6105ca0982591f1e076c04b4861892a12640c8851f0a4a14bc0ae806d110621bc37288411092206c40a85e30c0221f448685b510c2449a486c54d2635238e256865691031e1424a84990322147c297852d02ba238c441888108aa1b944208849100220542f18855023e1464036806b00d201742b5887128ba15cc894901b217e23dc88c870b272123de1cc832923a9238e0368025002e06bc0d49127211e519c430c06900da40a4101806b2192184c85792130e5a1d544158165001204241cc884520a6448419383d321b11f6638586f48e3701ac03680671d9201a47418cff029607c437a8e910e261abc0418109079a3c641cb832b0e351e16036819100ce3402116c673015613b20c8c52d02ba12342438785132e1b944208801269e123c24680670322247c77b41918a4a14b43c2893902ba265c24686e510961f44243848f0a3e14bc0c885af10c201ac034806700ba3a1c7678f0d08ba260c1e283bf059e0b2c1db87d911c63bac75e88f704f60c841cc91750406103a0c8c15d0a5a1e144cb848d0dca21243b0852512722184243848f0a3e14bc06680c100d6019ca318191045a3b3c786845d0c8a0b3c16586171dd63af4190825d109e08341018f051d56105c12b422d82ba21844cb86e510921d84486819180d601a40338e7b1d02064422e822d0c8a0b3c16586171cfa4e2473c490d82ba265c3728849102a1b643b0886100d6019c4c88193040608dc4868ce31d8e3ad4a1ac66f22e53ad632282cf0596185c7718eb527130974a134ce380ce49b4671534f8ac6253a936c1af0ae616d23c2c70b0f09489e0d98256a407480c372491d88624e2491384a08f0b121c247848d0a3e1494297852d02ba0334033802124da3c347778f0f19fa1e1448e85af0a9a4d3c74781d9286a15e437a814b0d5a0f349dfc3f30e014d3e03380691d0201ac763805d0106082441b8efd0dfa3c441958619277d24760338cfd1e1e153c9a785c50dea0344012891ca69f019c67e806b1d8e16ec784843109421fa48f29389231e3c423c2c067090e01a42478e81091a3c342da916902ee06bc75182ad040604140b1875d0f0a4d3aa36c43109414d3e03380691d0201ac7639435269e3bf437e8f110656186433f51c584124712a20c025002e50b2936c025002e49b4a16c63f08d54e4637e82cf0d894d3e02e83990652215c8ea526d9ae639aa4c3c8c311d209ec4c35085908241de3d7837ea0cf0e643d54f9580ce338a735c6d90de9249613d8608923f121c24786d90a4a019c777857310ba247c49287130dea35ce01280170cd618442344925891e121c0338eef0ae601a473f8e690b2e14b40ae89970dca212440a892528c626460bc85e2924b01a4033934f0369))) (q (q (ReplayFast.packedGroup 6 0x39a4739898d036639840bb80671ce21f6e03480671cbe080c06880c10a9201ac732806d1cda017436093cf1cce39d47dc80eb09fe18643ed847f001a00448e147db8fb647943ad91e70012058a4c6c0d10182150c35b854900ce01ac73280691cbe33840368e6d00ba16d42a68fbd0af2398426984df040639bc721808709ee037c36093cf1cce39d47dc91e08ebf1ab40e180d1018201b4033875f1e2a33fca2548e9908e1b7a44fc15d0b2e421a3afc1c302ba01a4033875f0b2e16942cc85a711d2254c4418229027e06f41e2889e8ebf1d7c6ab81c30d5a263406880c100ce3d5c2a48f469eaf019c75e8f4785963aea75ec6b70d7a3d1a3afcd5702ba070c356875f01a20304035806900ce3bd47618e7f1dee152410185b50ae64f3c3608eef1df63b7c21684ff0c3203ac8294d5782ba070c35680d1018201ac0338ebd1dea3b0c2a493cf1aae3bea75ec1af131a1ab403382cb1d791d7e03385e71022210c3af8193212a1b8c441498d8d5a05740e1898d11d2179c408875f0326210c0338f570dca220c0d790d89eaf1ab40ae81c3131a23a406880c100ce3c846848f5691d316942cc85a71106254c0a288e92876179284ad0951dee43660d58e9ea12b06bc0d48eaa9f8f01ac0338ecf1d8649b47634d078d9a16424c6c0d101821ab44c6854902ba1b0468390d904e601ac03382d49a0f034406086ad131a152435e86b71a0e3d1e7e38f298042005c9d381549a0f034406086ad131a15249e781c302ba341c79485a50b32254a794c06b00ce3ca47678d578c3218e46ab4d0780d2019c11481bd0386057409f83c5252a111c44f85a50fc71b9424e87e31091227e44f8233121d26360e188c380ce341a356c1c302ba01ac0348f471186263493681af0b6a4254356848b2222039488a90c1203e09740bf921310aa1cb416791cd21d20c8442284750561445636c944ca22305740d785b50db249b488892631c4b06bc06680c100d63892888c1af01a20334060806b0a92389684590c1059e3f3412881f321d210240ed91b71f0d1ab60ae81af0b6a165c06880cd018201b40358e250d5a1524863908d059e3f3412881f321da10240ed9105a36e3e32356c15d035e16d436c806d220a42347e68fbd083e105c3568700a20b057486cc1af0b6a3f1e36c92629c4b1b647e3926300da38927e3c15d01a2030403680690a923f1c8135095918626347a381c3212a122c16590b182ba06bc2da86d901a20304036944b21594256461898d02ba3d1c0d785b524da070c84a82cb1e8d425636c80d10182512c854498d83864364248918113193e4e3f387889bb30ca4912498da1b212444618f4703860344060806b131a4dc42a490cb059642c401d825d059e43c407383211bb201c4948872d226e47341584dd980d6432c1908069205e0334060817702fe4254128825703b607cc20488531f25263686c84910916070c0ae8025002e18e44c68dd9220618fca335103a2564f3c8964dd9892218640358dd8a1b3057486c90878b4a166484350d983860344060806d2262389ca2550918c721522843d45d12a541e697b82569f8f05fc8244fbda5ee3f326abd1811319230e461806d1aad261e26a8f2e91873d1c0e18025002e122c2488fc3289a3f5c7de88c308d2261c7d8c2cb1f61261e7e3806b1f6e00ec7f28fe700d205741908fe920f246041de8986a0f3102407382f10ce60d1c37a87a9083e1cc47d5943d00e13fa60358fb70642039c12e80691f363f347d5943d0406484c912872d1fa2473437e82b10c323fa27e6c0cd0182489a461c06b1f6e057406680c10bfe11743098fb10076097446182f105021e0c39087a90e5e0b3c7e080e706420d1c0388409046e05dc12b8faa9187030400b80b11e66230c17c8fc7859e3f02461d18111853ef6248848b1f8651347f28fd700d63edc0348f9b02ba009400b85b522d211ac7dd81771f5617fc7d880e5040600ec909825d0e5a1cbc3aa8721059e059441582811f820e6408482f31fa23e941e98fbc9f87009400b86d90dae11ac6a94fb3806e46f27a3c1c301a20304036806b1e8e3f247e28fb30a92150c24586a1097e3f0c26993cf1f8e3f3427b8431065618643f54f4783863d1c83c81ab20d141e60e180d1018201b4035907921764424889848b0a92150c9e791010d4212fc88b84d309fe0cac30c911108621faa83cc06d038603440608491220e37dc7abc5490d6e3d5a834c15d00da16d42b986d9289a3f7a7a3c15d00d23d1c0bb85a72866122c83485b50ae6403c0bf9078a0d340540bf90809e8f070c0ae80d1018201b4035806900ce3d1c0de88830b4a442480a90bb2226420424582030a92150c07291010d621b04269911721ca444427f86190862414ea14847e9e8f070c0ae85971e8e41268c08882a06f12fc036806b00d20174245803d216e404483d90df0656039410180710e5a1cbc39a92bb0e761c7c882834b09aa08cc04b8f7a9fbf441c7cfc48b21fd3d1e0e1806b00d2009400b85af1a02122c7a38dfd222a42e4809907f21fe15f4072820308d63eec30590a30da6484c396875510560594084839920920f4487b4f478916034406085490a861adc7a38f9e9f77009400b92309f3f034406085490916009400b942d01a203042a4806b00d2017485a900f20f24f3c36080e50406) (ReplayFast.packedGroup 6 0x123c0338cf68b97202c2e543e79f72063c0368fc5220e3f7483d85dd07cd3f760d5888f0dce16d21f3c06700da3bc4a1983e720f53f1e7e38ef1092e43ea7e3c49109123bba394c7290ac53ee60c78fb18b924dc27cdc0e70642205c8e1872d000601c2688c06d1a223d5e7ab84911f2b123c8894f57a2123ca624c91069e33389c24b8e109e23388c24a8e109e1f09ec75fc385278618224cbc92f1c311e163c28544929f034406084dd1ae6151247ec8fd0b3e19044cb48fd91fa0d0c4a74997932e0d0c4874eb781ce01b403590971ec600ec75ac2f9244620a2733c20d2449344603680671de23bdc2468ef49a0319b437a44758642097417c8851013211d439e91f90561260e035806706420c7c75f47598eb20e02497c025002e1b6436b846a9187498c2a2488f8ae63ca42b9946a8fc3008400b86db0db205523e1cf1b098a3962356c1d12849127636b86f487cf009400b846b0bfe0394036806b00d200842479011216e080c7dd90a100760974909872f0e661c843bf828304760df492e4235a0fe123c83d41a9a112123c845418f93061ab40ae897b035208d42cb86df108220040c7848f09160f9c83485970b5e24ba1f3c06924da06bc2da88770db20b2ca26901f215205fc712418f8d5a05744bd888f12e608d42cb86df10921d840d4898301a2030403580671a0249b40d785b510ee1b640c7819307ce121c24e944b1d9912762438619093a019c688449da79e230a1f3c20302ba25ec4b986df108e1f8423a885f00ce01747e38f0f093a18640768f11059e3b8c19087470f860c8410186fd1dfa0e641f34d018d5a05744bd888f12e608d42cb86df108220040d4898300d6019c76186191df64f3c77a84871dde15cc497c56b1281223e11a859703521ab40ae885f13060344060806d00d601a4033805d004a005c447892f088e49b42b98fc71df239fc8b085b508d63a7c0bb86350c1615244bc86331dea14c427888f70dfa3bb2497c6ad130606a411a888f01a20304033892f1dde121c8488ef4925f1ab44c181a9046a223c2cb815d12f6217c0348067035e21dc4978fc71d0225b478584f10c7225e429886e510921d840c982030c6e3ad24b6c0d101824242497c23513061ab40d4888f0c7203440608549090e230a447c025002e223c2b98e66911f122c24780d1018201b403486390a923f7c80f81af10ee05fc88882cb215108d6a2e81a90d5a05744bd80d1018201ac03389410b3e08d4767892f1e1a121c2288f21111e25b2497c6ad02ba25ec4a0859f03e7111c0f9488f8a924f3c31a945712e508d6356815d12f625042cf81a9091625040f9cf950dc906a6356815d12f6260c06880c100da019c0d481f31282167c11a8f17224e125422891311fba25b211ac15d00da019c2da81af1de23ff468041f3846a260ca2e86d903521ab42d7888f12da18fc43b8eb70b2e05744bd80d1018215244bc86e5108e1c9c78c897901a203042a48877019a01b403484950a4e406c497817f0cde422427681f304a1223e43b8eb70b2e05744bd80d10182223c2a489790dca2104423881b0e4e3c6424a86009e330334060806d00d601a481390c70d5605fc165908d2162094412b81db03e610248824eb780da3ff4834488f82ba165c4bd86df1082206c9fd892f0e3719ac3ec4235930651742cb86d903521ab40ae806d00d2019c7788e831e0e06bc43b8f5712da113c4978eb70cd63ef497b8ea51206080c11a92630dea08bc78a84ed0d5e223c78c84f50e353ade036806700d63b240348e831de225ec42f80d1018215244bc86451e2a14c4290861705960b3c3728eb71dca212412e94270ec2080c0c94f5780da019c4bd8ef10b2e0344060863f0a9225e478a86e5108e209416786371dca25cc351861a83531ab44c18fb11eae14640ae897b1f36217c036806900ce009400b894108d6167c3378fb91cea3c5c884913320520b2c4c8863f059e25e4877852106421a8c4229135211e1bdc0d48f289f73009400b846b10be01b4035806900ce017493691611de250cc85b901120f603a41018fbb2142484c396863f0c6e1d544bc897302ca1484a304fb18d5a260c01280171f7211ac06880c102ba3ec47eec63f0a913ee67ab89828937126c3f088e89f6f1ebc1c04fb192f601b4883926d2262167ca2e89409f37009400b84671eaf15cca2e4e7580da01ac8649447218d264685784992159260e356806d004a005c73a8f571fb60ab44c1892f08d2149c7cd49839cea01b40338e6d1eae3f6c7e282ad1aaa01a47cc806b1f6a1ab406680c1130621dc0bf8fa905960b3c12882571f5e3efc0ed8409083e46dc37a84e31e5d260e3568e7500da3d5c7ed8fc5132205dc03680671cda12647ee80e9055a01a47cc806b1f6a009400b8fbb08d6182c4c185211f3718fc4bc4f95908220042b54f578d5a39d428c80d1018205744bd85490c7e25b47ab85970b3e4c544a04f5782ba25ec36f88470fc2126c223845112823d1e2a685789ceb3e54245848f0d5a3d1c73a8fe69e8f3f0ca264e758922123c06680c100d601a47cd8fc91f6e3f9473a887702fe3eac12b841707663f441cc88f09ceb3ec41e282cf1fd23f02733c63708d5355ea3586f4931b019c0358e650642227e1678e668ebf111c305860112d91ab603381c30d5a057444f875f1ce2)) (q (ReplayFast.packedGroup 6 0x21fe0608017015a0bc4035806d00ce3b241818ee5064203ac1a4417d83c605f23edc0c1002e0c14056477b80ce01b467f92628e47021412f87168dd300fc0bec0df012d059e036806702fa3c5c0348e83020a3f34204806700da01a474184171dfe08340358ec9083a3b94190839902ce4ab43ae417d80ce01b4374855f0b32158478387230ef6019c03680691d0605f42cb811f036e21da3bdd46b00ce01b467f86f5083e0962391c6e90abe01b403385611e0e51ac2cf859900d23a0c0be81050e461dec08f81fc8ef7165c033806d19fe1bd420f80cd0182095c9d7897a8e47009400b846700d601b40338ec900d23a0c99b84df01563c4c78a808709de0b3c772832101de470c10182091d4a504c74846e9823e1ba42cb931512791ba62cb806d00d24cbc2c985c902ba0ab64a085a512a50a0e0f1877a806f1b342bc40099f72002401b82ad0e461adc03386eb0dd20a0c73087db02ee21ce7a385b48e47034406082ad0a9200dc0338cf524c50ab601b800900da019c1568ef11dde121c77a42ad801200dc39182ac90c301b40338ea31d52121c752484f890e3b3241bce59090e394a405cee3090e3ba23f0c3d31d19063e190818e8adf01a40338e810acf121c74242ad80ce0ab4738418f864e3b4a01bcfb900da01ac01b8567092a063c85b8fb50506431a0c7c56f0fc200dc0048fb9031e202c03686e905063ea2374c0d10182152435e81b322d21ba48a48578901700dc430418f81a215bc06085490d42150c2b3803d006e3ee40c7806d00ba08a40728207101650cc9e786c100e2443481b872d0a020cac42f88169017081c07280d10182150c036806900ba0a0c7cc817f1cd24f3c7f0850100e21cb49c388171fb202044c3456f8ace125401b8fb9031e17240368069220e3f6c0d786eb0add20268fb80708fc3159c24a80370fc21c8c03686b71fb51f862b38495001201b435b8fde8e473ee437581af031e172403680690adf16d42b785948b970be404c4567806e00247dc818f00da43ec7e9856700da449427980e9035e01a480d85cb035217740bf88768b9701b403590bf00d2406c06680c104ae094420b81ed106d159e0368009006e43ec7dc8fd3050706bc37440378ace05dc01b848f091600247dc80690b960a0c391817f0dd2407a391c7e1019a03043748e25211642a412b841f07165122374c0d101823af42a445cb80da3f7c6f9944c8acf123c245818f09fa00247dc80d1018201b4035806700ba172c10785671fbe42d42a493cf0d824f9486e861901ce3d7c7cd45679f720024245848f0ace06bc1414567831e3ee4004848b091e172c10784fd0ace2154035805d05063af48608f9b059e43a22b3c0090916123c06880c10a923f5c245818f1f7217242cb806d00d216542b786eb0ace4bf444145cb81a20304034900f203e3e5c2e585488acf06bc2cb856710e1172e0d7806900d63ffc35890230c3225b443f4037891e122c0048fb901a203040368283006e06bc2a18fde85073f0ca268fd6806f123c24580091c2e1f8406880c11185002600b802500123ee4233856d031e1724006c06d00d21652005c06b00ce3b340768e9a80131ba4004892f289a3572004c18f006e13f40048fb900ce123c005845d001a17748b48e60801b019c141898d00d2397c10784bf00ba00342e580ef113d172e3918538801b14c400642838102021c72184d91cdd0036033898d00d2397c107805d0b95002e01b848f0012019c4c68fb90dd6063c0348e5f041e01ac73284bf09fa0a0c40486a10a62191430b82cb0016398c23f825d001a213a404c06700d2397c107892f12f235cc7de8e6101da2022141cfb9004a005c2358009006e019c247818f019a03042ee852d122639840d98257017b107c7354037801224bc7dc818f019a03040368025002e202c3748fdb006e177429685251f5206cc12b841f1272338a01bc06d00ce39b473486eb00d23e6410784f301d201ac7da805d004a005c01b887323ce1d2c398878323f21ffc05e8469097e14e435086450c2e0b2c158825d1f5d02f62ff86131f5e00ec12e921305062114157817706fa3ea41cb8399079a105c7e7403780da019c7368e6909e601a47cc8025002e3e8c7d4803708d2184c42f88451f5d00de03680691f32019c736817f1cd2083c07485c900ba12fc01b8f2f09b23f642df93870a9e1cb47dd92131f5d00de03680691f32019c736817f1cd2083c27980e900ba020401b8851017a223a7d1c06d00ce39b473480691f32083c27980e900ba3e8c2e5c5cb0e953e8e060806d002e020404380831e5e3f647d181ef09b202ba734c06b00da3ed4190888f859e3efa439c0d100da02040438f2f28363f62374c0090dd23ee2405c94f00da00244978fb9031e172406880c100d215242a184d30dd23e647ec820f09f2202c2b685bf0b5e01b40348f9900ce39b47de8fa902fe21ca405c06d01a203042a186e909be3cbc375806700da39b404080691f3201ac7da80d10182152402e85b502ee3e6c3608fbe8dd306bc93686e9111d0f9e3f384a0801300240b2c92f289900267dc806d00ce00242b98e691f8a123c7e4400980ce3ee40c7806b00d201741f384fd10163f2477a90132172083c7dd8fdd214650bc83f803b01ca01c439687d50eaa059441580090022518423f480b87ce) (q (ReplayFast.packedGroup 6 0x1024361418982ce01b40078df7289a3d5a007c22b02ce002406880c100da01a40128017059e1d44007818926e643bc24c90ed0f0a01b40378f7501ba00e425f824f0e5e01c2127c0dd00da01a4804806b216600e439d809701320b2c0f0909d20860bdc44990cf25220f4c1cc90e68313003c3a8892f045600240b3803900da009400b80e7031205ec082827f00de39d419087790e5a1cbc39a91cd0e9e1c8438f82cb1322097415886170a8a138c127846b0bfe0a0437a841f0c7e23f4714424f8a8a033406080170abe117409581db015a0bc41a3834908121a8412783cb0c8915160608025002e02bc23381db0f2d1486012801709a64534997846684ff06240bd80e7007201b413f8e750ef21cb439787550e761c8416589910a423e3424c8f8e8a43097401280170a420be425f82810bfe11a213fc0d10182009400b878509a612fc0bd80e7125e00e4038872d0e5e1d5439d82cb1d6e0c84290827f24c64922290c06d012e02640f085cb05ea21ac81c83d3213509fe036805d1f223e2c10793868313039c01c806d00d240a424c8189204e01c439787350e761c7c0378f3b04fe12fc04c82f905963fda13fc06900da01ac800832101a2030401280170a8a11a4350861306920be47fb406f925e0344932400f8ea224bc004816704560b3c03680690366202437582cb001e05ec037902720123fdc434901704fe3cec44f852103de041c7f5427f80d201b4035817b200206cc01c80c100ba020417c874703b6048c920827f20561e0c27993848e8f0be412e832110a60254204873d0f0647e413f82af06fa0e5c1e6452180d201b40359001064224bc40490270366030402e8017113e07bc43e8feb0eda1dac041820b0e3e1d1c29084ef0692409417884d90161227e06680c104a121f6034806d03b607bc93c8fea8a37138c234409585f20252007c167001208ac167806d0ea21bac0d98597007201a443e80e900e21cb43aa851b001e4024082929f26f63f3228dc06d05960b3c01c806b216601a4036806b200203a40d9885500ba01c43968869217a0c8c10688170a3613bc4378eb709b24312434c4171f99003e07488830452047c19087790e5a1cd43aa91cd0e3e0b2c00783970dbe211c42588250fa221a4435825d0562227c30d840f26ad227e8e6832104ba0ac442a805d0c364d5c27a83e5102d21ae03680691fee429c082929e90d3105c99083cc801f01b4034886925220abc1d98ff7001e21ac94f92e290fb08ac3a886eb0366220c2cb844709351e5619080e71ccd1d4611581670012047c03687950ea23d1c8b44835868610523cac06d0f2a5132404c0d101821adc7de85488f2b1b648b48f188ea31d4424c849722491d468938495226108fe1068dd8845708ac0368d9c845700240b3803900da01ac03480e5030a1d441158795101202dc05c8203040a404480090272012125424c887f0ef2406c814872d0e5e1ccc39b86eb239a1d3c390877f0ffe08fc41a855f0256003c15793a912f520d6034806d00d6400401280171f76119c2358ff7097e17fc12e853906860a02404c16700120614036806b00d22024863902721da041444f480982ce00240c280e5007221fc40447978abe04aa3c9c0e50072485a185c10523e508ae3a881670012061407280c100da01ac034801703b6078c0ee822b218e409c7c69051040602b4178879306160c0c85690d72426097419387968f2701a4036902700d6431c87688930ef24894396911f0f260f4c9af90d6845700240f181db02ce0614072806d018201ac034805d002e125441a887d2022400479d901b015e02b426c82f1059e40948048893010e13bc3bc872d0e6a205c38f822b068d21f60ed800902ce125441a81e300da0304035801710fa42dc7b190bf015e02b416784d909c642cc862808709de230c3ed83d3212e42f4191884491870b3c165831490fb002408281db02ce125441a81e3030a01b443e8f7b059e3dd444fd1f30ef121f63a88167001221f43cac2cf0f2921f644f88930182005c05780cd0042076424a806d09b216ec89485dd09e6217c43e489f9126030400b80af015a19cc101818501ca01b4272892f0dea227c43e851f09ea13bc290912f0d5e25e244fc085010e43541e992252239224e036832106520c9c87383d3219d21f6101818501ca00e402e91bc906b07740ed818501ca01b4060806b00d2017400b887d207a41147f5904d015e080c26c904f059e021c27790430ef20c8441a41c583ba07123cac75102ce00240c2811f00da01a40339107036a1dee43f88768ea31d44101806900da35c4a26475182ce00240c280e50072034406085430a9212fc3bd87950ea2498a447d20b0ef11d4608f806d00d21b5c4978d711c2234bc0fe810503c61d4422888928f2b034406085490a860614036806900ba13549318d711c42021c36086b11bca38b427d8f9a8ef70344060854900da01ac6e8926282cf019c03680691d06002477881671d4a080c082817902c6475c3be877b1e2a03b443f823b03b6078c3ca8e5490ff17740e1479581da019c03680691d06080c082817902c61d7438f875b00d63b24060805d002e02b417887951db221fc181852d0a423b9442f83210e8d1e56033806d00d23a0c101810502f2058c3ab879500d63b24193935e8ef70344060877b0a91) (ReplayFast.packedGroup 6 0x9fe033827e8557019c06680c103860954127806b1d9e01741948399041a1eac13fc0ef04b30b3c775424f8102020c72d81ef1d2d070e03580671d9e017420e84171dd63c1419080ef073208343d58855076a215a0c8c0d10182152435b80671a121f620c7c4150bd220543e7406f80ce3424000800f00120334060817702f23aac0378f0d090e3c8412b841f0d6e1bd2037c067001205e475581771a1201ac7678001023e0334060806f1e42095c20f84171e0a0e6437a806b00d251ac6b9857710b6026636883aa80df019c684894f01a20334060818e8003002408f8001055605dc033800f00d201bc73f8d69091e070ca27406f801200040bd806f00ce33d4007844b090e513477a406f8002002408f892100d6019c000800902f63b0c0bb811f055633d40e18ef501323ac412e8191004a005c12784690c2201ba127c001001205ec25f885d020a047c1558177001e0334060806700ba09440ed806f09c6135c7278ef301c6025c218921a8387034406680c10d6e063e83c854881330004004811f1242005c0128001001205ec3098469097e019c04c8e4f01c6003c278806b1d86033c011840900de19cc33284d705de3bcc1648ed5031e10c41f38edf05ea1e9c1a3406f80ce0004004817b19ea4bdc0358067000200240bd8ec319ea047c15580690dea106c037409980d6019c000800902f63b0c67a811f055605dc06680c100d202620c8c06b00ce0004004817b1d8633d408f82ab02ee03340608069007e01140218e4f1dde3ac404cc12d06221bd477a825708361c4c037c3a91dda0e6442d4001801e0024034806700de39fc082824f1a223bd424384f11dde064410784191dbe0c2c12c84bf0002019c037800900d239fc082824f1a223bd400784f1090e3bbc0c8820f08323b7c0e187570e9e1cec13f806b1d8633d406780c100ba1514a358fbb1d62097438b84311de613642108e4f01c602648e182f10fae0da22a2c06700d239fc08280cd0182157c09581db0b5e094212cc06700de00240348e7f020a093c6888ef5001e13c42438eef0322083c20c8edf03861d5c3a7827f19ea009400b846708d2157c308861308423ac4021812b03b60962000c1c30eae1d3c0378067001e093c77a84871dde00240348e7f020a0204000885d1c9e12fc2a2441980ce01a473f806b1d86009400b832101de470c477885d097e119a0c8c06f00ce003c1278ef5090e3bbc688859700d63b0c03680691df2064420c88f107521bf477d83a70c321b3c3198972883305744bd80671df201a473f806b1d8601b41cc84191dd9070e0378067001e093c77a84871dde34442cb800900d239fc082806b1d8601b494f8eed03863be40c8815d12f6106637e8efb0c3225cc319875f064f207c474427f80de019c1278ef5001e13c400480691cfe041408f81b51d3e215410180ed10fe47bc13f430b80860b24758427f80ce01a473f820300d63b0c02e877d23ce08ec194832703ba3bb43f08ed4849f019c0378cf52899058601f8081020a080c0be80df0e7a1ce48eb8719102e0aa40b04235840605f40c4d1ef0e7904b606880c109be150a037c12d01ca039c06e800f091e122c0c490e321ba3dcc037907083130344060927d001e123c6fe81890d721afc37a418980da003c2478fdf025a03747bf800900d2404c08280e5046a01ac85c8dfd0072033c06082c9214609740b384e308420da4055825882cf0304012801708d202c42a285ff05e21d4c3c08280825b002401c812d00e1059627b946c825b1cb43aa872f001e123c004806b00d2059c0c48165202642e4082929f21ee04b4004800f091e01a48098105125e1d3c39d8039004a005c13f846708d2157c308824f025509fe25f84d709b23dfc04b824f83b6096420d86f4825b0024007848f00d2404c082806b21721cbc3a7872d007201740128017221e021c218938b0e46428c8698fbb0c26157c234812b025a076c1be87db288a13a20b2c16502cd06260c4800900d21cb43aa800f091e41fc8098203045704140b1418980ce002408f8069036a1cbc39d800f091e00e424880d10182150c43b84bf09be08ac0c485c928624122115cfef02fa3cda0c4c0090e5a1d5408281892106070e107816283130c2c0044167801e122c03590b5091e43fc39687e501a2030403680670a924f3c35086c127ca437427f8619064a19f2007c0d1018201b40b3800f1bee06247fe944b220d06260b3800f00da002401c822b00d240440bd824f220e03a4082806b216e01740c4910b041e13cc0e1827f21be0c843bc872d102e021404190d107a6411213fc00f02ce0024034806d202205ec08280390456093c88380e90312442c10784f303860334060841904aa076c0b18167001e01b40048039045601a4808817b049e441c07481050eae1d6c3a787330256484c2af8fbb2141070e034806d202201ac85b805d075243cc194839910ae1eaa0c4c00f00da059c0048039045601a4808817b0312093c883859700d642dc2e4815d038625ec13f86c307c20e641d488f08d8701b486f822921e61064481841324121b9213fc167001201a4036800f202205ec01c822b0312093c88385c9038621dc0358067067a0b542d78fba849f01b406880cd018201bc2a493cf1ef61a84360910d01ba01c486f83250e5e1cd439d871f0696))))) (q (q (q (ReplayFast.packedGroup 6 0xfc11a8f1b1d9a3aa427b84310406078c06f8189097e119c2af812b287e1d343aa8715055220ba11ac167036605dc03382ab097e062467541a98fa612820c4c03f020a08d20b3c1b302ee0414035806702ce04b472b8e471c92021c27b82cf047239320b3c1b300ce3aa40b382cf1dd1059e0338f1b09ee021c0358ecd02ee041411c402182c201bc0128017004216bc23340218352058426c806f02ce02dc00081b300ce00840408e591c8e21fc42f402182c2136425f806f02ce02dc00081b3001e002408f80cd00ce00840c48ea91d3a391c27880ef04fe083c1048ead1d1216ec0fe81d884ff00fc033806b1d360c8402e885105f20bd20c4c16109b212fc0b380b702ee0024082800f00d6019c0c48e591c92393427882398642070a0e2c5bb03b106261018177001204140c4416789a60aaa0b0c0b700de00040d981770012041400780d10182019c0d4816704fe071415682030a8612fc26a81611ca606260f181890dd1058606880c10a86135425f8203020a019c216804502c213fc11c873b02fa4f3c72e416181a203042a184d5040601ac03381611c92393419080eb287d058606880c10a8612fc101806b00ce017406f8161287e3b0419293cf1da10b663648594855b019c674944c838b003c03780b702ce09fc0d48001036605dc004810500d6019c02e81c5055a13dc21882d91d8e3a8c7718efd0642080c075906685b30414035806700ba011416c8e9b1d424a7c3ab871704ba0bd61658e9885b30114082806b00ce017416c8ee11d824a7c3ab871704ba3aba16cc045020a01ac03382d91d8a0c8c0e142d981d6080c082806700ba0c848f387ab0e320e6412e82cb1d650ab6035806700ba3a9c7658ee71e02080c075832107321eac27f93cf1e3d0716007806f016e00040d9817700120414035806700ba0ab47538ecb1e12080c216804504721d9c3918edb07a6071474941c38406070a156c00f000201bc05b816704fe06a40d981770012041406880c100ce152416c820305ea0ab40758cf324c50bd6035806724c633bc1908cf285b3019c6749262855b13dc8e1427f84fe021c06880c100ce0aac26a84e11a061bd435e854884ff020406880c100ce337ca25425f8d0a096638586fe84731d5c0b14167801e02dc03381a9101601bc00081b310c203ac10181770012041412f816710fe47c411e416782ce0c840d9886101d605dc0828239253e0e643ae87c1256108e60338f0b008a10b40d9886102ce05dc78183c504060414033805d10b247c411c82f504b23b74391874284bf019c05b81a9001e202c037800103662184205825f09e20964781425f80ce02dc0d4800f101601bc00081b310c2102c13f883702ce0c84075820302ee0024060805d002e0ab4243887f1dfa0c2c11d81db03ba02b474782f107a63b5c12f82d90f324e3a185c203020a47c2156c1b310c2102c0b3832101d6080c0bb80671e060ab4a1f42f580ce077474a42ad80ce505a13fc00f016e059c03381a910160c84037800103662184075820302ee0024082805d010200fc0f191f1047608e443f840b1e163c0c2168259102e05843a6844d0255096603384ff09fa3c9437e8f2283530b3c000416780d6019c4278ec6816f01bc00081b3001e122c0b381a9016e04b46cc944c816f06a40b38009007201bc00081b302ee01ac05b8f4d05960aac06e9055097e0b3c75a9064816f000416781a902ce01bc00081b3001e002412c80b701ba039c7a840b78556134c25f81b302ee034406080b704fe1a842a442ab81a203042a140b7807204147a880b70596416213fc039020a1de4190872d0e6a1c7c1a4827f1eb20b2c043843127163d2a13fc1050ef21cb43aa929f0e5e1cec01c80b7012e0bd40f082cb20ba415c1e9903284b306a4007848b001200e40378001036605dc0828f55016e0b2c82f41a9801205dc12c4167801e00240378001036605dc12c848b091e00e4082806d00d606a483581671eb60b2c05b906082cf059c165906082cf01ac835803900ba09740b384d9059e424c839808708624d8c3bc40b784ba020406e92130e5a1d548e6938b02c611cc05b82b084b304143c9406f9f62003c12c827f00de1244004817b091e0414000811f00d601a4033815d110606dc11485e710321f4415590cb078a243c16790f10ef21cb43aa929f081d0aae248848b132e513213fd39b12f5096606880c104b21524350800900de05ec007848f0916124403586c104fe43ac86191030ef20c8427f86190e5a1f9433f427f81a2030412c85490012047c98a944084b30024037817b001e123c2458491000201b4034912b0b261724a2e918110ee01ac8658025002e11ac1db863711e244dc4b9424f902a17a2037c009023e01bc0c8c06d00d2164c98a85c902ba0ab42cc859f12f501be0048105001e047c034806700de064475581b70406093c27884f71e42058c78e945d0eae1484438873b1e1a1134022886f02fa135472d424f80de019c004811f00d206440db88551d560004101806b00ce3b3c08282cf1dd60c840e1c0eb23850646000800f03220964004810500de019c79084f1038603340608255049e09fc8e180cd00ce0024000810500de003c0c88f2109e2121c78682ab1e0a070c060825504ae34241078f270df646746ab425980d6019c767832104b1) (ReplayFast.packedGroup 6 0x19fc333856f084212fc3788087010202142dd81d11bba34cc05980f301ea0f4c21346498cc6199c04080851162257413d92d70bcf19f4210456f8842179c324856f0cce128496687f70eee1e8c9619325110d15be2b786498c921ae63338083010202144b081d11afa0c2468c46498bce108435c88bd0c924c9235cc5e70d724c9433f81d111611ae632484208d6f09ec301467f8106021c0428d850c9a35f22f3c4211216199c33185e70c931e843fa867c8a8b106c29085450c9119f696684a08c9315bc3788087010a1bfc32386491bb9179e0408085114a146c482456f8842226448584a1259a4af49614545a5ce1514250455f8de21bfa2a2c6a1084212fc378852912c21bfc324808701020214323869721b64cf47b745218de20fcc381451b84f60bfa271c4e31172198c45e44e38ce2199c4c044a18842021c040808512ee199c33188b712de09ec17f879d0f4246443fa84cf088e114c4a184a109c315e426bc11f070912862a7895888eb210c370447383a208f2210c4210cc619bc49b4421884224c433289808843115421086670ce624da22ac085010209ec17f879d089746441bf44219152199445e441d86e60e8a20dc4211192106c472841d11b6113c04380810a4e13343f8881d0c011086465866511bd107633188de8837198446f44198b2e1b7a1dac3f50e010ea635593750dc90c463c3807086170db41ec4303885a11ea17ac0f701650ab628783370ca61a7a155c5550b9a1632154c5cd06c10a0e02a8156850332442298c6e84ff097419482ae84cf03c4954423d8a9e170211dc6d323be08e62fb8032846b166c8a242098e261b120d4c42f098212820c8c627283d0626133918882c3044c8fe412d8cca17e42558656821300e49b240cf82160e7c950409585ce0c52037c3030043014c05640178106042410491ca801f501c370400b8c32495a004c0d1019e19aca2a400181a2030403580690012003c000800b002e008424880390916123c8029021205e04b41678f41201a03742a193cf097e40c430c82cb1ff6172c39f9422804301a4033811f03223a1a00bc06900ce002c000800f019a03040358025002e02540378ce51cf639dc0d9880902c23f341288021081210740ed8e7d059639e437a91b70c22146c722406f80d203440608025002e122c247806f0312150c0108ff308d205847f84189891601bc06880c12896122c247818900de01a40108ff309c6058437a4189891601bc06880c12896123c03480cd018201ac8018ff31e7e06cc1658fcd04a20b3c7fc840903b646dc805409580d2002c000800f001201ac0c480390916123c0c2806f012a12fc0d4944d20063cfc167817d111e402a0d4c095091601bc06880c1289612fc0c2848f00d201ac010900309b20b3c816900b09ee10c43bc81a90e5902560c280e5091e00e403480d1018201ac01280170a86008480184690bfe184c1678ff920160974909872f0e761c8404a828124b63cfa0c4c067001601a4673409583c60252037c069125e35ba02ec73d0f060a02010c0690ade122c247901e802b1b6436a85b480170054005806f0002002493d811f1e8d0056005806f0b2e0004004844700421bac00a817911061f8c00a80e5001200e40bc8764802b0024007800100de002c0108189002a1bac2cb805c8313000403786eb0042002c2cb8009031205ec02e4189800201bc010800b125e202416580671d7601ac76680cd0182009400b81611f9a094437a82cf0812076c3088ee9236e11a42718e5880bb220c36f8849102a165c2f48876802b0344060806b00ce01740bd8e9b1d5204b41678e471d3a00fc9c18543097e00520b1c24f109104ae39486e281c720042b140218016002401081790ef502de01f82828043003c278848f00de000401080b7001e123c0338cea816f24bc01280171f9a058405b8ff108d102de20b841d125e01ac03386f51ae6138c26b866f1c9239347288e570dd619140778321041a0e64043861710990086007800b00de0024000803f0042038c278848f125e0334060806b00ce01740128017004602dc7e6825102c210740ed86f51ae611543088469097e19cc04b87410e7a479437586450c2e0ecc23f885b0862057c7658ee708ea3ae205bc48f004a005c05b84690c2204aa05bc067091e3a9c26180910a3213a46b982cf03123a72010c06f0012003c000800b007e24bc05b8163097e038c24786f502c20b3c16580671d3a01ac74d809100ba3a6418d80208313123c033806b1d36038c02e9463002b005417a4163816e01bc0078001091e24bc37a812b02c3107c7e6412b802e0094234809100ce184c1678e9906363a7417c88b50a4a229a05bc0d1004a005c26b945108d1008617c8863002b097419085cb08ea1cf40af91ce8017003c004800100de02dc0b08021025613c428c81b300d6019c00a800b1d363b2c43f808702c60b3c760416380ce01ac0d98e9b040605dc08281632386475c19189830efa3b1411d81dd07a63a2a00ac00f0012000403780b702c2008409584f1036605dc2cb810500ba16bc2d88015040603b443f816310be25ec8eb88f723861df4190823d02cf1c943724015804a005c23384bf09e20414033805d1d4e021c2188fbb1d32010c12e80150fda1282095c1b302ee0414035806700ba009400b81670102)) (q (ReplayFast.packedGroup 6 0x1fc611987f09cbb165c94a4e598d9e0f5a724c3730e7920768c8881d070639243034e55824615bc0f44e5180ae11a2726c093258139262238e47823e15e2722c54f1c7f016412cc0550af10036006825918f5339e13d8c808f4719b43d147258e4a1b821efc37307bd202619e8ce684b3190c0068cad001a38fc5bc802522ee4a4c25e8259088210d434788090b1a165c41b93a49c873cac41048098cd61c2c37a87030d9620249bc853f235d38fe0068e25a52612e26eec45308a230626ecc1270ac9361e2cc84510ac5265e02c846a92e7114c995496d8572107248fc02d05dd0036006866b0de61bc438192930dfe12dca058441123e17023fbc96d10410036385849d12e61fdc00689969ae7100c381497396de1fde385849d0fed2036406883e8fef1c2c68c800d0fee2974524899115691fde0068d730fee361c23789729b5309ec8a34973825225cc6cec27b27ed25ce4b98b2e9b0f04a43858c0507021c0c3d783e10f92103c1198cb09ae72e2c3218b95001e11445aa4d6987c246a26aec3650845355e2de86d29a6709ec4314d1983a225e245ac0a103f222d40fd497392e62c82688c55502de163a675c09103d5339e114841486ab0d9c1aa4ce3846608bc4e84997961e32244c8c27b28bd263613d93350c0d261e02880b4930709ec1bf497b8126133a4bcd1490b8125d608f93a492e7166c9d2496d900a15aa006c63f0019254e139837e9283140c28786c4927b15740eb85c08fef0fcc3f2400d801a250c49e846f12da1fdc4a08c9518a2003c2278c249283254c2298941157e04a44a7c38110ab21543da4941929e25024a9c953129f165c15547f792da32242aa87f7129d25b65b78b9517162d8c229800e92b30ffc3814953928231ca4a7ccc312831b8c4a0884092930dcc9ad49438876142c25b4941900215942b18129156a114c547493d83a2170433f86c90aba110417192f7096e031c06a916f014a07ec0fc813b04ad1e4e21a87929273084c10b83da925f0f5c10e81d886c34b043b787c8801b12941b0808f10121c2c3f284010dea1b24006835126b20362493c5030a912486119822f1449244e8d586e2921f12f428184ec82d304cc0b4477d8efa29c2484c909186a16ac51249098b4a16a44fc4903846626aa47ec08f0aea15dc21a923491f7117c97748f7821a053a478c23311df14b42f448e98e121c0a46fc00111f5229e3b785791017047c3bd4443805e007c0aa436190160d8463d84430156326c44b86e0804b009445348dd8aae00ca221c4431959230e90786de917f090406c48b5848e0552453c0d10979227e1ff8706912f21044248801102a4baa449c70d0dfd15a62b4888f900a2082441c59b0b3e30da43fc59b0b3e30e243ec3a510ef086c438c11303b11f861f087e10dc521be13984470c2921ae07f854890d309cc431d0850dc921863d8838090bb0fcc9d9480b90160d8442e485f90821b8242ecb7918f62a9464d8129195a166c9e3485b8a1e504425e48598252215e11981ea90ab20142b4484f90621a923c0c3570f01202e1b084438daa1c2437f850f097a1104221880a905f04a4417484d80660dec41ec5590da520de0948aa4905f08cc414c38126a61052405c6d3079e1c0a404c4030fc91fde2cb858c8fe310543f6d2090dc11fae9be8ef688df1b5423747e58e161c0a1b0d2e706c11f8e2cd856a8ebb0d7418d41598daa05621b0c75d06c11f86904919e8fb7016427647d78b364f223d5c461054218523d1c35f04111e5e23084ec8f270a5430a47858b32166c61f47838b32166c6224781852a0c6a3bec23113d11dee11981e48ef308dc4ce4777821a055a3b6c23318211dae094875fa77215aa3aec75d0b7a1294254808f03ae0b8c006875f00661dac080829306351dae27680590ecb0d6418d475d894a12a404780a901461d744ba875f85be075406c475d8eba1d7a2eec5dd0bb2177c6d4475f811e075c171894900651d763ae81d702ae1d7c04782df03aa036438682551212225c09482331a891d7e1e987028ebb16f40eb875c8bbb36942ee8e3e8ebb0f4c381808f272e237401947578b32166c5ac47538b3616744ec453581d214d23a8c4fb0fd51d3e2d4940c81bf0a5c92f40b781be02da3a6c0e928551d1e03193848e830394921473f81d24db204ac6670129172e02085ca8e7b1b64a02472981d620f20d4c4ef0351071610f81c480df03d4037417d807e05f2391c21925691c8606e8828876b1c341da46c386da0f5a345c663261519f6385868a87930f249ce4651843e4a8a2a2c651231512863848700884319f436180b08837151433084a10cc6261420d84210102021c0428667117e09ec17f87a10fea133c22789268e2f18e42424715897212dc2a784350af11ba623485748d87007400f82ef01ae12da35fc1d10b851ae60e8867f8b821b441ee467d818a031c1778031096d1516250841b0842021c040808513261514334898104f60bfc3ce87a123221fd42678961088e114c4a5854f09c1179e28a833701b115be8c983808a8b264c33688bc8943106c2a2856f0bce1fcc40987f70eee17244b0867d1132128440985c9084212fc04180810a52179411486b903a234649f780f71b0d19f62108083010207a408f81291296153c2bb85970942192629485e08adf106c324841b0a8a) (q (ReplayFast.packedGroup 6 0x32ac6518c2f0a5a3ee4352415d8e120f1c13540099f221c2436a86f50cd600240ae8cab004a3e4400483c302ba2de46518fcb17ed05761e187090daa1bd40e88fbb116a1b447c785c526020f6c04784db0b92174c20081f902ba091c06c40099f221c2436a86f50cd600940048faf1e9632ac6518fcb963209ec617852d1f8b44fc7e1d34d10613ee641893f318f53d2e1be87090daa1bd40e888b50da23e3c2e283db09b60f840fc81fb0452047c43040099e2a00245bc4f13846e063a49cc343107720ec355400980120db40a5934a90b70d0c89f84e79e6e1032004cf1516f224e40e4808b1f221c2436a86f506da3ee41e0838d071e457c166811f03da07c4164863b0b2e002473b85c90baa057406c81030a324bd463d40df8a5a4c1a004c66b10b6002434f80df0a123d5c21c84e6909f14b49f9884e92733e447a58f1306f61cac7c789391d6a095c0aa804f018e007c02b84bd01fe139a7c7c379079e3e3a767c36d03a23b3a7dfc70909423ef628a8702916b3eec7768e6107ba0f6400e8023005a0cd49ca840301b2153c45a4fbb8ba212942e14f139e2639827dcc40109420cdc3614fb59e2a328a7d8c98d16313ebe78a8bf69f5346744ea4fa383a24ed2264d31909913e460128f909f3308dc4df4f9783a23ae27c8c7090daa190c33a86f49f1f128419b82ee9e970db4767d17b078245c2395c1f703f2013c0aa41f3824e1d7a012cf150049033629492f2804b033463d872b248a1c24012836d1dda1c343ec866f1e36326c4af8b1919562fdc6568ecf0686166c36f92bf03e6225c3ce8f4a9f17169c6144f378e4e1f320f9c36d0726185408f81f28e571f6479b872b16f13dd62d08b509eb34e3408080d706d1204633b85c91ced1cae64d836d0e563d640668cab18f6166c62d8bf70a524afc40882990bd245c411b83bf143d3d661b68f5919593d8e33b83e109413d7e1df93488973143425c4f5987824b527abc5570da53cde1be8f369073205441c4f559e423d4602981fa9e9b0d0c3534f13803a00b47894f378c823cda7a5c09104e60c02756c3f31d593cfe2aa86d29e77143425b4f379e2a0092797c3b723613cae2e487029e4f08dc20a4f258b922172401c599089a14942b184c90fe6200a012c02519593c860fb81fb01e602c278fc01d0062119a012c0251e42326c2cd92f910023c7c2b14ecf8be217bc7674f1f98b611346174f158b9a4b9a012c02505522de40128f15055232b278acf25004a3c5278bc3430e493c5678a866f1e3e3c5c30a4f1f84e63c7a792c02505523c82791c4590c2900960e880251e4632b478bc4471e2d3c8e0e88f21819a31ea78ccf191e0d3c762cd859f0b4627da012c1d11e3619bc3ec8ef9004a3b9476785ef0c2a32b41398f1c9e3f220c4314f1da3ea2de23cbc66f014e1e5a78dc66f003e029c230890e9e3316742d08c3a977f2efc2cc8ba69e2f220c0954f158d9e17c47304f0d9e1a2f9a789c1551d711d5e3ab8b59170e16645b947579e261d5c2d28b4c9e272d442cf8b6a9e1b16945e44bab9756167c5d14f0794563c064ff859914313be6044808f017e032c9d14ef39d8a0f5a776c08b00523982773c0ff235d034680a90bb1dee43947e590f906520e640bd80e7237d009606080d1004a15242724ee58be20a2430a4ee38b4a2722770c5290a5a2d2a76ec5ab16a13b66286850f1ced03360668ed786da052c14c8392819b3abc0668b78858f109416384269d733ad41ec821703ed237e16581b4819b033475c846308b646742a68ea111be3b3c0458ed107e63b5246fc6d711be1c347f84ed587b20f6c0468ec49da7022c04683da819b102475c846308b611748ce8ed10a9a3a8476780c1019a51749cc82570ae607f2768c0bf0192095c9db4ecf9d8a00cc765c1cd1cc13b161bc837b00653b06045808903f53af62f882709d733abc2a68579023e15d42cb8e791d713ab61ed808d1d593aee1f984249d734f1c6564eb78a5a44fa75ac1f703f603cc12b490f921e13aa759c34308193abe2e684729d5b1c341f9919507b63a9e19b87009d4b1bc43804ea387ae151436947d98dae19a43ec4ea18dae0de42f886d29d3f14a42928c309d3b14a42928c429d3714942d285e09d3316a42d2919d13f53a5e16486149d2b092c2134e798a9a39e2749c11f278d1ec63d8837e9d230dcc1ff83d89d1f0dcc1ff83d69d1b04a41c04e8b82522a0a1d4c3430a5a0ea2744c56f03d53a162948093099920a61a188289cff054c1298d449a43024c6904e7b80660de411d4e798b5a15d273bc7090dfd39d613991f49cdf15e42ba811f0b2e4f1a736c04f015939a63cd88409c4b05d42ca400d9cda003471248a78466178a40ed3c113811f869e08a2c8f8b08c40f2400d8c860032290c597265d003600686d90f8a148497b47c5801a153c2e081c108e61f145ca8b4514ba2e0c31f8b8b0dc2003c4208447114d1f1600684731cda1b64385863f1a02153c2e081c10f8a330c6398abf181e32ec597827b1c9a20743b847c59cea1f1455a8da914911f162a785c1038239bc08f932f0e2a15e42cb850f088e1f143f08e689ceb32c4738cda9164139be2b7877b03d22f7c0498ae69cdb003436c871a9cd3003c6024e678bee1b4a732c04f01ea02b2731c18907ad39861ee83d9066a0bba72fc5250bc1) (ReplayFast.packedGroup 6 0x14da888c05905494436824803302620e3a885c50d09694416368858ea2072c4c592859d138943ee2d485a3161541ae36d906aa1ef19940ac50f38a4e113c4a0c6a527c21802343c9410d0e195a878c53f23f543be25985bea1db15642c850eb86be1c4c21350e980b23a1a873c5cd254d436617582df0011435e109808b01fe4762869c0ef245943460f881d8a19f18ac8a94333811a0ccc06c443189ee10c423b47418bb6081c3a050cd82260712865c5ed0cb1432634286588b6716cc8e950c5823e510a861c66d22e53cae1f08f2aa17b17cc38e50bb83a21b441ec44b78ca612da85ccd01001142de2d49092a16b169490150b38b36480a4abc957216301b403485550b9a1652761cec30c323bc2857c70b0e013aee33880370c2920ae38e82e71cb11c7633392d284ff097438e827e8f8f1c3475d47158e161c523d5c0ab25491d6e33987aa8e9b19bc98945cb81c2172a039c66527d9004624a803d00e5000e0bf874d091e1d6c415801100064aaa1aec08323890d3e1ae834f01b11d2e02b917f02a101f6025807c8d031d2c3e38680a15b1a7438050ab88ea20ca853c6770d49427602b8466a13703fc8ff50998e020cdc01283db0232076284bc3431f72249284ad2e10dc110461a18410a127048c9e350918d1a4b92847c2cb0635423625285bea117108c844c3312701220e4418c250b4a320a3aec09f0eb9421e87290a51f0246dc85d50858112023c27550838116023c2e25081a6764a5c272501782e2164482c858e975f05c41d3483d8116022405f80c9202d03c681c883c816303c405841b1836207f224ec66909392e9e7628ba697472e8c5d7507b9d8204fc7684ba7a2822e9c0195079822207ea839c1fd03f204349b55071839e04bc0fd50538066073476a42a38546414a835c36b26b541a62d48c4aa0cf116c2a88578a0cb022c04683dca0c343349eb90989d0f023c743505f844a0f6233fc1cf0cfd2efe5df858ca0bb0cbc19886589f3b0db41c7421b8436044c0ba4e87886a00ca739ce871f5a39cc0bf8f9c9d570d7c18d4e879d563a1c0c28ff49d5705e40bd8eaa9757110425a4ba3975616945d150598a2212122c9c5970b253ae679d85c48397072c2e04ba7a06204dc0e6811d03ee068475c4ba397422e8c2cd8ba6a0af14942685053851e41248295055a0721b4a829c135071d414608b86d2a09f04d4019504d95e6166c577504986de0dc4019503986ea40e2822c0532441410e57b8b250b322c4a81ec0d5090916062c086d2a0730ddc01950378a0e150a80dd01b13e616a4610501b8b46166c4fb4f9b80c63e6a7c5c2371e313ad680d8eb49e3314942f44f079e323c1c7c58c86a06715641bb86d2a063450401981370aed40be05584e8a05704f41ca4bbfa62e16d25d7cbbf175d3c367868bd517e216646014f0d9e1a167c2cd8bcca05343e4812d0e508164202811c10f20430444369501f818e035412b48bf848e22fa80dc21903ed405e12b81f4a02b1bac87f500f8a4a403a804c09f03f119fe2ae85c087e317b433382e70cb20fc40e8867f0dfa0f6a1f8d00907e140465b2852516ad30562968e9f1829403e22685992255402633382e701560a5418c50058cce45ca3c9c6d722e50fc617385ed0cce197432c850f0f2612d21f7c3ef07e1400e98086bf0ab612da800c9cd1fff16ac5a64ffb9ff6167c2d189b49ff72bbc2d589b89d4f009c75342fb88961e7417d4e81a03e3a04247901a9ff311a42198ff78b224a2c2c64ff1864e4fea7f7c1d10b893f66596827b17213e267f3838c9d5f111c0074ea7803205547604e99966209ec5cb4e939f1242aa738c79b05fd25d620181c907b11c56200868f0e0100962008ea707ad0026012800912ea3abc65143c39d461c1a004c00907860db438a8b831ce232ea38ac3c30da200244ba87150b2e15dc09f8e99146a169c6224715878625d47ec8fef0e2a4f143db837f04f62c6238ac6d103a24c042e2850d1d261c527f7cfd9001232b40048b2f04f625d41e1837306da0de4368802503a24c042e28ead0ba21c5409f8149079a0a946d94fd987860db47ec47158af207ec26c8714878725d41e18eaf19353fae36982398bea08e27eec1d107b13ec62e487049d97115c2bc4e6fa33a2dba6aec3b312bf1c4c6ae43c3878625d44af8f150a9a39bc2238fb092bf25d41e1895f233a3c5456389cf0b523f721e1c9750db200242a68ecb07853bb61ff8e629d970744656495f92ea052c1c9917b03a23b2c776895f052e0a1c36d8fe722823fa68ef85789fcf0a1c14b80329fcb0f1497d4fe18cd613b27efc55726b525d60128fb51e2a326c78a897516313f6678a8b7892eb3f3c7ec859b12ea3c547eecd3316f125d611a8fd88e731f4c39c4235846a09cc2cd836d12ea0e4a7edc5d50dfd3f660048fd39e2a32b27e7cf1518f53f362e486770e0d3f2e07786a3064a45d27ddc44f001d3b3e74a80d89837114c2288c1a982f114c2288c16801300240128cb100123b3c5c1899116413b3e0048ecf1935398e1b98e6308393ee6411881b0fa220c42068f630d4d3b2e0168eca9f23029c0fe4f8f824e0e0206fc59901bd3d2e2d893309e4f0d0c79348b58f9220d226dc34324d511be335846e87874e4c73040098daa00943848f910dea19ac0048ead07e60744250867702ba)))) (q (q (ReplayFast.packedGroup 6 0x1b6437982c3059e33bc679832104ba0ac43c487910e761f7c8f891f7092634148fd8cdf06360be42e5844f161947ee28280f70a9147de36b86d50c8a189c6878cf30db21bcc36d8c2718522d3461186a3090636a468291f395de15242a080a3063547c667e8cff01820c0a022d1e319da01a436b86d50c8a185c36c8465097e33d416182cf19de33cc190825d05621e243c8873b0fbe172c66f8053008a486467f51e3859633d2022c6d70db20114244848d19fa34148d4c4df08c9011636b86d9060611ec67e842b08d500fe36b86d50db200d40028039007e01140218cfd19be33b4322846524324cdc15e82c90c2e137c67f8d0319de33cc68284f7064212348f1847c8bbb48ac03b45db8b2e17742ed8da0a2b311dc25f84d90a6a33cc6828d0319fe46a42ef84f122b210c229ac03900ee1cb43ea91f10862388c2ef84ef0a6947c67108e2f0bbe13c429a447780a61b5c36c8d9b19d200e403b872d0faa10c423b846d1b3d176e2ed85df1c7511b626c846ca3df137c95b51e79b3610c46cf4477886210ac21a847709e238ba6fcc7d5086237e28ecc20d04550046074801083731b5436c86db18522d640b6c129150d03060608e111be612441698cfc8183122424b8df705a633fa034c0c10b2e047c36586ef0d9201a4835816d0b1e164428881b923b2009406c4fe58d8e1bcc32b86d91b62220c8f341b9836e0b4c0dc416d82da2e8e2ea92928f631bbc37f416d8182165c835816d00d2036436586ef00490d9e5588129190d03067f28367018e031406080bf0daa1b647868ba3045203cc45f87b10b2e1b2c37783e10e0617341ec80c701861b2443b81d90b2200bc38b47b18db61b5436c87570de6103c3d887cb04e6210c18d86e123cf1b6c36a86d90eae1b5c821827b0f0b32343c28cb497471b6436a811f0b2e01ec6ab8ba323de479a8f2c59f23c9479e03d811f0b2e06fc36d86d50db21d5c36b91e7190e32d42b08129156207f404f80a10596410c232827b1b6d479e8f3859700f6047c0db83670b3247c4061811f0dde1b5436c86f30d8a1bfc07b85cd03fa21c40ee8a9ea3e31b5436c86851929479e2cb807b023e1b6436a8d5717461b6c3ab83670dde1bcc8f38c2902522a1c0fe80f7013e1b1434280089fcb09347f24d57876e355a61acc350f0a308a8f3c6d906ce01ec08f86ef0de647bc07f91e70d8947be36c85970dde06dc0ad86e1107e1ee41cd83e10e02479e3428882a3cb169464051e18dae1b6490c51d98d92086410a858ea3af276413d8a30a3871b5436c86db16e628640918a9ea37f2a7c0938a60a14f166c2d18a28a1171b240b6858f043206da835c6cb20c901a6364806900da16423c6c46519f90ace19483990f1a0aca7dfc21910b927761f98fbf11d21284386908b0f8d21e62f988758d221962193ca270d22185c31b8a250c7228a4193863b145621d485e89bc90eb21d443c8da913a20eb41de89dd13ce0d0c370884710961c9c3e88835227e1a9c206820501da13d41f18680a02b027c18d4327864e18ec5154ff9a04600ca193cff913a20c9c51386910be6196431c8a29202a279c38693a6a02b0b5c37088410f360b9c8b889bd04e644ea7fcca270d2217cc19386590c6e28946d482e713793e1e38683f5259521ee1f984228c13103433b93d8864f0c9c3328a26883346fc2cf91c2864f18e431b83270c76106224dd015225510665158a25140a28442298a2913ee15042328f1d0b6a4ce2193c54d0c6e18ec515887b088e10644e883270b2e15dc02b846908660aac50d43278c6e28947c38637144a0c9c30444198c6e289431d8a2b10f6111c24d827300b21824234881f005e41ac42384191ff1126e5028639145227dc29386370c7628ac43d844727d642ac7fc85970ae61b7c24d8393072a211c23886cf05861c9c85386329ff315dc02b8ff89f0f09ec8eb89bc92af0074930487b8de621ec4ab8f87003a00c42fb91ce9f0f18dc31c8f8723af199c51350a981ce484a7c3c579144a26f47c3814b02922744152827b140a28a44fb8541089e149c8544f87937a281451489a7012627dc2a0844f0a4e3e1c02780b4a3ab09cc8a351cf9d8a1b4a8e5c0f904a1471622e8574a38715d450840f181e200ca844c515211146fe2cf854d142146de3488e76a35f175c381505f843e417a8d5c555175546a607380eb01de3aa28c9c6eb24d9214e205832310a5008e01880290046007477941698a9e0dcc0eb8168816315340b785908093012405851898a9a4c542ba8057231140362a693029e8b015c2ba4d5782de06ea0e2cd5707b9046633382e707b60f5c3678119038a1972775d00d1dd63d122e0c10d02221702855c3ad251d40d60468337213540360f18f449f7b3ef434f4d7985ae07041ed41e18e1a0fbc38141dd83ba35e40f18d1683bb07840ee8d1a9ea70b442144f459ea607747a24eeb83c240d273ed0ab0d55017602082f900ba172a0c5ce7d031605fc8064e7d9cfa06047755191805611a28c5c43908d14626085928ca2ef024c4e25137803644da7a1c08501063d0a89bc02f08d144d612e82b0a267010404b513181f2085412b512f81da49a2896c04b02a944a607c8256a24f140427a85e0a197198c865439d80c2018c1ce5125a8420b5288ec66d0629445e1e2895ea22b12b42e2453789de) (ReplayFast.packedGroup 6 0x3cca3fdc4c709823cc229bc0e90ff614da44dc89b129a04a44704db1809e055a236c0530dae1b642364d3d80ae055a236c43508d914de26085368d6f1adc18c4d3580a64782693c3dd043a0f5a07dc6d3079e197203ec0fb00f9308e018846a90e3052c76047ff827a3b023eac0931d111e1e047808d24dd1e0629485e88ea7024c09481ea8e7f19bc39f4741811202349d5473f88ba421239bc6710f011cce044808d24ed1ade00c80290d6d0bde8308db305e60bdc7b94721882e3b4a35bc35b0549177e047808d2839176e13983128ac3024c2684535811202349d644fd8cde3be21efc08d01160ffc1ef44838ae611aa23ec08d01164cb201bc45d006e1d3223dc47705c63bca23bc03303ae3b52195c5ed005e0b9c1bd871d24e20f7428781d709690c46046808f24e102be1738095063203d405743038be20a343a642b187aa1b4a0eec291062906ee2e686fe8373482c390417d891e36ea05dc4a70cad02de3198644812f480437f406d81d2039c6f44045869e3b3a01fc045007e15840368127012e167c36c901a812f025c36a86d91e01025e36a8a2a80db1b5436d8753170e1b6c36b85a300da274a022c03f0daa1b6436d8045139a3ffc5b9404582fa011401f86d70daa1b6405b8a13143236a48a38097137102de36a80bb016d05f605b8045007e1b5c36a86d90de60cf40be81b9030e16a46468c971322440c1ab8bf1082a20ec3e485190a52206c62a8601015646b20dcc03f016e05f436b86d50db2284c50c8a17067a36a437089b9108e212c1ab87270fa2278c35585df082905f636b86d50db20d6c0be8a13143236a44dc417d8daa02ee36c85a70b5230a205bc03f0dae1b5436c8a11190e32040c380b7067a1b84420884b10361f4420a8be706ae1adc7fd40b78db200fc36a8c8714221b5c64080451b5243ec36c86d719021b546439147012f09cc36c80951f9d01ee3f6919e80d31b5c36a8644808b00fc36d86d90dae502436a80450ac201a403d8129001e26ba03dc0690ac21b6436d86d7281201b636d86d5001e2762034c6d50db6168c093812514c1011601f86d90db6470c0348045200101a68e186d9134616ac53d404599aa00fc36d86d90dae50248e1812305960b3c6d489b9012a481201fc045078a01a436b86c70dde1b54379803f00da025c03d807923c245443228627059a0b442418429084609141249369062a19648f584ed12863f9204bc3c50b2e047c0dd81bf042a093483586d500da1b5c3778645090603641a983ef084500fe02283c500d2165c08f86d70daa1b246fb86450c2e025c01f81bf19ea1cfc6fe92490b19025e1e286ef1ea6165c364819d0b21011602282d319a901160bb804500d200fc1888097017606dc03b872d239a1f5436b86d50db21b6c32282c305960b3c30b80b702fa15846148b4d184636a45778095110505f630b8e111b9e36dc313817d226906de24b84991c2902ee0228311012e01a40bb86d70daa02ec0db84970c8a18ac31382cb059e185c6e78e1f1b6e378ca118787021106de0bb804500d200fc03b872d239a02ec2828311012e1b5c36a86d90de61914315862705960b3c30b81b71b9e37242b08c2717920d0c8f941b78dae1b5436c817d056209746db85611852451c611417d86560c846f840bb808a0c4404b8069007e05dc36b86d5018201dc39687d5239a191416182cb059e185c05b8dd11b76379405cc25d06420ac205bc30308fa11ec6e780bb00260ac204bc069007e165c36480b7012e067c924858e812f1b6436b846509be12fc22381770172124404b8d271b3634bc397873b02f9025e36c86d708ca137c08f81fd0b2e06dc26984bf02ee1b24282858b211616fc2a4887101b60774038872f0e661cec3bf80971a361d0469e40b98db21b5c23284df023e07f42cb81b709a612fc0bb86d50db61b2403b81b90e5a1cbc3ea873b0172162c84585bf0eae21c411581dd0b3629ea05cc0b902fa479a05ccd2f086234c205bc6d90dae119425f8177016e02e424c85db09fa4cdc29a847689fb1bcc27e84e88bb7165c364819f0b2113f62cb811f0daa1b6436d86c9036e07f43ab81b9045616342cd90cd03ba29ea05cc17700d200fc22380b71a4e1cbc39d872d0db21b5c23284bf1c46124416582cf09fa36fc6f491590b9634d205bc6d90dae119425f859700d200fc0bb811f0daa1bcc36d91e100a60164274933b017206dc0fe858b0eae176c11584991b4234d471d8207016d08ae610812914fd02e60bb819f19b2126403b872d0e5e1cdc3aa91cd0e761ffc6d88d650456189c16780b91b8e434c6d74db18c56185c31382cf1b623724a118df09b63172c8ee8d3e86230114034803f02ee47c41884d278dae1b6403b80710932124406e8e231c2246a469744fda39a1f5436b86d50c8a185c39f843108fa11ec05d84fd09fe004c1588d271c7a18a46ea4d278db21b5c23284d3249238ca188c6d70daa1b646f9864508ca185c1888df709221cfc03b8dfd0e5a134c6fc43118c2e4784313862b00a601647028dcb1a4e36c4a1180dd062147c608f8597037e08a40228069007e05dc36b86d50db21b6c2b0849718522d345e48c2300ee355c39686451742451c3ea91cd0c2e425413c830307c637dc158862b1b9501168f1804519ea33f42b08ced00d21b5c36a86450c2e)) (q (ReplayFast.packedGroup 6 0x1db665e876d158126864d08a69046e29fa19cc26705a90aee89e82bb0672432a8f7cab7171a322c9e48cc4a34b070498651958d0a06ea8b5cc151bfd44c62ea936ea23b14b42938c56a20f04cc0a18032a1933b4c8ca5099a4964b4a7e5c10b24850abe19482ae8d0f19843434fa98ce64e9a35ac1010d693e1e1d98f8686bf0d7c88e419d833a44c2058c5af01610cce33090c880d701ac1994eab8cda3aaa7a1c1ed245539be0408f429ae703dc8f74b95880242625c9c4f51f95005e03080169717174c6b9437586ea399a5c1c05523492dbe0a7815300ae4d0a5aac061041a1d225a2c5bb22d521b6436910693d7052409b82389207240c118823714e5240e48189ea94bb114c2cd888093ab051487d48138b52152c8d94803900618f45ca8b83257a2d1440983e116aa169497148138e1e2e4c38588130e05200e5aa8a5d16de27545c588030c7a4aec5ca4a5da57a2d145c1823314ba08dc7d44e5f90364fea4eac70f0c7e2e4a409c5cd16f1200e95e8b45170608cc52e823713aa18f45ca859b1cdd1c3e31e8b951706200c5b7859b16f24e9436f811f10922054409870e86830d0433d86a690274af45a28b83045208cca218a5c831f08cc0c74803900627542d7881316f22d8e2e682ab12864ba2409c54d0c7a2e545c1857516aa169495a48038c7a2e545c192bd168a08dc2d486e510922054387c8ef16a9033e2d680cf04d518f63848b8310262d8c31e852516a918f65aa928d10262d8c31e8b6f089a2e0c95e8b4516f2200c2b1849f1002203c72f85e90b9208cc35f8a5c8c7b204c31e928d0b5a2e0c5b18b930a52150471c463d902616b4387863d019d204e36a881325a7450c0044acd8b9a0aa4474816127fd204e5aa864317264af45a28b8314ba08cc94686d50a5a17a4409872722862b32946cb790b2e2e0c384928d16de16645aa45b98da221742dc9178a57f0ecc21252bda4d62de2949c5d125254aee9f992f8a56b111c22e888117152b3689f8acca56708dc2ce85e290fb3a441b983ff10f94ac63398e6aa55b4ddc370529f82ee4a7a955c12527494aa636b9468911f223c30051598e264562953c05918460a92951c12903c93ece33784a908b213aa06ec08100be03747d9465f8ba6170c10e87068b9f170c2df86cd0e0e0f4c32f41cb8b9e072a950c1d11e414a7e2b992648907015c24152918b22042c7fb528d855606ec3c89342a4fb0bb4138443980ae15cc8bf8154819f153498a857500ae11a421c84330b1a164411180cf0e7949ee1b99310a4df0fcc212c42510b934462e68d109cb7093472d48178cc6205a935c5cd10b921ee386887a936b49ac93789b50b36410a936c6770d4649b24dac59d136a49e62cb93aea4ef1734939c555261149be9358aeea4db4f6c383526b8b2e16642d385a520864ebc4dc526984f64d32897d02f0d9a44521ddc3bb0b62457a843c7f924dd40a681490869837306c613844f18a5396e1b1842889e305fc0c08e5a800713c40014187830e44ba844c123024e29b24a6c3ef129a4242785c69b0dfd10963868425084642243804f099e16130c784501d9e724072932c057088611aa930c01d005a054292fcb5324bb2d2c2298b4ca4b7015c8b2525781e602ca921c199242246bc0ba4431891610c2920c1f9009e07da8dec05500a207ea218d2b30861237602f83212379044608888dca46f0f049a3470f8e1e09aa91ac66d1cd548c6976829f21a148b608681d8a457043410981d8a44f1a148574c15982a3a7c62e52258cba0c64287941a899314942648f1891c7199447152238bf640ba03ec1ad00f940ae1df902aa443199c1738318a43714a435251fb828e47ea90bc14726411a0e34190bca41f1a24939520ba0920e4a1d7c45f0af10e461b583af02820e42904c22f25c548062ab84810b2147fe14890aaa3f70a7499051f7805e007c0a751f3824a049c52c51f1a3e204940938a5ea3e32a740918b70a3cf477454a812316d14776092812714ad470e047850d26fd46b65608123172d46a68098fc902f63bd28c5ca01140a166c506515986be108a8a9c5f30bda19128a8c5f91ead44d6330868b2316195a881c54d238943ee2d79314a1a70dc409a9322a1a319c430a50cd8cee432a845c66705ce1972835c07308ae418601985fb05da40ba828c14d1c8a4c82817c4ad2511406e14e814d07253ffe332867300113f9637884e509d63f8e07b80ac9faf19cc8174f738d9e0e8a7a9c10d21a109fe082839904fd1ad619886b506d13cce04480a720a53cc62538665255d1d1602f874485e70c7c1794537807a125429b4075891e01d240bc5ed0c291f7e313915303221a7c322843f0cc618523c8c43303210abe1cc82ae8c6318c4369407786ee4142003c791239a1f7c3968479000e01da21ec43d09091f761028323102d11fe8ef935c885b10b430c87dd2372508a03ac0e900e90bce1798348885b186421684ff08fd3cb638580d921224a4c28386c49e3b1c2c1ff87010d0a398a783cf071e03406c78e85ab0b4a284220cc5a508313bae1c691a700aa0542767c5a30b523202406c6e1101a187a0efceeb03bd38f62bf86d29c0b2fc453b8129169137e67fd91029b97372c6fc8a41024e28e26fcc123024a2b126e5c9b9133604a44d8494d8e1646ba470cf2d1fad1fee3fd8fe3098a) (q (ReplayFast.packedGroup 6 0x4c428a41dd87c2085c1ff801117320774370883f0f720e6c0ad82190b7b17349ff41dd922a0db436d82190be63cfa008c36d00221b7448a86db0432454c79f4011922a0db436d840307fe08640ee870907820e3c008924f0359077648a8c470b7a0cf41a18af70cce0b9c0ee45bd922a0db436d83e1081a1f243e6881b0e4e311c10c8c3b1e7e17b461f86010d56111c28c8529230a30720d6c5550b9a06ec9a485950da61a5c31641a98d2242f2008c00106da0e3c1c6805523a61b6c384924b08fa05dc8cd8131035a150494c8cf71bfe37d4008872d0fa606a46fd84b3170616f49b94915842e2f44621891b122a311248dc3e1042e2f441ff8ba5043227d44fd85cd123527d661b836d1ebe0efc541919b0466220c971491b88fa246c206840f068608bc57a8a8323f64e6a48dc7cb0fa21eec9e2839b0b2e056c9a4491587820db41c6934705922bd41a18dde908714a44a0451580023e22273d24b178d093600082871fce17e479e4219985e093461886610e1639ac60f82190a2a1f2c273833d0d8a146461588431866166c8c085c90dfd210e1268643186114561268c3110861b849d644e7985e0934618821717964b4c206424d842e2f2c12686d50e12139c617834323462bc2273c24d1856085c5e5821909420f8420687cf102a1a843e687270d56305412687091856085c5e582191cee172436a909914fa229c2cb915f185e199473589f5183d093635082191856085c5e58c2f1232245461985150dc22104423884b0f361c9c3e891530e3a2bc41a1913f106a103474f8c150a4614cc1028233065a19943a186590e760b5c89d913305f908660008217179630bc48d86770d321a1434b8c31049a30cc10c83e10806036461784e715e2199c1738359062a19040ee8273185a517c5a744e79e9a0d0c273424d985e1a1461886770a2908669da8c2f0d0a30c434c86771856085c5e5824d0186086410f83db05ce4edc578836912ea0d0c6c9823314f93f0e7e18f4c93eb4acc1e589f4a76f30bc1738af11e9a20c41b68b4f24d21904616424d800230bc34b8699123603649da86f70d0a30c433b8c2b042e2f2c7a589f5046e3cdc578835904994ed66178685186219dc474851518654ece20086990e013cde41a8f371e994eb63218c32a21717e488545158dc2211c3938217179630bc9568f4d067a2bc433382e7012a077413991f5169d093608c809f2475085e000926b275630cc6178c2b10ba17241f98ed30e1a1c0491386770a2a1a6461892ad0dc20cf44248427102a08a410b85e301b216a412689f4a75700041f98ed3078e2772866c2d721994ea634886fea747173447448398bd220e489f539d824e1674952cf750701468e33386f4a0f317342c74441a34617a221bc2e3015641e421b8441254941e6000905300660f4c83c539b80021ae498082e30ab9157e2f986910abe1962827c4570ae93c260008147209d394e7848e52a183122c86053998d563f0e13d8fc2a72f0a7c18d539384e641da9c8c127129d4e3e3358e6aa71b172428c9180a717192490d88938b9219dc449538982be08449d45387a67e00229c2c09306014e0e0a58578a6ff0b2c990537d8ce239aa96fc29125bd48e62ff86dd0c2e1912858c0ab20db19cc18d4ff5a0da0e647fa491787c248e2000c0012162245a9bdc66d274d4dde2f986910c654dd647186cd261140261259008a6e71b442ae937185da0f727a8c0571ea14dbe33382e7261e0f6c36586cf0dea1be438e536d87e63b4c937442587de109272dc3c51cb53d8e7b1840ca6d71b5c750884ca5df4bbc2c8494d929a0fbc857536587fe489a9b1d25f16da11345b0502d8dde10a27a4ccbd10fe32125d5c081010e3d222dbc5b70a1a2eaa683c5911a0e1b44078501da28215e2078cf5701e13cf6369855d8aba156c0194f399e72407479e84c720590a0e1418d3d0c294d86845850f0e394d7e2f6930298732f4c542823318714d7633385fb05ca196291dc2e724754d660bd80dc896f143c25b535783ae157408e45e7811a179a9a9c0c301aa15229a7c5f90bf6441a9a5c00d25d14ad695a91629ff3167c2cd8af280cf019c0258ff8a69315542c7533da3e226b409489d6a67308840ba532d8b764cec4a1858f264b17cc71e531b807203940c28070842b05d410a907ea62f04042a449b5936a2c2a989c08501023db2988c70d286d469e1d691a6a61b1b442a885531fce4b7a985c4530fee3e82010c4e900421392983c0ab0ce6243a981c29521a14bf68e286cd0e993dd63d78f2a969b4bf45a68f7516d54bf64e489d10b3227325a6c5a70b3a2d3297dc11f21f54bbe219913109094bae29486aaa5cf05bc1db83a4a3b7172c8ed91eca5cb153487d85af0162441c2198574a5c31c0c40a92d78b92229a957c691255d085e10b91aea3432dd42cd8b68a32300648c84f2b901e1f2411b8f2b23414b5697e8d869e573cac2f152d387c2489a95ec08906254aee0b8811ca56b4164683521980b2184c90c4285850a0a4c01941bf837a06fc0b58db0a54745fc69e51e7a3ce283c09489cea37f04a42b792a296e74ad48df812502462dca95aca19135e04a44ec51ada1f6047c3ac4a37a35a28da834c5a320d14a365bf8a5b04662d0a430c23302522182921c90317fe2ab41178a26a45728a44f682331359) (ReplayFast.packedGroup 6 0xe6c0b6815b0b2e06b62aa907882db085c0b08bd107c230dc09986d50e12004485c8a830466103c3e78815037e3094430863d02da4b5c73b416d82c230dc1f081330432004494981bf184a085c5e886fd02da2a0c119840f0f9220042b283c1023e3e720b6c46f200500460998219274605b40df8161184a085c5e881330e120f840088803186e218454192a9001105b6099870902da165c8af83cb037e058461289fb0b3a30da0b6c21902664e8c0998709043206ec0b6863b026505b60b0801110061bf433b8401187a06fc61281330e121b5410c869f28be3b6413d86bf15ea450c0b64161843206b409985cd0b2e1c248af88e9236e0f2c2aa82ab0b1e4cec0b0923e835b04cc32182190b9a04cc38486d5043223a48db8959080606b433185ed0aaa1b4c07d837b26760aac2ca85b102e90f0e256902f07a6170a0d6c13311d206b400883e11cee19dc10c870909ce06fc93b864d02da0f0a326ca7b184e308460982330a5211020b6c16d150a29fc5408a790a52114c4a043c396a6497c421416d82524eea099c1bf0266311444182190b9a05b43858133188a06fc61282190dc6210440085630aca047c1e18c3d0cd23464541812910060a6499043c3823e451c6ee82730cd64c8468c8e8b100505b60998c45037e309410b8bd104321b7c42493a5102a047c0b685c9186e229c2f18a830452510a0b6c133188a06fc61293a5023e08640b686d71e2a1554541812910060db49918011078505b66228c3d228a1b7c9d282731082047c990897310063064699812915ea4c7c54141338266165c32685ed0dae08642aa85cd0556193c0b641338c9a18fc099864f8c6e1932099c2190b9a04cc32685ed0dae08642aa82ab02db1b4c99d85c707aa49c2099c64d0bda1b5c0df82190b6a3c542aa85cd0da63a841b9836d057604cc383867727fe193c0d181a505360b5440b833d088e1fa436f816c8fd3210442388010e4e158c3538c26826708642e685550c9a17b433186d7026603ec0d293fc82db30a45438b5902da04a442a46b98e164652326c2190b9a097c10c864d0dde19142f986910abe1c1c1e78f3e8c9f24f42aa93a1081a14841bc86d28c9b4ea4322452180021574877803289cf1afc68c864d0d7106fe10c81bf268208642a781bf0af2148423184e700a641443f482171e2a173412992e90c9e0f346a68d291b2a078c4d0464f9c92193c44f4521800208642a781bf0af24ef436c89f509ce419c29047ad8c161b4a273c7e913f608640df932f0b2e085c61e8a3d10061eb438484e702462a0c0e88eb508e51eb610c81bf265e165c62287ad0dc528f610c854f037e15e4223932f0b2e4c841398607103e211c3719341188927d600082190a9e06fc9de86d913ea17b483391ce93eb08642a793bd037e15e448a84350b9a4ba2421cb511696210c5ab4915800211a488a81d720c11fe620686d28fd306fc0ee82188f5b30f410c854f037e15e4376c447280d148630591ce89cf085c5e889fb186e4a94401422b86f60db40a741bf845616b40df8218881b00043fc422b8456047c10c854f0db2173415492e903aa06fc2cb840d20a2139c290855f0be60ac2290c803278e3112273c5cd27fe493c4ac889f0e160ab4747440d80020aa40ea85cd127a4ba478a93bd0a9e1b640a7836d1fd650449ff8033249e4e5474741bf8002173449e92e9277a153c36c85750556015c21a81be8457000410c854f0db2050c2e685af05520aac97488fd26760de473341978e621fa20b6cb5902da0e02099c1ad00220ffc1f082191e2a17340998b59166629440cb934902b61bb20cbc59725c608cc5a84133843217342aa8f150022100c1ff8133032e165c115811f249e054c9e3859505524ba4622933b07a6157a115c00107fe100c0cb93a10b9a155466a85b505524ba449e83d104361b4c2ca93ff265a0ebc11c41978b9a380c9a4924f265e3c1a099c00104324e842e685551e2a33540d6801107fe0f8410b822b023e0e043d687b50f6e1ebc3dc88050f921034207833d045230e41a181970b5e0aa42ba813302864ba415583d123be06fe73d933a832f047c0df85972692065c0ad839b174906fe9e285651851065e9a4815b032e0e6c0df923b15a508ae10c8f151a9a07740b6822b184e04a4542416d82da30a2115c21903ba353478a81ad07c2139c2cb93c510c608ac3e88273081a467c19e83431506025451e44e78432173478a83ff07c2380c9a4815b09ce166c11544e78dda2e820eec5af265d06b60088219042e2f4c59c81dd122a047c0d68bd51e2a29a409484e70a422f220d6c21700222ce40ee8915023e06b248ac21707021ed4402875917aa474c2cb85650b5a2f220eec011042e2ce45e8821903ba047c3ac8bd5122a17348db491587962b320eec011042e2ce45e981dd042e2f5410c84e70b2e4cbc78644e7842e086478a8a690aaa1b8c9e38841109204a43f788151792085c5e882190db215e45e6844709ce4c249748bc7093e209a273c5c90df6192427341dd8022085c59c81ad8e121b5410b83ff17322f441f082191e2a17349a08a69179204a474687ad0f6a1ee4402839b0aca056c2cb91050359004610c82170db60db423e8915002207745ea870924962f1c36d83c10c820e341c791d3179e0a5c08f85972616093409c8bc89237)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1096386842499d71bc418a48c38dc6230c420833d0ede33ac18d491b877e246c7ce52d785c609c2965c2310bd14afe1198780a47f2e142cd8b70844748fc64942218446088438152b98bae1bfa95acb7f0b362db2959c1d5250e170c368905ea50f07542e2429d853a050499051b7991232c43eb8ab49d9f1b348db8c329c4b0dec9ab4d5d9d9e357233fc395052e0a1c94341cb8396155433f8e24a5572f1c7ee502ba0564a941c9814702224a42952c6d106e23fda1cac38d072a051c5e752879e122f3c1c74ef386de3bca937c1c125b1154e9f58e52851f154c1474ed5843e3b5292fc299205514be22d836f0d59147e2f4852f0a3e45d2729c6d91ca549662d790f0a47f200c9e38129157946561df86db06da45c47ce8287052e04c411c906a8c1f1b5c3079194a463432c9388697096948be8118150a43b045c1d2520f80a201540fe468f917e07f2202c4050d1e42ba905c2992155429e8538c850b52285a8fdc29b051200ca8f4c671272d473e2f785f10d593d262d28f48a38704341ec51b7826e15e28d3cf09234d468e36b85ed2065466e1198f18a32b15b436951418bde4ad2899c53f0a7a0362887c0c701aa09523b3d18d2045041e2d486e310961f44424881510821dbc11b91b30bd2230c20784f301de08441919175243e1d0c0498e4d0ece07ac08381c6a21b0d6c04a480b86163e740e0880a9abb28942cd8a1287db0fb46ae510b8a9a16520e5c5550395441e36c854f0da543f6171831487f70fec1fe80d891fb3d1447e46ad829a1ab2878d0ef0aee15d422b8e76a1df15445788e7708be15ea7a2cf450aed43a62d190d78b3e2722848c54f21211ab609c80328d3b0ffc356469b8d3a1a6c06c50bb8686230a85cc8fb213704dc01950918db2391492c5087826e3b1283cc3ed076625b283ac2531b29131e1ff84c710f90e4614b8390a0d704443695061821a054282ec2310f0141560528468a0a7168c95550498702200a81ec5f30e7940e625986569cf721c473d50358b6a086c2c7503182521d6234ac6930d2a0362543c373043e0f624acc87707550ec64ac83b10b0a2a1a80ec23301263472801d0370dfd3fae91a86d9270d3f9e75190ae8f971c2c3e54e63878a4b2a189caf70625395e7de8700884b396c2124e538a9a33da2e0c5c116dd131e1268e62823b04741d78032869b0d341ac80d8898b1a4438341ed87e61c341258243262a07b442e83db0bce1c021a7c1c9069d0c3e2ea80d886130fcc1878309262207bc1ed44c3898a131c26184c11ef1131e87e84c71ef91f0e72987c30982131c72b44c59efe443c26290fe9f133c2c06c83ef21593c2e2ea8f0a9e7b0dfc1c082731013047c4044f3386da4b7a0c5c18b20e92186256886090134d4440490b09e5b40f4927469f8d3e1c1a4eec3c713b93bce9308392929b0fcc769870d1d2a2e8c4a64ed9878a3a9276ac65103b20dec75140b381ea02ca000c00126e53b16000901c8bcf00042f34d078002341a212c00108493ad60008f3c8abb00042ae4ea580024db2078c00101e13a7e000934e9d1700049b54e8780024b925c1c001170539ee000930c850b00041424e778002441a4eec00113b927ae00089ea9bf70004937435580020d526fac001210d3776000920a9b2700049184d338002470a088c001022108e6000823899ef00047f54c458002483a4a6c0011299310e0008f3288ff000423f4c3f800243a261ec0011e590116000804488f7000423d4c398002415223bc00108ed30ce00092ec909b000442641e180020782616c001206930ae0008ef2869f00041a74c298002435a610c0012219307e00090909833000482948bf800222fa5d3c001174d2f560008e868547000415143ef80020fba5e9c00120612f3e0009048979b000481c4bcb80023f9a5e3c0011d892e860008ed49733000473d48fd800223f211dc00104752d6600093f496a700048f44b4f80024e0259cc00126d12cce000937886a300041a84af780024ae257ac001245d0cee000833a851f000414740d980020362019c00100652bc600091408f971a1417387ca95a70b2436247cb8f961bfa566c27303752a1e1b683ff26892a16119883494ff0db4201905f11d129f622989f094f30db41df934694d30dcc1ff92e694a3103438e4a3d88a629e2323c5cd0792155447483f9280239dc33f90e702b205d432389430b2927d6339917293430704154481188a64cac40788310c92204490d46878b461eea19ac001250a1a14335870b0d8e0d6c91386ff06661a1c3628225066a487229ac0010e16450c1ad853527d21b1c3358685244e1a1c17086c521e21bfa4a0c80315064f2462248758cca21d2430c665255d215600083f5257d210e33980ab06311fa607a81f88f974a1c88583328f7725cc97c46bf812607a235ac6911d4a4aba327c5ed0dae238c357924a8c9b0274274463d85ce3964845459d800207447d184b31da9139e231940f0af111be000906b08be01ca05ac0b527ce013c2bc43c3816a4f9c028881682d70dec0b59356843342ec7f742178002426c35a8d92837f417407a836883770efc8b8416d82da0f4c88a416d8cca12b437e865a82c34c2436683c28267047c9904011843204cc9d1801102c2085c5e881330e121b5410c83e107fe2e9461b90b9150608cc20787cb0f76) (ReplayFast.packedGroup 6 0x1b1261bc447264d30ae39f830321de47123f1c29f053a4c8408f81310fc62e4e2238c2a95c71174993428f88ba3b2c46e828f0af124869ef829f12424c8c8338463179d28ce1df93dc93f70de417189df87ba349c91648c380620d6c142866d21f91f862a78eb9047903363f080cd144e16944fd47e1819a16a42d58c368ec3278c2cd89e68d87435c4e646bf84e6047c01b461f84622b8a30dc22f155d154e2da8ff68a3f31342948c808547052409b8c3282bf00dc3a68149026e1cfc619413394e22b9435f8bdc820f08b45ea8fd681d32dac3dd8b5e819b03344ef80e914ca424c401832720d62ed2074c0cd01d22f145cf89df0dca212c3e886dd0266057c151810682bf1b94420881b178218042238ce3175a11445d24133819a03a45e28b9f13be1b9442587d11e66041e56d8835046e2ef2074c63f019a2e7c4ef86e510961f44420876f10362f040748adb0c060024532822f082a0be45de92c113422ed2074c6a1019a2e7c4ef86e510961f44424881511e623d417880e914ca08bc9048415177a0c8c11788a7020e084428f40e986b6033430d829121622ef45d48a5d001e39ec5d640cd8dbe210442587af0fa21f8446180e9019a057c40185530dbe212c3e888411002490c09985650c3e20d44e090531491187e51981251579154e2a686db0dbe212c3e88849102a490c20783e10c3e20d452485531641187e36d8cb9157a154e453836d0d86172436985450e0d057e2a9861f248620d2066c0e911861f843b083270522057c92180cd0dbe212c3e89321082a103c19e83e1172647a2066c2f1019a19cc36f884b0fa24c8420a840f067a0f8418d8b938616013c830415f8ec20a4407488c30dbe212440a924318ce19c4765892127be116c2318b9302be3772633c7e10ec20c9c49ac6dd0c891d8607486dd079a490c83a461f94664f0455e40e981d20022099ca15161e324c7938c8281d31b7479982a31e66187c46187e105220c9c17880cd052242c41679170819b1b7c42488151f5e03a45168cc11962033463340e98dbe212c3e88849102a1d844238727104a21043dd8a09126a31c4636893718c60d049f9813301d13ebe50a8c9318a203346414f338dba0f3430f86dd1dd716d4701461f9e66153436f88410f5e200c1c0811f0af23b04223861f0dbe210440d86011f69230e7d787e1181a1b7c4248815118526a68c686d291872ffc92185e90a5a2f423f0cfe711863bac4d487e10dbe212c3e886dd2486094c20783e10d860c2c0c4821b0b6a3fd27f3c54d11863bac4d487e10db61b7c42587d12486103c1f0836d1fcd3bae461800893531f84193906b17ed1f8646186df1092205442087af10060e0408f8eeb00121f84902890d13522e4a775c80315ce260c76bc63f18091d9e3b3815097272a0c4d58aad1f162a3a461c1930c371b7c42087af0dba200c1bf82730c72186a3a2c52d15f9119e99e91f1142d0a8e338874105323b5c2da8467059e4ccc151838d08664a92233d0d30ce21d0476b829923d242c40528c2b1e3e119c219902a8c3f153480d8ea108c6116c5d3461b879a3baa209c2ab2676439a0c9c70b26f5057e08f88c281d308dc0c681930bd2178c0af80e909e61d1430f861b07322e4c209506b8b7a086c1544d018e163402826c52d18c10c3e2eb830e9dd70d6c3368eeaa08711342b15035859e42c273dc44719c739ec9c1477999c61de280dc671052a434475d8ee50bde052484d4ff98e1648d2775c315063644f489249a98dba0f3440185530fc2218c9e3909304e6047c01b89a9012634a450f93e7264d3b2e3a6873f239e00da557ca75046e2aba4d4ca0921262a3a490d3eb18564344367901a8efb26a4490877d17f910662d584188c5b44c4316491b86da246a543ced3255517ae2f5914087fb0ff454343b18e120ec2072d3d12735000e07280029757020c5d548dd8aa23b2a13fd2250cb1018e031827e8fbf039c46e45138a261f7a6c9c36b1dd535e61f08d788833165c20c4b9581a62e52218c03d08611f7607587dc88df4ef423744779da611da057c667015d0ace10682b299ef10dc8214c2ba7be364a23dced308f50e567698c2a85470a8c1ca49a994e226a411b8aaa8ef31de452c4b338a4e44fa40ecb65106a2b0a3f0c6e510821ebc2a98da90fc22ad22a9c81d149110de8268ff90b4a2c2a193c32714f20c9c14886db08fa0db499091950aa6485c4218135086e33da2a9c3270522154c77991950eca19cc990836d23fe1b6c36e8fdf206a496c1b6847d0db60544835810d02160c2c8b184030802175459947658ce6028c3b250358aaa173481a82a8a2c716d48b1525b8152015c4875195864e18dc36e801105224c8408f85531e0e1b949d28841103632249fd8c50a2cb05347294f49a74a31ea2a9c32705224c8423e814d06da154a500c451089e28022b8c6d323be15c484e4e678dba3d22304c84b0fa2211c39383430c123d32193c3271bf711f48ca4327864e0ef61de847d1bf50c9e733832692070db436d916524b60a5c99043278dba3c1c2da800904a6369c4818327155a414c6414e678db6153423e836d0e7a399c2fa86ad25f34c841658f9ca5db16942d58326a5d3100c2008b3298430efc5e78c20a5cb4a042ea83eea5bf0fcc72b52d7856e4b5a96cc835148d3086610802d0a29)) (q (ReplayFast.packedGroup 6 0x113c2288c4a928718ac16a419b8b2a066c2c648e191c2250c2458495223d238688d8efd091e44623fdc7fb11c23f52505cffb162616844e24a058d9a1b3c2f785eb07263cb494849fd805e11aa278cf4109e23d724fbcc47183a14a461d49f1a71e11a24eac9fd13e214a44fb49a18da21544356839292873bfc2438f029227199427548f58c520b52246c48d11e91eee4898a290a4e28122b3ce810f76159a4a0c7610021159e2b38e82871f2f3c1c749138a4a14b450547199f8e1c62487c81717aa49c2483d13918ea325c8078cbc91eb44247ca8ef691e7196432d808f0819226e02b922e9127015c235486da142123c851484f87ee30f21a5c0e70696485403847e3a1be43742458ede8fc31f843f14151805e007c0a8480b818a034c12847f78db611f41b68eb48fc73b3476384871d911f863f08495091e42fa3f0d0c1218d1eee24a848b204d1d8643687611f3e3bd2246c7bb1dea123477847bb89223ca21c7c6ad071d1c6638c91008ed3149463a47619ffa121c777454781fe151a38ccef709164422297c6130a5e0e3206fc84f1126037a35fc7f70c010e7643f8e67184d0a766198239979a1cf211ac73f08ba3b3a056c0370e7e11743379067121e01447628303015a031c07b84bd230d05ae2a787e1086a17120a2d35b047230e20a0cbdb08a62f9a090c7610b52168c5f340cd82422e7c09e8a65019a2ef41198145053a08d40b58bad0b361b94420884b10021f440a08adb106a18fc5e2414182820a7a14ec121177a03345e0823513aa2eb42cd829d0dc908d60a284bf02422ef409e8a65173e033440182350b4a2e9211ac7d7175a08cc47988f50dca4b8c424884b102a1f442f488a7082a13cc077821106461d0c39d92fb046905160908b9f027a29945de8233019a2ea435f839d0e322b6c0a28bad0b3608cc96492e31c9a0f840e0830a8e3331c45d6859b0dca212440a8f1917490e76090813d14ca2ef406688030fae0e745d64145828a07745da46bf82422ea45de8bc114ba2eb4066839d8b5e2d8c5da413d827a0022147c59f27910a2e13982fe846b1b94420876f1226172c0f54223949204a4587416b8e7e05141474121824205ac0dd80cc82430334090816b10061b843ac811f10821fbc3d7837f04e60024145876f046a1afc1118e8d190631ec4d0839c844704840b586dd10061b8442087af06fe09cc0668759023e1fbc1458235108e1c9c5568a9b0b36250431f8eb704451afe37088410f5e200c066812102d61d6408f837f04e600243f7828b046a1afc64d8aa50fe20d0c31f8caa8d7f200c3ac811f03ba03321cec7f105f24b02145cae717fe29cc3eb8bed006e2f7c0498bf7264e111c82b8bd084f31144008416b84f205ac370884b0fa221043b780cd05160e7455a8cb10466103c1f083bf10150e76370829d90822b349a6428b8242002213cc0cd0242200c3ac811f0dc221043d7800904f22ad474690fb191109e66d48235964229243eb90fb161d05ae602816b17fe09e411a8bec84f330140b589d50199071e8ea932082d704845738da91005048653c82790dc2212c3e888410ede200c8fa82730eb203341458121038e19cc0b581291906467c3f883e1067a0c6c04880a9258207041ec8ba10d9e1164868416b827a033414588030242071c3ac889b023e47d4139816b154909e6066828b100604f409081c7053a29ca0e3cc2b0b2e1d6435f8862824304f414580cd0fc6200c3dd86e1107e1ee41ce884b0fa221043b791f50eb2010c1398673120e0484094894b1912320c13c919f0fe20f841f2833d0636024405492c103822e8421587190ed2071a483cab515361b8442093f315051f8e8d688028f77200c53991ad053b40c45f6428b94f204f4401828b0dc2212c3e888470e4e21043d7829d0f761f8c7468c8318f6467c2e683e10e0e1c0c33b870b2436324a3f1caad1e662a6a3ddca8f1d1a314214ec28b0dc204f44248815019a338c0088c9b18b62a9411985a51e310a2e14e80cd17fe0a2c6388bed0b361b7c42088010fc50a2e5ff813d14e6200c3eb828b17d90a765ef8c05019a2ffc52e8bed13aa0a2e06688030eb2047c0ee8bf6827b03343dd86e11082212c3d787d1027a241c79e8803053e212440a88411036250c14f9351045202ac0fd829d039a4c84139828b020e14646068603196130362cd85e8928746746068c88920f241c78a8c5a920f03348ce8faf1906241c2cb894319353ebe066919d1f9e3cce2cd89078dc221044008906981b4f8c99049078ac6225e2268010827b047c09e90488f7703348ce8bed0f763034485890703b605dc5ff859b0dbe211c4248727102a3b5c5ef8673112d3b5e294921b0f0219243559127064a081c8e34ddd806e117418182a11d891eee066919d17da19b45ff859b0dbe1eec5ef88978156225a3ddc0cd233a2fb45ff859b0f763b5a0b5c55502d6439c75084a9006602a4230807900b52e4e046808906310a7e14f8673072637743678f228283047c0a08131172615aa6eec29f27be0e4c6ee86cf0eb53ae631b8bea9cf716bc94a46b78cda023404486b7062d338e2d78b629287439c4a182aa8e671ccc1a8901501b131c60a2892083770a640dd4c6d8d9e0dc41b7861508b211840194a7994f203324fdc8a7234a1dea09fc13f20ca27ec73b4c6786aa) (q (ReplayFast.packedGroup 6 0xefc1c3847d00fa0b2c1e081e91de6058c35c864482c72ef40b1874a83d34fac0a681e880fb0b0c16586db08fa0db49908391242e04d4206927d00f90e46165932106da0efc1e0807b13be0bb422481510722047c1cd4449a6420db423e86db14f90e6e62f8ca70ad231fa1c8d09d17790e3632c865b0bf212d214fd1fd0e0501ee03d83bd23fe03340d4829e86e3408c019436f80660444085858e869b12bc34b8656867302bc0279220853f01ec0c986dd0c8a01ec1de91ff019a199c3a082910db62ef42f68339053e3b2c22c846118422f3c9a382cf216248ba19cc07b05220ef48ff80cd0bda199c5de8a810e820e4402b839b071a1b441b7837105762f5434586970892497c19c834d0bae066a19cc291067247a2224c3bd00f647fc0668bbd05220e441cd838d06e21b4433387410a5e17b454086dd0aa50e6e1de807b23fe03342f68bbd0db60e1c2b8439180f60ef48ff80cd0bda199c5de8a810dba28cc490932322fe1b442a9438b8f76275203dc07b241601ec14c83bd0db603341888bbd0bda0e2c22c8461179e45c499082c324fa4084019438b80f60a641de80cd0bda2ef418886db06da45c499082c300ae49f494c816388b61ab2098d13309c901ee03d81631e3a04c21a2d41109d50cfe21f819a864f11342288a8c82ff05fc3c3427d806612cc6fa427791e602342069039006507ae95c8354826301ec1b58131126a40f41934141846e05020f4d3bd178904c603d836b02c604c41c682870db611f48d381e7a2a23bb2098c16300f604c443e8e9103ae364a098c07b0722058c7ce8131038f45c423e836b0db6131a0c6c4470a3246120bfc6cd210505e6976801080f70ef403d4163877a0eb403dc0cd0dba01ea0a3d3f300210496161863280f701ec36d81218e164cfa03dc47d00f60484092867e824301ec0a3932102420a5c143836d08fa0ef436d9151174d04860a39321052e0a1c13983bd06da01ec7af847d0db63e5c09091471f2e35740b183e102f10486090914517e900060e880010da5051e1b686db22a201ec1b6847d028e04d4206838b00660b0c93e4179a2a230620b1ca1d281a326203ed1511e1101ee1b6847d00fa01ec1f083d91f3a043428a81258db60db48a8407d86da01ec1f083d9077e0ef41eb82ed00fa04949bf836d07c20f6410d825307ae0bb40e0847d0db6047c0bc861b02fe058c853417f87c24f14964876303ca063453383991b1e44f455385cd098905e64d68a290ef64b242cb81ad144104961b6807b07c20f641eb82ed00fa0efc09281c706da0f841ec821b07ae0bb40e0847d0db6047c0b1817902fe165c2d485a3035a31da0bfd2c9278a4e943e8817f152e08bc0f2417f8ef608dc41a8a4082f305e42cb81ad1436166c5074179a78a4e943e889b913462a14508412580fa0efc1de877d26fe0db423e86db02c6047c0e08d5d25924f140f287d125b101f61de83bf26fe070410d807d024a0db423e86db02c7454435641258242451496486e504e621049908801023e15944f18be70f8a29b203ec77d17fa29c44f481630b524b240f281e7023e04940488bf51c4a11bc5f4407b877a01f40bf807b0db60db423e81e880f741d403d81790c3505fe03e83bd06da11f436d817f03d3454448d417fa2e23e741b68adb04e605fc1298d6b1b2a06048a2877c82ff451c4f4407d877a0efc03e807b02f2186c97185970b523274154821b035901ee03d922b212905e63a790951e2e05061178a4480f73c5c4de807b133501f61de83bf04a601f40bc817f02c6050453a8ae918022f8411885a901264b240f58d1d023e261c99041418dc2451ca03884904e62054990811f04ee050409093a503d109de1b6847d20a24fac5e241e997ae41745364163980e1df45fe8bdd0b52452c294816282ff2f645fc8bf314de14a411885411b4505e64f689e71366267c4f489db13c21b842948093228e2104423883f280e39f4139827d04ee1dbc3f787270f7211241a2833f26423a1490d839b023e13ec00b81e880fb0ef41df825306da19944d083d904361ad46cb8d6d02fe05e40c08cfb1aa2383c8f5807d009641842b984ec8d6b279425686b50c89268636d8ba50c8a0efc1de836d08fa1b6c34885f326ce1b4c17682cb2642268408f8121274a2f925d2c1610df6492a587c5a5002129de5d28a77046e2ac2470cb0f23262382137c9df04de2f4673089ff24592f16206910694fb4fac0a689a10ff129de4f78ba514ed27fe06982ef1a4d062e749818b14fa27fa220c9c5164a08dc2204b9f93de062c575456988a615a47d047fb8bee4b5a3e1c7fb0f8605ec79c42b788fa3c242f982b695034cec92a8656856f0adc93e44f186da11f42f98291012a1c7417383591a4e1a520c5c4f120c60be40c54a7d9462114450c4a7b973e26ba483c907175244aa51eca7b147a2a024f9c9f314fa27e25e0c21b0b0a08f2493d10f10d50da649384ea820339941b4810109d906c60e8855b09661712024c04903611ffe3ff8ed0977b0a6440b4bb58d5e463a3c2cc3523ca1e125d6c5690c012ea65d48c8d089a11446354ba9889e114462a49f7a27227da5d2c231045e300a5cfca2b046627ba587d1231e0a123c89040c381a6030c1b44adb843649441ec4acd8d2e3f6a541c4ab251129e60078d5c94e732042268c6094cb) (ReplayFast.packedGroup 6 0x48c561439b87e61c343e382cf084d09fe6858e29091e38e20abc0cd0cc617b440b839b0c6e2a0422c81570eb60c4436b83a70eca09fc1b582e100660c3c2ac8595022a1b4a1d8c2e704fd0e9e256902f05ca00cc2ae91970b8906e60dc92828737033440b8157053f02bc029922082af18dc31f8157019a205c188829f08b211845e3429f87360e9c1cd80cd102e45fc33185ed1502055c36884470dba1b944208801053e06fc2a082ab0aa617341c98563002237fc6298525190906fe0df8c7c853f0e6c066881722fe000495186630bda2a049f381570da2111c36e83b10a820aac2a985cd00220e4c2ca8dff1a5235340d0829f03c636521d8c6e5108e1c9c4208801075b158c0088c4916122ccc5f2439b819a055c40b84630622116c5e3415782ae033440b839b075a116423080cd0bda0c4436b86dd073a10dc78683430da64ab42ac867700660bb486543ad8736055c1d3c597019a198c40b85ed0dba2a041ce84371e1a0d0c1558e7d223a00420dfcc5d208630c20abc157019a17b440b83a708c2116418886d70da61564019825b075a12fc2ff82c3058206fc8528f8100ba43920abc0cd102e0e9c1cd844724ee1b9442088010ac631f436b80cd0bda0e6c36e8817074e1b4c223927700021b9442088010ac6212440a845908c20c442ac803302ae16042da83ad058644f416281b5219608a433b83b11e6e2f921d8cb0b11de2bba1d6d27d01990e9e1cd80cd102e111c2f686d70da6155437288411092200440a856318ee31f46248a95257e2f920dfc663102e17b48f581bf09b20b5489e9270871f209c90d849f071d0e6e36b80cd0bda50121c9c1a50b290e3e33b868a86db25641ec436b85ca09fa175d1df04d50ade99d941f0cb50a5e28485070e090a4625380d8850f0bac06c426ba2da4a6a126c55f07a613120f4d1bd1e41079e34c869701b1071e29086f704ed06ee4078831271506b633687328327320c2948c508317486c9e6864882a31984342820882731c341fb90ac824b08cc29685a50bd1044625691150b861b3437b88e2815b2b8c05641018e1a08a420b8fb10bc501f665a8ab90466302203dc0b305ea1b12033c8a70466172448b840e8003000423e8111000218ec1b6847d00021b6c7ef807b00ce01f414887fb1e124c8203ec6db00020db47ef807b00ce01f499082b7001101f623e82cb0cfd01ee15481390db60db42aa86d30b9a000423e821b03ae01f48b2916280cf00041b6813900f64be456d806709e232b2033c36d13be1b6c0008fdf027211f403d83bd03d218dc2f9903d0d220bb4175884d2046226c3698067052e013c28a81251c7a162438383e10cfa3c1c129838f0cca04042768b9f0316146422041399bf6000203ed321052e0a1c23e80010fee17d403e411186d61b6c1d682b9074e3f7c0b8851480030ef436d8193078200043ff867f06da3d5c91b839a8003064c1d886db03260db423e83c122e20a1c7ce829702221b4c09c811f04e648dc321864100020ef48e9870914fe004416482cd1206165c2d8862d249e05442ca9277072617241f081ad17e606ec2f092f5101e4d345f441bb8a321d820d6c7610a3206ec2f0880f1032206c3e8860325ea1df40d68411161906ee3b0851903764d344188c9d227e2c520ddc24d196504e60c983c10c86000413585ad0a9a04e4378904f1df214520d6cc8b25ea32ca0c9c6db08fa0db40c991ff075a06b40f3867e835b064c8558297075a47fc1b683ff1d22071c08983a48327000436d871b037505461b6847d0db605340a8828717960efc0c9415186da1b6c9908ef302a211240d6439386da49dc4ef8665061604340ec906120be1ef402b8707055a13aa0ddc1bb0c890a6605084ea83770db423e80010db60a640dd866f0a5e0e4c8b885b5140a0b3c16186150da6118444d8111216249f40044393853219bc63683928a5f0a6476544c78cd61c2c34292852266319a257c4610c2911262aa929a873717e4004424d97ea2c5c1a187e280030934000836d268e11f433f86db22a200221c7c4650022150478385b5120d0cfe293904c849b00048b8829708fa0a1c1cd855d05323e741b686db071e1b4c2e6824d0ece0cfc2fe424d8b9a0a5c1b6847d0db624f4126438f873600048b88297050e0db423e86db071e0efea0890e6873700048b8828708fa3e7414b811106da4d1c5e889df023e0a6403d86db22a21b4c1c7864b0dea1c241cd4391a2ae1d821c3c5ad23a50a7e2968527151509be918843524e1025e187809683d309bca0281ada4c22f420c9c9ff001245ec0ec814d8ab226a20a5cb1318aa024c54f40c9a87a514a03ed3211c4a2f2a000c07d078201ec0008fd280fb4dfc1df8001019201f40a882cb1de60e1c1e0807b0db606b49bf80c900fa0b2c1d683bf07821d2c86885b5140901f60c98139029a1b6c1c3854d0da601f49ef8c32819303241d6937f00f600041e0870b1f9616f465640c9875a0efc000937f029603220d6c5fd0da61554656414ba49e4844085928b01a6035434f40c9819201ec00083c1077e16d40d68cac81930eb49bf838700020efc1e086db029604e40a6854d0da619140f48c330192493a0f4c5bd04dd058e945829e826b16d47838e7280fb0f04322400185961b6c03e937f070e11f40b19217026a10340004163a6fe)))) (q (q (ReplayFast.packedGroup 6 0x2be21d6ca91147e025419e92ad075a1c92343c11f1516315c0949327189514be09c8a6b17b61f5c007875917ae111c08f932717b113c609c80cd16762d7c5b28a5304661b8442587d1082a20d419e8095158513162e483e10989112609c8179000211246d484f1002204e4370884b0fa2212440a80cd221a2bf451f85a500cd13c609c80cd221a2b72127c8490b4a093a224c0cd16762d7c529842984664b4c84a43f98126146a1afd10d15bd0c4e6d48afa82f33eec00841518b4a3fc209cced902ae04e400081510ec635742cb86e10eb2210408f87af265e1d9c2d48a1c82a300040bc874f07e61b8c4238727278a1edc343870d0f260c4c0a8854a86272a348498a0682f3000438683650dbe21041f992270f5e109c40187670452480c3ac85c928124d2c6514151a58a4baa09cced9027205e436e815702a2191414bc35f052e3aaa0a8ced902a1099e187885c848b0d9443d415182722c3c0a881390b2e1b746d484f11bf1054609c8b0f000227442d58010827309141ab870d02a204e4189824506ae000438286e510821ebc1334313878a396c731842907f23c2c1894267812a11220a8c6dd02ae191412283571f0e00041af8eab227a099c16a8011078a1b9442087af1cbe1124386868502a203dc80142458a5e1e8c1e2870d228a09ec38288ab15f6091458147a380020f14386888110060a0c4668b5d048b21ec3e38e5b06a6091406c81e70b9f174425885ce8f0f4cd4492452f8a5e1e1c3d687a3228a4f2c13d89b68f5b29743d1d14504f61e8c84989b90eb2003c08f8447264e26ea3d1ca410eb2003c08f8447264e290a3c3c52f228a09ec5229093137914be000852f0f0e1e4e36f884710921c9c40a879313961e8c52947938e1a1e4c3d189d7243619241f993cc8f473c948d9479394be3c943244787a4d62dd2297c0010a5d1d9e51293c115551d8e4e985a916fd1d3e5128aab21262dfa3a5c27b1a411d0619291ba8e6736a451f454b8a961e02382c28311011ad683485a90ad11ab687490008d1f281c509844d13f11a3650089f286272d641894687945e2adc9e08b8c8cff00a4461467d8be621d21a6c5f90699180e36c924a8b8317e454145518aa2413a08ec8dd023910961e2842480c73b0434740438086018a0b6c37b238505860b681608b47166c96a45718b824cba2b6c48b1c310cc61988b648a1f143c659411982321c0a14bc70d07e60b7c8758fbf15ee1a3414b87a2815f0b9c057829f0672006c00f93270ada1b3c497930e8adb422c9b084b48a1f2adc3eb8c8a869f0b9c31e83db1056143c1a7456996d61a1c4e843ad87c219dc4154331970a29745b84283889e004213fca6514e5095e2cf844d0255055e31b813d827a08e40ab827f04ae41ec2b4846308b62f3436b82830ada1eb2141d07b0b45095e0ab827f027a095c86885ef0ce23b941ff83df18320294198831a84af055c13f8671047204f436b837307fe25d48ef9299213a029418d81fd01fa4b9c12b427f84fe00240ab427f82ae198c40b85ed150204f440b93650a821b7436b837307fe0a0c94c804d0c063c1c2da827e86630b3c19842838622205c22d8463179a17b41f886330ae1055e09e82830c96072c62d863f050608e409e81cb075a055a325c5cd21ce3924a05889e82af004412985412486368c2938156875b16bc1d641cb8622205c2f68463039518ce15a927c86d70ffc23b887c850718cc09e80010dba192c2cb82830cfe34441db887c8507165c33886d70622205c2f691a30d5a0a0c1b58a811e0e05bc6ab80791a0d192e000864b0cfa19fa356c5ed0b9a15545408bbe8d3f15ac8ee91e71349192e09e80010c9619f6319829f102d18ce33e8633000219fe40192050eb119f63198001027a220c325c64b0b9a500a325cf4916f220dc63d4633827a0ffc00082390c661b7431f85b51e0e150433188170bda2a040a98253078609fc6d38d3b1ac20b1416882d303c640a2319c13d07fe18ca2dbc6570b6e1c1a319c13d0c070edc93d45f5849210a2151c6cd054615e22d1c54d08b6405c1fbc46308b60a721d6c54d201a02c482c845b0ae908e631b8238873b408c14143318c2a0b047b942398472104409e870d07ea0ed419883651f790e3e2a693151e8a47dc80b814e847304f411c83f50e1a108a11cc3b30279072e22d8238838f467477189d0837f1c3473541579d3a32e209ec1bf02ae071c220813c838f055c1f881bf837e00240ab41bf902e0fdc40b81c704de0b5c208863f0dc2111c0ab8001071e1b74370884b0fa2211c393884110021e6c3ac811f037e0eb47868cf7106a4b74114809103f906fe1ce81be838f205c2f6866302ae071c31b8a810b9a46740e541c7902e0c4433181570dae3c7c8bf86f503a23d440e3438f96ea2d741c78b7a8ae3118c22d8bd3006615cc0e68f548ad343441518eba871f211c39388410fde0e3a2b2cb111d1a292a2afc32501d6081c8da45538d0a432a297c8030a430fcc91344f18eb2047c9978b1488fb19c418d44418ce21e4a0abc63f08fa11040ab84f08a2b2d7c2d28b4a89e3326c2d28c2e88fb11f40abd26b02ad11f62208aa50882055c00085411006326c849916b078a287a224c803151e4f04504444182ae1046331879287ef116c23183c18a9a17b41888e8a84ff09fc00843bf936e) (ReplayFast.packedGroup 6 0x5e609c83570b2e05e40c5c1ed262105e609c870d06ae099c37088470e4e429c2ff83f31da646bc9408e950cee088c53c86a508a6064a080c10101d2165c6d485690dba3b646fc410181d21454074870d027204041ab82670af61ad4361410181d21b844238727031a15ec09c833107e60024769928102f219dc90d833481d304e4074818b02721c34074835704ce04041f993111da6086474a82430446316a133c3c50be9040607481390202062e1ab931104861c341f98e95037e0c2442e92810bce176c8a24101831a1b9442088470e4e03a44b9835710922054386813907e64c447318219045204040c58c768447079c4154101990a3c942f140e9831a1b9442080e924d2212440a813902022c149348afd1156197a080c18d0bfe1b9442080e924d2212440a88470e4e04e408081bf0cea0fcc769822307e61124940422384ce2c8a080c6e5108225cc9348849102a211c39384090272076c5888ad5115a22bc1118b0a81d303a40df81010cce200a080c13901d206fc0c686e5109220542ff8675020223341338b5e820304e407481bf031a17fc33a86e510922054423872706a60fcc769856516ea4bac19e810086a704e45c288e704cf04041b1835304cd03a60c686e5109220544238727108204e420486ed05e20d5c19880e90a02233408088028a031fbc4b98649259a4bac90d8781119e14042af444988920042376c18d0dca212440a88470e4e04e419880e92716233432fc3f30012040419e92ad0cee4a02080c3f30e1a3a54988887b0486079c08042238c921e04975921b1dae14049c487408433074410c8fdd04460f6c80486d121b234cc980459d90922054423872710821fbc9668ed68a3f147c60c457b8b2e15a62a68eaf0ae915960e8859d02923d44993422383a2088a19ac56916bd088e1ec837b0e55063609c8365129902ee33281e7017504e600081390446033419a818d0dda1b848fa82730a5e159432f86e1109220543ac8129023e36a4007844715c22c242bd8597002223c458a465f908e1c9c32f45658272088c066818d23ea09cc29786e110821ebc3ac811f1b520cd42ff88c10aca2c6c399c8dd0a9e4c9c1d789148ddb1b846d491f51082211c139881b0e4e14bc5258a4325e20a1a0c6c223066a04e4066818d24ee2dec370884b0fa2451c139852f167e2b1c41a823316e91a1e1bd82848cbf1bb4143c4ad0cca461403990850a3203dc352867726ea197c32d85d1050d063611183350dc2211c3938139019a293c52b8a5f085228e489f818d001d14be33282e7244202a405185c101122f1c1ca8d2725d2079c253865a866b04e411180cd0a5e0cd4090464ba44213c40548bc68a5f04e411180cd0e16180c29744c78e161a149138ba325721004263452f8272088c06681610dba00442978cf70c7b1b9442093f31611058634288e30d9a0584913452f9b52003c2288b688a3f0bb41ca4223800204e41118673037e088c297851f07e61c343ac8e63240914be11188030a3f1c341f981188447088c28f852f1b521d6408f800f186e2c62297c1390e1a180a28fc13904461b64401850f8cca45ca111c1390a3e36a411183f31da636a436e850f02f237e2287c6e51082206c30084470a1e290c9e48b088447088c3ac451f900604e400784470a1e09e45b4450f87e63b4c3868b8b10ba4614039924b0ba203dc365802501b111c633b90bc885312b4845863d0d9a0582212c02f03b107764ab911082f31c34566842482734754071c00101c6055c0bc8b6102722a3463087d7189a192c62c413981c6055c0bc813917ba2a3463090b7019a1f5c62682330eb2047c057850f15fd04ce385831281c700040bc815701c604cc2148759023e11c40918ca303ba28b2238c17902ae2ad2214c8030267038c21480af026605e40ab84710a5e147c58f90b7137e1d6408f81dd162d14be238817902ae04e43be82330eb2047c0ee8c988a3f024c744811f0246143e3f6840f106a0f849138a2f03ba3292238c17902ae04e4523875908e2047c3be81dd154511c63f69095106a0f849138ab6885304cc07181790272055c94680af159642543f683e1106a489c5c640e381c605e40ab8327a36e200a071c0e302ae04e40bc813308520c9c3ac850f0252147c73e833d06860254586432796fe4a3495a854b1719038e0ab817915562a642cd86e31082038c1938a3c885311c48188429190111c65bf92b50dca212442588150fa2019a099c0010272055c0bc8c0508e202bc0ab8179027214bc5a184710d0e15bc09981c105522fd2343c5af023e4cbc5fa452f82ae04e40bc8b4314e227a485b8bfc88e3000409c815702f22d0c538903117d10efe15c85fc862719849cf417980021a1c0bc87330626003c3ac8447023e4c9c62d4313862605e43998da906e61a1c057852f0eb20efc1ff84708e6704e40bc868706262cec5298b5f04660ffc3f68803015e489c40e4471a07a02c49148b0108e20a9c4064687800205e43438803151e31443eb8c628d0f05e4189813906e60ffc96792270a5e1a1c59d8b5b16be2b0c5b2859b046642ea343cda90eb204a457c452f8e66294a278d2cf1ad20252224c67727a50eb659e8da915bd0c4e0bc8449000213c409c8da9019a14bc3ac811f001e111c34383ad0fae1fc419e874f264e0254189474f812a)) (q (ReplayFast.packedGroup 6 0x2e44596828100f632443d1804518160a0455d8ca90ade0e0466387af0f9202d41198cb6816b0a0455d804518161d4c41a8c6f02c2332203dcb2d05022aec0228c0b016a0cf41a18cc91952331c342870b02c21984362807b04be31bc65b8723203902d61b0828115762cb463780931952153c05a8d25059e34a21b0c04518160a0455d8ca9198e12b42a785c5196e07040eb823308de105404883608503177449a8009195206c40e8891b165a245c65f871d199209ec26d83e10aca2a1c14091bd1ea236e249accc7195224960e8936e922f331c492891718dd24960008b910e3a33241f88b2d008a302c65b852912421ecc3e68835045232a4862838092431c9c89f471d8e161c7424e8cbe8e3b1c2c66386610dea000466386850d8e0ccc38e87191fb2334226dc37d008a302c5968fd909b50b1e14a8842808b0fcc02282c722b20b2c8868cc68f0f0b7c18b4045808a0fcc1638cc707871c3408c404587e60b1c02282df07b60744654404587e60b1c4c7870d008a1c340e483db05ce395a022c045018e088c72b427d83ae09f2163c2c70a42331a163cb2d0f0e2aec664892118de00045c88925197e32dc29483c3058e32a2492c78715762cb465b8cc9124231bc04985290a8224949f38d36925f048c1188e88924b24842a08cc9196e31bc2948b2d0f0e2aec0498925130e34da492c817198d24861e186d90a1e331a1e1c5dd198e248465f86d70f0e1e8c1be8abb165a198c2f6892518de0f0c049839d1a2524863c3837d1fb224846378cc7124b49dc6544921897e1e8c1408ebe8f0f331c3c38411197d1e1e4908b2d00022e4448d8fd905021e1a490ccc719520fcc2b2491b998e245e0888ca88bbb00045c84479906a2b2a009cb41170a0d0c56440078002200a002c4ff0c32001c0058013000a177423c490786222152481c37320ca2152467c8e3119d071e36e81c691e71b5ca1a41c7838e1d5a478c3ff1d223a3c34e81cd11c6233c17682e30011238e23088171e35233e3378c331e46306214fc6710bda0fc41738817076240bc14f45b3879616ca461ce4b1eda123c7b848c185420a3401948ad8de213b230dcaaf0462186c60048ab86ca0332453c089011e13a238cc63f0e320f4c8de85468e970b2c4a04719a44e00222dcc7190021151e13080010549099e38683f304ce0462163c5b907e61c3404982f103b6217405a85d10e9634dc2a382c691374c3c367908a911f153422d84631d150c0e0558fb30a9e377418190b882371b5c21485ed05ce1d6c2e08bc7261e349c08d86d2874f4d7c22c83a690fb006c4fe44b5a82212d243dd01f10d521d67d58ea902f63fca439cf7b1c9e122c7bc484f9ef6393c2478f7e8e8b1d14292852716451d163a28b04907f2b947cc8b1e906f0d5c14a90b0827b00dc09e4827a3ae27122a5c59b0a950e9e36b85ed0eb60e9a406c6d51019207690e86d2901b1c248a1456986ee15a23ffc2cd0c291fee89984e88b6f19dc2db87f78bda238a3edc2c108391f1630582a284b30a9488882588f7b44cc7f047bb88b211845e647b98b2e27ea3d6cabf025232523d1cc9102522aea3c9cb13025229323c0c973101e3e2a1b4c3690a81192622886488ed3293409189c48ecf0ddc5d74763a3ee237225dd41109751d3e59289c50462293222bc5f3090212ac22b84448e83114431e46ed8d1a385a361c45116b51ad62d094588d2b12ac3d5467f86e64b3a012c3730bea00941ff8e568ceb09ec7e2465f80a23f8a324ce430c0d18f6008888f1b0d18ce4fb8cbd0ed2311a2fac37307fe4b3a2edc67f0065071e0e385a91db915ee1b9863286eb1b642a7857b12920dd473b457b8db2153c1d78373028915b635d84e88ad3156495d455f811a022418b451585a20b34858402b803200ac235908486271c2c3428313244e1bfc1129132883b0ffc20e4501811a4af20e7c01b039e04bc790418b8316140429f853d06ca0334385927f244e1b2c97445098cca115c25584e48a030d9406681eb0315112623588931f2107ae38583130d0a2e8c94281ea8613029c3ed42e585ca210a0c5c00103150b86255803283170d940c580cd03520c220c6cf5108d5062e170818b031a04e42cb93150022397408f85ab0b4a111c0e38f0f13790b861b286dd031606341e680cd0cca04e42ff800f1c06111c768864510e640f4957814909562f1a0c5c3650dba06340c583cd1dd506361b280cd02720634055923b059248820c6c139233a06341b280cd24ee0b846d491a085c32c242cd8b14831b04e48ce8365019a199409c86dd0bfe3be40c680ab0c8a1a4443c92af26ba04b417084a700c604bc09d8032831b00441b280cd24ee1b9442093f30c7a36a45b441118cca04448a4818c822307440884365800203a21a9c54f06a5025e2a6809686a71744846434f8cca129c28484e4866b05247c8424995e21fe2074c13904921b64074870d21310cc636c871b0c89092609c80e907360924753824b04861c34198866b06ca307c4278700866304e41cd82491d4e1c3412582431f120c262ff893485231c3497286fe84cf0d3c91d4219825a4d9c176803283db1a540bc419382763e420c6c4ad1fdd062e36e8df91b521ab20bcc66526ce195c86c8290820315b471340e9831a03a408081390e1a0d5c133859702f2062c36e90692315) (q (ReplayFast.packedGroup 6 0x34fa01ac7e70e7605942e58d308043371c6de8dbb09fe2472002c6c90b8a0f4c0eb85bf1fde4a1c36c86db014647ac6d880210a7a14fc7f18d7300d62d4c2f3801f006a001412a911704a1001638b80051b5636646c58d9b085a3632002c6a10e2e00e403a8de31be233cc6e48de509160614002407580ea382467f8e2d1c4237441028185010e13ec3ef407581d6027403a8ced086236f204eccfd1c3e384c7038dcf030a13fc04382050fbd01d607580751c6a10c4687407580ca10b427f8dd31b9a021c16340399ac6354c6a38d55085a3522010c6c91fde1b6436d85c503ae36c405191eb07a6023433586a1097e008427280c501b603d4079809d0d8a1e4408382ed006610ac01c8075032e017c98d8d4b1ab2353c6ad8d55091e0c8c04384ef040a487a0cbcd0519e633e46818cff010e13bc03282c680eb1cb439a87d30e3e128c6f387291c1500e66a18ce91b3e36846cd803900ea065c25141078db2308c17740a38cd6142c08392b30e1612747d486b706b60b8c18d831501460b7c2f391330d890b8e083866b0e161bd424e8fa90d6e4acc28582e305be0c143fd42e386b61b2c35b866b062e0f5c051833b0d8a14f497441078a1619ac2dd84a5065e0b8c08386f485c71b2c1ad905f07b20f7459c80a30a7e0b8a083c35b065e12a4047866b050a0c6c67580a9020d0cbe28584a9094a16ec047866b005a006c1bd847720be0f7459c835105be028c18d87bd0e16006c24e832e8a17142c49e93d10b7e1b242ad856d0152176a2b6d2b30cd613a42b6878722650b8e335831706363f841718c3e8a1710a4000800c89fb01140b5432b852a0a7a130cb7b100603a628584fd02ae09cc0748b6511ce48fc1468acf065649c416b82610d2a15747f7861a8d2b2b3c27e850b02ae09cc5b2805500a24c7430dc6df14be21040498e708657142c27e8157053612cc473850b0bda1b5c150cbc71e7d0a362f6908b051a0a8419584b30065177602281608a172e145c6880301d22dc452e8b6524ee2dea074c50b01d2038c13985dd228e2e322eec50b01d2038c14a801101d2297c2858b65159e024c0718987170a14942c9c5411a6d03a62c980e9171a1b6400486630dea2dec2a793010df615922dbc5ed1c91164e0748b8d0a1605aa074c59301d22e142858b65233a275c2d486e5109220545ab8e9b0b9250022c9c50b16ca2e145a3919d13ae16a43728849102a3e2c00845158f820faa285cb7b09fb49dc40144db84664b8c37283e125c22122237c46f13ad05360ba8115029912f6027810d03e2053a237c4bd080a11bc4338313100512f632184bc88df190c23784bd93b2062c31f89d288df1acc19e870b0c860ed438089d113b2271c1f08ee302cd04c620290af0cd6101c09843698052023400c808f054a199c32e43618062007c152432f93e2265a17dc27328bd08e611c800116d60cbc3208c80847300045b58c8704722c2c641832f190239d414f423985f62f9c48182fb17ce251411c89dd190d08e617d8be70e1a00045b58c8306ca47d464082730dae492c11c42fb86d2321c0008b6b08de32141a1836105f636a464043618cee4ab217dc361190e102406690cb05ae31dc3fb815704e60bea237c00116d60cbc31f8c8086d30da43218c8486d30da41648001059e19046d98ce716d50da61a18ddf0dd637bc1e582e514210d861b08369190a0d0c1dc87db1bbd0da63218361990e0dcc64183ff0002489c5b58c851b520d0c64086d70bda198c3698c770b6e4ab2197cc8318ee264458585f5065e321c4928138865f199c181c6d50e121bd2172c1770b2e3c1c31d80110b4e16842098c7685bb1c349df42c78e521f743d242818002053a123d325267509065088233134506ce36a8709213106ae7c9816482d70a540ab416182220022097c61b245502d664b8c11172e2b044178cbc80f705ec0dc4045858e01149a8929d021a022c36b807b118211643d583d5282101ee0229351253a043403d808b016a3c6c61990d108b2041e1718032816b01140e8929c80f701ec2f6875b06222304172803280f7116434a404587e201143cb807b052a02ac0fd884305c60734083407b80f606540d58247015619c402284e9045a1164453812f1182210c3cb810705ba34cc12090b116a6142c2c9816a808b190405a8515008902d614a9034808b01ec31f84fd02c2091c05586710366011485882c106d21eec8d84045906e033403d863f09fa05841208177015612fc17881b3108642c4197882d058218dc0228c2d016a3bec0dc8f82816b3b0c0dc80b4836702ac30988c120e24c1a0b0c4590bde4c0a05acf7b0c323d8203dc63f106e13f480f807b101a02d425e830302c23c1c2da822d0c2642c40b5c2cf1c05058641b887a816b02ac3388031005e007c22c81071dce0da203dcfd701fe15247eb4045808a302c1408abb00f602d46488cb700022e443d18cc71d1a20bc3da833d0eea48ec0488856816b32a40008b9100f601146058281157602d40b08597265e4d0c08f8cb70ade1dec0e0936f02d505860b0807b0db2340466480b518de0a040228c0b00022e4455d932f023e32dc2b7877b046614a40e08da71c721c8c11e416180f61b646808cc9016a31bc1408abb008a302c6208527196e15041198dff1b4606cc12940b580f610a4663407b8002) (ReplayFast.packedGroup 6 0x3f2c97740cb805a009c878887c818f031c06586970521115e0e685c12496103433283950df21962218c52d27e64fc21e6c001079910b60a88010880f169c2d0823887f7167c44041618a9e3e8c98081d102c210d479d936f1ea9058698f816082ff0c440bf43e38a9a115a1d8c5fb0af50e9e2d38f8a872703fc81b437184c22e5a1b6c6931e610d461c985b4826b05dc09a432f8b3e410a14fc66707610a3e139811f0c6e04f20e3c11f254105ae14782388263071c5bf8131053e004e0098131865e190c5c2401380262e1c1a882390dc2210440d813116be3e840b58b7e82632e1c370884110360cbc5c280130cda23641b6804501562dfc1ad831b031609cc098436d96822e1c1978b8511b21b8442587d106da1f645bf436d827210141a0880286a30cbc5c28ff900250d069138d69062504c62028605088e200c3429227062604c420384a706a10cbe5a88013038e2dfc1978b5f1006004c2148b74865f149c22793fb21e6208440d86770fea20c440186ab0cce0b9c19e865b2476127c04884ca838f0cbc5af81c70c822e1a197c01311b2200c174c0450235071e00984bf02d50096384802480272d4400981c727622e1a009c32f05d22e1418e80131682071c5c38fb9068215343208b7f260a1802197c1c7170e0cbc035434180d6071c5c385ad065f08e4197864116fd0cbe2288bad16ea3c548f9431d96a2071c5c383c70e22200c3208b7f063a01ac197859727aa08e42288601104220145ba856b23e643dc323432f838e457c5c3431d838e0f245c3431790da3ac2174c1c70c862e1a0e3c803038e0ba45bf8ac90dba0c5c5c2829f0dc2003c8a38b410026111c13986091cfa2dd407186f10a32460a18bc1c705d22dfc9b2813885d3200c0e38a5915922dd493b8b5f02ae261c04982cb1a510b7e3708841108e1e6c39382c7a27643347a641c785be2e140e388030bda154c38c82c7102e01d4223812b0471071e5bf800f038e062c1418b5e85bf076c16f8b811592235446b86e1108e212c39387d10e1e0ba45bf80eb16820d047a68f17227e20d433c83e1045208140768b75288647240e88fdd0aca043c0bb872a85d31c3c2f686d716ea04440ab88d916ea06c40e881e922fa46f41b842df8c720b7c5bf82e906ca2d040c58b5f166a2b2430b88d511ae2e140098f171cfa4ab41f183e50a3a14ac34042e990060ae4348937707fe0dcc919889e85c7024445642df90060b74331887905ae2b2431a82df04e6055c4308b7485bb1a4416e42df970a2d0489d8e690dc10b26348812c858f165c36e815725fa1d5a14fc0eb170d09f6332918301ee01ca0e3c69d16e906ee84c86c702f106ae32882b082ff0a3414f40b598221db40008caf19962e5c2148415016a1f249c980ae82cb3e3c3da88051bb1041e36b864481471c341ab9436813b079c528408d82462ac203ac74d02ad01ae05189d300d623cc046406b811a11bc4e380c513b205fc4e9806b0dbe01d442587d1013a1de420a409d811a11bc4e380c513b205fc4e9806b00ea041c38789cd0dbe21044008867013a0d0c40b89b1074e0592083c0c513b205fc4e98637011a11bc06289d902fe274c03a876308ba272433789c72102200c40b809d05920b3416587e2818b028c32089d2811b02344e980a382fe27640628106811b023431f89d6811b023432089d8811b02340514165888e1a7a062c17f13b205940bf89d90e12271c36a81bb22be0b2c4e480c51396200c0d589cd27e6426429787c90ef220d44d841bb82fe27642d681bb0b2e27440bf89d90e121b544e688112132272a0ddc9c913a2094c4e387790b2e1a84296870f1072368c4e789b1085215020d5c80302fe2764384860282ff200c4e786dd02fe49dc4e5419780e6153c99384bd222905fe4ec8fbb139103169fd881b106203144eb89cf0d72200a062c527227e03144d841659392041c0b289cb27f6466440d8597037627420b2d0f71005041e32189d681d7240c1b240c5818a12fc4ec8fbb02d6274a062c527100619044e9844f27f6208440d87f510621aac268833d012248ea051c157052a272c4ce8157130e26c404989cb13a214a43508592811b272405188470e4e0232051c1c70dbd02364e5852702ae1aac04e808d138d02761a18295136102360ed88650812071c4e8859d0dbd01d603586df108e1c9c03a867710061fdc4e74075808a26c47a688f3138d01ae2cb91030d5900e61f783fb019900861b9836c801b28348bb89ae8017013c0289320800b1c2c0518161000a19ac9d380a3001a12b4010864f0a8e0d84722800a801b19ac0518005274e18fc1b0800d00722d1437a86cb22f500e6051863f000a19ac9d383611cd6002e335800b132e1392006c66b274e00348a485be801719ac4cb865f09d5001631f80050042002a01ac6f50d960f5a010c66b095a05fc89792230cb609f40ea8689188a44cc326400ba1ce19ac9d3800d0b760aa2002c005095a19ac0058979094a023405186f50d9639841ec905f05d244cc37e8c66801716ec37a86db0019001633586f5011a19ac25f86c9250e16fc00284e909d614f429f913300d62d4c2f3831d0d4218e48aa80211b5e37c46f38dc91bca09740d5800a804300846e98d231ba236b40b287390b950086010803523b634ba01ac25d006a1e243d3800b23da))))) (q (q (q (ReplayFast.packedGroup 6 0x205409d826104be4a142e485d30ba2178428c8355026504ee78b913f106a0f842948229046e2334a21806b036204ec28f413f82de1b9442387270002053436e8a57001e451c2238273100604fc071416f961e058a0b6c3ed06c9058e0008da9026105360ed81391b52451c13980e3000204c43f686dd100649dc401936512060dc45428b3e827f0014143837081cb015c48a40cf95262f8c1198c64819318e499d40bf819221d204dc6d9200a026a04bc09b0cce06fc04d82e70352199c013854d0db2025c30192770a5e1704090916d1c7e0e5415b8ef924b22e9c37d80e52215025e04d80bf1ff2025c0d483f10c8902fe04d81a9012e009c2a686d9015e02fc2d780cf0f9604fc8a986d2827f1b642a6916d01361b3c1bd8389211630fc2bc40e585ce21dc98783db06f64ce2067c5af178216f205fc6d90a9a026c057916d017e0aa447e90e6817f026c173854d0aee15d44ef826f1ca21b3c21a908a813700b404bc70925624aa4067402d804e00b4066926b004e00b4066870d2562025c0718295004e00b44558ca2812f009c01680cd0136009c01680cd0e1a4df47fc92b1037e0c3498888ab233a24243728849102a004406682290496090c04b89711e3224ca04bc8ab12121b9442387270022033438686d9052219dc34d814d012e07842e490b519660cfc352409b8e1a4df47fc83570a024c44125824305221a6c322402d9fa600b204bc0d7012d00b601693bd1959010e14a847c805b010c2d7802d21e22d8c656402d8b5e0074016803106f24c5409f8e530825010e021801b003202fc38692b10812009c2a682f11d4a21741f981630b9a175c2ea928105260d5c5ca80d903b20a5c98880db013603e42a0863325be185c0088f450b2e160c072805711c2159c15986290fc10396314816f207e3fb481d904b04ba0aba021c0bf0e1a4ac420480270a9a0bc436c80e506ae4c4442e83f307263efc4058251239603cc39085cd09724a0406d8737028a05b48bc8ba117560dec115842b02ea45cc86183070c664b7c314804302df05c40b78fc11dd23ddc926900a82df0c8c0b787bf068d05c67e890191f0a4934781416f84160fa2021d03f1fda3e9481d8043209505b60ec83d5005e18841944145872a10941ed40e59d4a02fe0138253079a0d8c6ca40b1819a32b2013c02705961b642a685f506e60a7401380b105d61cf41c3826b087e0b343229263128102c60138293004e02c415c82cb0ecd02c6058867306e61b6472988a70abe1aec77c40b18a9a0dcc36c935b004e45b4054829d08d215e408f816d170645bc05f8543050221c42418ed081530dcc05480b10a9a1b643188f2e8153403405885110db210f2013c0271cf602a2013c02701520a744ab91911d0d009e05485af02de15343398e7b0aee117c01340a9828a0dcc2a686d90c4202a43788172815305141b9854d0db24d6c072829d070e17d45c980a906320c5407a81ad02e241542bc41ad86e61cf4312854d0db23d1c1d7823b059e1d9a0b8c0e3256e142a054cb93028a0dcc39e862501ca05c472980a907fe0b3c1d140a981ca0e1c2fa831b00a60294054932701c632b20b8c1710ad20f4c1d5414586e6039414e83870bea1914336835b062a153436c873d272a3fa42fe40e5828a03942a683730db21bc4310817387fe1c020b6c3ff02d9051614e80e5070e19b432240e5853a0dcc2fa854d0db21cf40a280e504d20efa072c14501ca05cc1b9873d0bea0a742fe854d0db2188a0b9c0e506e61cf40a2829d070e17dc2428ba30c890396072837307561b6488586fb0de905161b9873d01ca1b6421f910b0dea051437d83aa828b1b641b980e50e7a10fc8859411000247dc1fe81451f463d4c748414585820c6a013cb9306e615342b985910b1e10cc82c854d0db21cf40a289eb004d03965c9829d06e6153436c817101ca015c8ef846900664e544218001098503962a6836b0aea05242c281ad01ca05ca0d6c22d0f5642c428186c1262d05ce1b581490a9a15d42c3858502e605c45c9829d070e0dcc2fa854d0db2051473584bb0c8a1af4357835b0a2e33ac86c81ac86d705cc1b5922d1d210dae0b883730a9a1b649a185850b7e50441b5814f08f60e84947436b8db20dcc2a685bf282208f4883829d0bea007402785fd06320c6c1e982cf12d90a761b986710e7a17bc1b58295172613440b8829d07ee013c167847c87ef0a543388b9309a205c41fb8f468a174c9c65644d186e60dac16183ff07550dae2a6829506d6118c2bc804f0fb611f21b5c3730e7a19c414a8b930bde17c43e2836a870f0ee41c344c3804e053a241c08f01120d5c1d98501098609cc49993f711990b8604782e0876f1a44322438f86fe04c21bbc2c307550dbe5b98fa686c729dc53d4027804e15640b883770002054c36c857321da188c1c74027876e0d8c0b88767005e006c016802721da0dbc28890ce86c700bc24186d70c1640ca187c70d06c63a52063c0c703c20a4434c830e899749ac63f44bd8ed22b42254c6511e8a23dc2bb43ef87de0f62252c093125d128e2d3852d25950e66232846b00a641b2194c02d0036463442640cb819644da157c329041a0e643c582ae893b0b2c40b44778a9a4a420a0c141133626cc11989bc8283050430f8a3a848309044f1446fa3a61c2498a854d1cf2) (ReplayFast.packedGroup 6 0x204042800305a6392a09ec0390cca01fc0418087010a136482290412512436ca0985f3081a41bc15b81cd022643548f5900700063b6a095c6d10702047c46e83af178d046e01a884b0fa21ebc01c807f05ce046c2e089530c95046e01c87af02b2046c492895301c5046e01a80eb10961f443d7803920ee09cc27886d10d9e0e0414f8e4681d700e4075811b025624ac214893f025703ac08d876f0072020c0408085027a04ac00088d325b60b9c44680ab27d20b3c7b4413d81061dbc01c8081125a000446592db124a222a095c4290071046e08d813d025606a40418081006a1e6c04292dd04e600043d7876f053605b4465892d25b60e140e3888a82db0a2414d808300721dbc03f80810c7e258c47284ad0aba4b6c7f7889c8257046c3cd80350102021445792dd02d9046e3cd8081010a04ac08d812b02b204ec0d4c8a9035a020c458876f0072020496d8111110d04f63b78159010602040ab8001027a090a0b6c63f12a104f604080350f36021496e803902b2055c31f927712c504ae3cd80350102021445c893125ba2574002898481d71fbc3cd803902b200d40438081010a12fc075812b027a055c45c92dd05fa2614266833d0a3204ca09ec7af0f3609cc104800106fe228a095c4bf027a09cc095413d807205640ab80e3124a2572095c4bf0f5e00041bf803900fe236c14688d281d70564075816e823722bc28d81a881d71fbc0e7803902b206a46d485f5115d00e611d88410fde00e40758937010e0204491844f099d03ae4bb8159006a102406680390002200c6d488bd023622643eb80ea8237056401c8035228e09cc3f688090eb103ae013894a8073260411d88410fde1e6c3b780350102021401c92dd117a25dc96192cd1132011449b40398c7e264a01ac23b0236210401a812b027a05b400080390db2106c97b40398ede03ac01c41cf810e020499440eb81d6056201cc71302b201fc04180870102021446d8947000a4b6c44a81d108364bdc68b8d1903c21b2c6c18d7b0a1a06c47ee842100720c143ae416d82b205b44ae413d82b203ac4c2412b800221043d7876f0c7e0564041808111ca0e0408f837f132609cc31b8157027a254496d89630222227201ac11b02b2073c1b2812b08821c3417884e313020fcc17380348413020404282fe825705641b288410f5e1e6c04080850256260445e800110060e0417f811f04e6055c10480371295082604189610ede020440192db0bba2262095c15906ca04ac10488b88487228c45792db110e1774458420990821fbc10488a9259a22da104c6d70a1d04ae0958001041104ae0ac836510821e6c040808505fe09cc09582430f36021404082ff04e605641b287ef02ae24c4966896e848721043cd808501020bfc139815906ca1ebc3b7807f0106090c1c08111023e225496d8733128d090e2568665108e1c9c04180870bda18543fb84610cee1a9428c84e91b0a504c1cd412b82b2257433185ed00ea185449f84471232167c095420982b20d94420879b0102021446d828b108e1c9c0ac81571192234c3fb86770d4a14b418e41cf823601fc42a411b8412046c1b981cf114a056403f8081010a36a448286d7047621043cd82ff04e6055c48585ed102e0ec423080f084771b840ac41cf823617d4485411b8412056406680830102021408d88a508aa24142f684750ee21e7417f827302ae01d447f92db11121774480411b82b2033403f81cf120a0fc408d817f1201073e0ac80cd027224944804159800205620d6c0011145056620d830302b106a600088d082b3056448881ad133206a44508081010a08ec46292dd0f421dd40e7423b932a259c0d68999010e020411d87730fe610a449d92c712f908ee0ac8911035222840e7d2c312f906b64b381a911420564488897d258600140d689890cd2265449d87730fe61e7c0d488a1010e0204042817f0bda231417f886f12f506b60d488a102b224444be92c3000a24ec3b987f3010e0204267844f125106a60d48967035206b434e88f8835b06a40d681a9039e23140d48995035224944b3422d8a6a1f2a0e7c2f1001206a40e7811112cd073e0d4896706fa106c178800902b206a41cb807f0106021c04281d11b0a35f46bf84b10ca6436417683cd117e073c9208276845743d483e840b21c106a636a80010e1206a2105d30f05ce0dec1ed84030139082600088c682b349ac0ac896683c3074403f8083010e0204042871325ee34643658d7b1b06345c28683ef096e03d407b8208835b000447541598002106c0ac41a988361bd20b9c16f012e05cc09d81a91f762bca0d4c42d02e704ec09c816f031605cc0d485c908e62bea0d4c13b031622ac0b98aed15fa05bc2d286d9230204843a24173812e05be0c5816f0472305c1fd801082df00442d1818b115604ec2168173035209cc8fa816e8353443457c4173827610b40c58c13247216940c586e3108e1c9c57c88ab189e1a0c629852d08e21a920b8c001167905be0008b5a827736a409d414d8d4a3f342f0413f8cca139427680a705c104ee0b786e51082211c393879b01d6000436e800f088e200c09d8b3f0e0a2d740c593651d1e0dc416b913f0c124b7428c82e2827700040b788030dca2104075927702762cec72f80108277058c0b786e5108e1c9c09f8001100649dc42587d11092)) (q (ReplayFast.packedGroup 6 0x9cc40b8adf0dc2211c39382f905660ade2968238856717b43328a810d4a19dc34590cb266e134c89e8f650c323e32157cbc90dc2210440d8bd727f62fa400081571cea2cf2150c63717d22f2431d8bf1053f062c7dd8bd6853b190c5f88001167a47d4139829d05e20d7c5f6429d8c7e0a743218bf0853b00041d68be8846308c478a8be48463000411893af000216c4118c9e3047229b459e8177211208c473f4297895e055a14ace7501c50a4636b82e726c2422c17481c509690a3636884e08517169411c40ed840a13d407681eb87d607663e082468297052c78a8c7e8297132c11c8bf1153e08cc64a814b081e1f3c40a81d9192e1c2c34286ff0b92179428c81ea83b3132c5f8840f0f9a1c9c11c834318fe49dc9758c548297132c5f88239153e08cc17883e1244e325c41a87c918fe1dbc3cd927718aa052c7268d7925b900e6386885d1d5a0fcc9358009172a175c0ec891f00710a0636b839c84ef07bc39140b78d8e1b5c05b400380062d5213ac0030fb9070e00181c284e3000c7cd426b80065052134c0030e8d099e0018742848f000c3a44243800645d211dc003108905060a0813b0ef908d677090108457497422786c2843f190c062421d8c822dda109c641143907ee06286411949031606281fb193907ce2d081f283f703140e98c7d03c31d0400840c583d2074c38480c5047207847a58a0e83c300440f08709080e3cac08c934d18f60cf40fd40c58022084c21880c508a21c249c88f4b1435084e062801108a2084c9c887411435084e0f4833d03a60784008927908a2192431e8c9b03f709cc04a40c583d2074c3848f4b0002031400885a103c200044068b5d0f0204c20f0c00103c207ec5638343002211447dc860083f700440f0845103f60824410880527621ad44dd42098022114430041fb8022114484b41e180022da40f08b0883d3074c0f4801100024eac5f28b3f15c211444c641e983d22fe41e4800116f646642cb801103a631f422881f3144107a60e981e9275600445f281fb079627942d0880d17b220445f941fb80222f9422891d30c02208440285b10d6a27920f4c01100022da459f80df026107861a192691f861f247b141cf8b5a073a0e9c5ad23a60ee40e7c63b08dd071e7df9310835b28749ce8c788353024c42c416d98f240c45514163961204ec63c41599932058c58a414596f62c6c6d48ca4827b47d45bd4137901e20c42f282290d520cf4988406f87e601bc1e1411d80060d0c6d4895b23ea1c943ac86e1255a39f413a832d07ca047c420884b09ea1e6c3e88835045203b43a4879905b64b7404881e303fa2a8a08dc991163904662968f128227055c471823500e9043e377842724a503ae3138644810f1f941564085873e045490640838ba22d3a040c237047101fe2d0801080ef357c67081831a8100e60ec801b0289003651a803913de00342088a30801b00e44f7800100d617fc386807707e60464413844b0ee21e74006860316e64fda006c0010bfe209c4e2803913de0fcc4d7806b141a00341fc938505ae0cf41ed926f262101de01c89ef0bfe0004035888500de209ca2f406f87e61c3413382e70e0620ac04f83db043e079a01cca23146a01bc5188001081217b403b807f06e60f3478a803880ff01bc51886d71e7d01de0378a310cc617b436b8001110a153c27382a120ce06c48fb406f800201ac2ff806f141a01dc50c8453129e047c5b98409000228d434e81d1124a0f3441381e91eaa427a03bcf1500de2834515840906c601dc2cb801121ce113c24f84c880ef26bc0378a2b000201ac51a932f0ae212a408f8b6f0ade215c087930f001901be93b8a348073054c129836306dd00de5b38a6101262b42001c1590006217a01ad02303f5000e11d8001006e000c3cd80350102021445192dd11ca228c0ac813b0c7e236a01bc09701d5000e3d7895300de000c08d815901d61e6c040808502ae038c01b803900fe4c9c0e881b1029204dc5e39371006501be001811b02b21fbc3cd808701020214223939302ae01bc28d84cf115101be3f780870102133c49840038f5e254c001404f8cca129c1a78656800703ac01c811b0006117c40b804f095a1e6c0408085006d013e22f80390f3602040428913009e4c9c01bc95d0a3622c2001c07f0f5e03ac09580390db2000c018802f0491000e08d80eb0f5e1e6c01c807f0702047c01b80030d9a2bc417683b1007200d40ac8081010a062c45c92dd06662612001c0eb0f5e00d40ac8381023e00dc03f812b02361dbc01c84090dba15dc2bc800305da00cc03b84d900de020c08e81a50ad20f32041c07f00720bb401984d9022601be01a8083010e411ca0983d3039a01bc115407780fe00e43d7812b010e020403b8f7d0caa1cf203bc07f00720bb401987af006a05641c0811f0aee04ac36c84090dba04f408e8bab034a195403b83cc827b01fc01c82ed00661ebc095876f02270f4c0e6811306ee00d40ac818b112a4b0c4b7400381d61ebc1c0811f0af201fc08d86d9007204f4737845700721b640408087010a3dbc3d780350702047c2bb857900fe04ac1238037122a45347378f690006103401981d904e2087410982bf1ed63d3c2058f66800702140408e6f10ee3cd49898f71006a10240e980031e9e095407c88c30021000e04280811ed2) (q (ReplayFast.packedGroup 6 0x64027824b0cca012c03c86dd1df2013402c86370069016600c804b00f2013c125805905920634164836d0be6199477c8063013a07b42a48403188613b204ec0a11dce07e2047c66503ce194c14c406386f24dc202cc04d009e092c36e8079009600643328ef9006b044433291530c8a1b5c30a924511c6116428f86f90d16086426c8034809b0064027824b0cca012c03c808f000245f48de82a5009a0164017834d08b221ac09f40598032012c8be804f00f2023c00091bd054a092c2f686d70cca3be4426404d8bda1b5c3328ef903f207dc0509023017615240198459027d0066025804f00f2023c06a824b0002018c139801922fa016436b85ed0536022c04e802f009a2f54137868b05ae004433b828b05b61b9442088470f361c9c9e98bd910c644ec561404d809e092c02c85ed0dae027c03c8001011e018c00c8663013a15041a6804b22fa0a6c045804d04e61b7414f86370596004414587610dca1fac99d8841108e21242da858701f61ebc3938815117e06d408f83830262098411a814c813f155c04ec04f0496000404780630032012c8be80590dae17b414d884c811706c45e38eb480c7055c02ccf150265012e04e804b00b20a6c0ab405980960744099404d81ae4ecc34c90d90de20e32025c09d03a2013c03c808f0496035436e805911c6012c008809f009a4364200808a809b007c2248057009a029c8ad864506da018c43583cd0b6a250c246409f84961b741db404b83a2092c02c88e3014e072406a86dd00b63e440c9804b079a02941db809e814b0f4c33e8644813f092c33284eb0e0e1c04377808b0caa0ac42be85890b71022e72c936680b3029c33281c901160164184920f09d63b9c61481e721b2100472c8178813b07240e6808b009e01e436e824b081a027410c869103ce0284083809e813b0274027824b0116073420681d100f204cc36b91fb0a820044052829f059605641ea839124e1056602791510495029636b91df07aa09ba04ec1d1009e092c04e80a50267013c0b7801118f2095c62c40a5809e01e4125809d0116073420686dd076e086204fc665039a022c22b82ed07aa0914019409d8116073420686d70cc6055c30a845708b20bb41e98c18811f092c044c2e70cce022418c923b06b20a4c04e889b011e082a04ec2e70cce022418c829324760d64045809c8113022404f80a5041602760e681c90139020e145801080f31c2c027824b0d0a1bfc9138225250a1c5403c81d125260364041813315ea03dc0fc408381061fa203cc04f049601e438a870b0d0a1bfc9138225250a056493f83130376028436380fd06660f4c0fc415981aa05bc125863f0e161a1437f85c9244e0f8415986e1109220540ac859b0bc21464099833d02ce2fd203cc9250459013e15b9365009e1a7415b85f502c60adc1ff85f50d3a013c3708849102a211c393800102b20514008859b057d016e0f78f4300b601e4894404f856e3a3c86c804f02ae0af4165841c809f198c2f686d71d1e0bb474881cd06e625d41ef83ff000223c423f804f01b20284773824520e6064c28f42db90c60982145c59f05150b1e9f98239057f14b40a642b794d20ada15cceb700210ade78080010dc22104400869d18f62de46ec8a1e85671b84420881b18f200449fd8c48855f29047a68a9c805304e40008b76803300a400c831105490ab643480e2849703540664137a3ea2b14163837081f31ebc400856310de0dfa063c06f0f8d021604b803880df4eac06a83f300de1c349688cac80df0b7475283c701aa0f1400684170e4208a43868001018e489c94092d10e0603e412580f301fe19dc2e4806f010a0ab462f80d5055e04dc56084a516610abe55887d5164904de2948fb7026d0ab61b882b30261021606a8001082e1c3496887032502003451b8b73097a1b642a68ed51d460f6c3678085055a023415782b396ce00dc2948d36855f047c091899115262ae444787c2811b023409841c78dae1b4c75e8559006503560e388f301a90a1e08281c281ab071c14381568177035405d429f8cc61ffa14ec6631d2d071e14e836524d6328c0e383f31da60c3c063429d8dc2211c39383b50cee0fd4935870d076621544af8423067a1a9c4b24251932e0e62122d1df0689071e1229079053a3b641b28909048a0044386829f1d4a0b3c1f981c7084e1c0412886910eca00e214fc0010c721b94424881510821ebc1b28273071e218c1308a5b094601aa14ec0e3050f0b2c75242458dba191412283b306ca49ac2908ca2848b1b741228644846316942cc8c7e82e307048df400f853a2fbc0078bd704622fc437088470e4e05c414f8beb0472486c33b90bd17d9003e00782af17d1003e14e823117e22fbc37088470e4e003c2238be5050e2fb20b8c29f17d618ec1578be915be2fc46d48170855f3ae414fc2af17d20a7c1598001167a19dc1578be917da39d40ab87f717c90a462f68290848f03bc279824685670adc1598bf0856f0abc3208be885670a745f786e1108e1c9c35282b717910abe0008b3d05420abc5f88da915be17d45f642af80022cf414e8617054200944c88ade8543062c1188bf0853f19045f8418b853e062c5f4429f853e2f220c5c18b065603320c5c171053a2f245f7818b056e39f20c5c0cd055e062c5f4829d17922fbc1508beb23ea) (ReplayFast.packedGroup 6 0x4400a8177035e23d402f848b1bed017e05d805f1bca04fc708405f8176017c6f08d911be2359c27f832d0475017e02f90a90e5a04fc7038d991c3e13fc13a413f8dae1b6436d846510fa137c69e81db21521cbc39d803b0f1e34ac1008d1a826f02ec6f28e091b36214c697411180821b5436c85b5008201a407880bb034a23d4377870081c3010403480f101761b5c36c8daf1b6a0c8c00880e11b76122c6db846509a6137c6de8d1f09ee04446b2801502ee068406e82051b15044605d8daf06461b5c36d820d26b2037494f8d4681c302ec6d780e70daa1b643158dad0b0e359411f81770b69010608880f10022045c66d801101e202ec36b86d9026633cc67c8cff064601942448cfd08ca134c26f84bf1a06337c27b804101c20be44288205042233a49248d0c8267004405d86d70daa1b643798497092238446f2846509be12fc18d8d2f05f206e40bb8a0a822f33b46dd84911b85044666d806900221b5c36c8481007e333c4498cd7092e333206bc3e704cd011e06b8cfd008e33b2083c03f199d03f60bb80bb035e06946708d4b1a92353c3ca8d4081e30b2c66a40eb8dae1b5407540d7807a00ec6db40d181fa095205dc2cf19a902960528010814f37f4052c48f1bed028611a8130813f47d41478758804707f40fb94430122073496e830105ae09cc01188ce813b1d3422e829b0512421c8fd409980f2284c008809915323c5463c409984720074646800116da018c3218c8a80f300746468709266200742d88c8c80c74f04a1c84a280bb012c02e801100c61144000880303e61d041e48a2680c7004422880011006007465d8abf0f5a1e0c2b588070f6e3a3202ec04b000201740a99207003a32541e38d4c80bb00741e48c9480970004401804b001e007464a8709047201749038a1507021ebc1728f2a80bb00749d88c94809f11443b5404b80961ecc40f82088097000440181e11d1a2ab200ec01d009e017200ec01d00322a6c00e824b0dc2212c3e880d50002003c11c8233081e0f8420a8849102a211c412804b00c6324c647837324da1874153870f216e48a450a406381aa0074370884b0fa2003c11c8233081e0f8438592d118f5017600e801900020c9c00e86e11092205400c80d50c7e017411c800f19262a6c1198c25110623ba02ec63f003a006402e8abd003a18fc000801900ba1c3c9e589ab003a29a4125405d803a0004031903100ba04c2031c00104c221fc9e4405d8fae1c3a00ec00100ba1b842fa8841003a04ec03181471589018e04c801d027601749b285f500f21f5c0318b108133007409d805d0bea006452081e11489007602e86e110961f4442387270bea4d941cb86dd01aa006400e804b0002027404f8ab3155629c44488ab7148e02647a68eb3106a14cc291867b040a07aa04ec09d06e1027e03c87d7001e322c5428b0c80f340c411c405d80320074000805d00f1020e09c91f514b5017604184c700b90276946847916850266538913f148d020e00080d5003a006409c86dd01c6020c38586850cc21bfc56987852719020e09c86dd052a2db41b88b61251a152a03cc139026208e48188aaa80c7018c008405d8dba00740258644803b00741b983ff00ba1b8442088010dba01e4914841d1e0e158c223849c80f31b5c2f6866300f2007418882b501e101762f6866300f2007418886d70032017413980e30c2a1eec22c86d307fe0ec40198117103a0b0c04c405d81aa003c00e86e1108e1c9c420879b0dba18fc00085f5026d007604182ed21961a5c34c86770032035431f831106f20a449388ea104b600c400e86dd0cc617b436b85ff1e7e46ac25f82891dca144c0e38447229a506c16082c505860bdc37084371082211c00888010e4e0c5c427856300ba08e40c587f1055d020e04192710c7e198c18885ed0dae012c99d8079109a00bc2e08435013e243a041c0830dae0c442f68663009618fc03c884d005e0aec00c809d095610ec5ea80e3013f150414f874a813b000400c85ed0cc60a0404e82ad08b221a440b409d8d1619dc000863f0dba04c41b886df108e1c9c90d82e70bda1b5c000801f22a2155c1ea83cf247a2d7422c8fe5102e111414e829f0e060b2c2c5858301a101e614d829680cf08cc02cd2e3098a480a025c63700320044145804b0dc2212440a806700f22ad406a800100320a2c36e816b0fae003c11984db0bd21c2c02c407981aa00040988a5b16861c3c26d870b04c1019e025824b00220a2c06a804f0472003c031806709b61c2c6494067803218e454e404f8dc2051c420404b8022012c3708841009e4fcc09d86e110961f4442488150d22177c145801901aa08e4007815100c601e4202834100ce2a2203cc5f51621018e3708849102a211c393884105160ffc163404f8dc2212c3e88849102a0044145801901aa1b740008079009e04c49468a5b00c62d0a03cc0d50516006436e80010472003c54c823300c7019c2f480598a5a47ba027c04b00321a442ef801105164e94094804f0bea291a027c01901aa29c455586e110961f4442387271082200436e828b00023adc19791ef151a013620283408097013400c813900220a2c025404d8002035400c813900220a2c098928d16da2d0c97184c52165012e37288410f5e0dfc13980e310c205b201ac0e304e600048fa88028033)))) (q (q (ReplayFast.packedGroup 6 0x7c26f805308da1b14682846b0172478c02f8ced1a0613bc05d8cf3002a00ec350802b006233c417986fd0e3e000c67c4031806200ec19b868505dd00ae00a803b0d4202ec37982f10eca0c5412181ff0bcd007e00b86d70db2119425f80bb19e600ec3508cdf003e343c19291db23c633b200fccdf0dae1b6423284bf017633cc01d86a10de61ac42748435132e094467691db06420c7c677805719e1005e00a80bb0dae1b640158017005e37b470c84651a6a10cc2c584bf1a72224c4cb8d771abe007c6e1402f8b06005200bc02b002a02ec00b85831bd9005e015803b019200540158011092a011c01d802f0b06162c6bb86b11c820c9425f803d0d421b6436d8e31085e005c204805120b20d2c0bb817b088601da028c03b0d42185c3a84017802a00ac0088495008e00ec01785830d62390471884fb085e111c37984eb01ce162c6bb8325007a380416582c31b86375c11d825d1b4a005c39181ef1b11011e00a85831c6d00be0088495002a172436b86d50db2011a015c011002a172436b86d50db200ac0178495008f2ea48c0827e805f004436b86d908ca018400a803b01761b540178de31c220e4c3588d990b6a387c2c28177064a13fc6b781c31be604140d78d528057004400a803b0d4202ec25f802b00c2011c24a848b1c4637943588e2d0b0a0c946b880511b76476c69784d51c4237dc27d80410476366a028c48b059637da023c01100c21b6400a803b01761b540178de31c22039c35885b51c3e16140bb832509fe35bc1ae8d811ade02ec6f1803b0d62387c1928177097e00543508051008e36dc1a5823b23b610246cc82771a5901466b780bb1bc600ec3588e1f064a05dc073853f002a141c35086d90db601b4696805100e20bc405583490eee1ea46a98731021101c60288fe3282607c446f406d8176378c70f83250d96037410692e91c0d00ae25f80bb0dae1b5436c86db00da389c6f2802b09be16d4697817703720bc417c92a71b7500ae05d8de501ce1b6436b86f30056005401d86ef0daa1b1471185b50b0a05dc6b8807109d23884277807b1ba208fc1388e0904060cec0798d9a80f70b0c6fb40718db2388c01d80bb0dde1bcc3628011002a1b5c21a846d014a224c4cb8d2f22d235540388d9b02060cec0f1813680db1b64008848f00f6005436a85b50b0a01a46ba8011091e02ec01d86ef0de61b1400a80bb00da05dc06d8dd5047e1bf4706407b9c6e01a601d86b10a7e005428386cb0dde4ba438040618182040200ac03b002a1ac43d8401f85f201ea00ac06119ea02dc0308d09003e33940d2801480c3007c05b803b01761bbc37986c50daa1b64364806100d2029c008849501ae1e442da858c814f005471b4069817600ec37786f30d8a007c03080b7014e38dc2c381a500d1029e00880bb00761bbc37986c5003e018405b86c9092a035c3c8858d034a029a06bce190b0e00ba030cd7505b200443c884951add00be7088e15091e33f200fc03b0c72056c35082d926760384017801f041e38ec68685371c6500be01d86a1017637a467985371bcd007e37980bb007618e40ad82d926761bbc36280e1032210ac00f802f002201840758d051a1a340c05c84c101ae017e190805f19dd035e27980d681d71b6436d84951c7638bc27c80db1baa09c40bb817b02aa356a070c0bb00761bbc37986c502b60b640c8801f005e1e4470a8cfd1bc63874279820f01c209c46e782c31be5038636c86db02ee05ec0aa8d52816f1b242cb80b702b6163a05cc0bb01c102de05d80b9016e038603680ef19e502e601d8d05017200fc6ad40b98dde02ec37986c50daa1b6436480111e0e06dc3c8819a816f1b5436c80b71a1a339407087fd0efe02e401f8ce11e0e02ec0cc8195205902e636c85d904721b6c0098ce519ea02e40cf819919d233841038129030d03862ec84f300761a8436b86d90a7614e424c8493097e1e3205cc6d50db23c1a05bc499002100ee0088ccd0076336407080b70dae1b6424a848f0172373c6e884651a6a48643c884bf1a4636b46ed83250d46476a05cc48f092a02e41658df30db248646fb40b981c20c8424c8495016e00ec05d86d70daa1b6416a8645017201c46db8dc3086634d43c885830b0e224c68f8dc71b8a35946a384f5041e4d6205cc6170642123c24c8495017601b405c878923f247348dc873b0e5a484c0758f111c32189c2c38e1f0b0635bc27a826b1c3903ae0bb86d70db21b6c232887d24ca12fc2e580eb1aaa34bc713817b08da35c4710858523fa13bc71582691c1103ae0bb86d90db61b5c9328d351a2634e42c3817b1a29038605d8cd281b70b0c6fe40b785863352038c17d1b7d01a6053801080af194c0c4403b999a03c401d806919b601c48f08057020d01c6008803b19b6125c66b40698022045c0998cda807700ec2e486ef0dfe03c405d86d70daa1b64364864501d60d4447a403b8076337437e858319aa1b5416180b6807700ec666405f858633d2020c6d50db2459a01dc0e1008201a430b80f10222017c07f86d50db215042da8135097e06d416180fd007615248ae810e807700ec05d80db01ee01c4396872f0eaa473439d813f1bc247646b3413f8172172c69140ff81fe49242a4810f8a0a0b6202fc6d50db2458408f80bb0d96017c3158943075603f4087405f8176) (ReplayFast.packedGroup 6 0x8e00c821f0046073c008802f0472286c2d08164805f006410f802f00562872017c0190e124e743208098804700ac64c80190e12008c58b8097077606b2015c6410031008e00c87090772457c2cb8641004207ec1a18011193204641dd8a1c8043190c00cc02b0c7e00bc00c8bb326ca328a00cc021003e00ac00c8ff90002008c0188ae11b522cfa018c021003e00ac00c8ff90c7e000401d801100421b84420881b27f6212c3e8802f003e00ac00c8ff91b5222cc56b8b19009a2bea017c00300560084011839702420332015c03f005601040178b19004236a4651402f806200ac017802100460334370884b0fa221043cd8bf716323acc89d837326a900be010802f003d01060158006806332ac015c021000200ac01881450bea00c40158ca502e60082018c02100560004018803b007f007c02080208063000c010803f1b52004400f80190062008c02088b302e61b841b983b11d2221044ba81cd1cbe092457d845f00b60cd2020c097003100fe015800116ee008c5fa8021003e022458b811d00822eca018c273006209cc010802b00021b8442393f916ed00ae0008023004200ac0238b3e806347d4010402f84e6044c00e402b8042007c27e80010032044c139802b05be47d4563402b803e008408982730279008e06a80218042007c0448cac804300045be80210236329a010c021003e0fc465640218042008c037839a80472c7431f8caf17f60d0c0108c5f0022149c64f854122d60b3c6f54021805600bc0018011003e1c6c6578021193e14b43868bfb00021bc40158b7d12d20d0c9cc8ca708ba0a8c75b885b1076185441883e1045209cc3cd87af09ae008a015cc7f0022007c64f802b008a00c2015c011193e31fc01580318e82329a015c01f001217b40088001193e08c40158caf00421c345fd8b1d06863ffc2968c7f16fa1aac07c88308057000c38d40218006426400fc01f0c860082012c21f17e900860128021193d009600f863f0042329c012802b005f025c58e402b804200044c88b7c804b00045be8aa9007e31fa010c02f003e005c31f801f8042009400f80c50041009601080250002031410e4025804a00840178011018a07ec0318031046600ac3d78e8d042616cc3208078806307a4027402b8f92203c20783e1002207ec474852d27b50086015802f004202c2015c02f00020094010802b176e32bc1308031002900ae017800100562cfc5fd8b9b17e61f5c00a809f054100ae008802b176201445dc40538a5a169497f402b802200bc029802b002a329c64f82330a5a20ec19e8343163a0bec04a405380022df409880518dc208cc296824e805700440238c9f005614b419587cd12422c72023c09f003900ae64f8233065620d458e4025804200bc5378a6315422a9c0128aa9019a005423a883306560ae45214025818a00aa010c047004207ec6574021808e00840148c9e8043011c02880110a5a0ffc0298233004232b433f89391639008600180110a5a0ffc1b9821f094223a42e485e510321f4441a80571d220f5c01080250c5e06aa02bc641162d014e554821f005501460178bfb043e013e3208bf4808f0074013801107fe00743708849102a00bc000804717f2327455381450b4a08cc8cd85e30bd232ac62e85c90a32016444f9187010e3a3a023c0110dc2212440a802f008e2b8458a81251485011e00886e110922054423872700822fcc2d282be80830044370884b0fa2211c3938397227e3d3441a8eb31d6e13d4298832d040a0fac4aa81d880772b1c09d8b76805f240c06a802f0082329c0008b7d0236026c01d80d5005e01046538c7f0022037c64f4041805e035402088f318bd010606a802f08822c74554800116fa12fc0498c9f125e003401ec3c5018d00ee017803b007a32bc09c8ca4807f0044118804e807b03540178521195900ee01780d50c7e32ba018c09f206231f2017c3c9043e00a4109821f0002087410f8011005619040318643194900ae3208aa28053087c00fc6411931005e00e801707fe42bc72480970a8a3a3a00bc0cd002e131c071401784e6005409c800123ea2cda00ac397027200545388017001e00048188b42802f1b8442087af002e00045a140178eb24f0408f90fb13d1005636e80150c2e0074198801d012e038c1398397019a000400b808301c609cc000839702721b848fa884115962d8401480e90f360d0c9c2401781c600041b0898704e6005430b839702720334330870b0d0a0b2c569801103ba4a5c8fa82cd14b62b2c5b0809310e500561cb8139019a00548fa875904e6047c071801712fe00743998ca0802f0e5c06691f504e6038c37088410f5e007433292750be604ac39e4015872e000409c8a5b171203340988b0f00cd000e66a82d30006004466684910b2e005401d80bb0dde1bcc364801f0b22005c3628791036d005e00185970db21b54364801500223334248801f0b2200fc36b87850db61d5c783849700d20e4c93381bd01ee3c3c00b8cf6803f00fc36c86d51e0e162c6aa81991bed005e05d86f3211d000e00b8cf5002e342400a86d90daa00bc67f8011000633f42438d050b0a339401d86b11a1e13fc05d8cf3064a16d40bb8041035e33a41438ce08007005c68480150006161467240038dae1b6423280171a1200bc67f8065017633cc01d86ef0de6)) (q (ReplayFast.packedGroup 6 0x1ae4002406180b609ec0304007800e0d9a001c0070005021e003814a8107001c0464037800e00da03ec00709790036003800c80f7001c0674079800e0d8a03bc007016901d6003874e80e7001c74c4071800e1da2037c0070f2501b6003863280d7001c7024069800e23b2031c00718a901860038b0680b7001c5b34053800e2f8a025c00718e9010e0038a928073001c5584035800e2b02016c0071499009e0038b48804b001c598401d800e2c9200bc00715d500560038ad08027001c5304009800e2a7a002c007000a303c01c8007000a303c38692a9000e000c0028c0f0012021402e4005800e32ec0038009157e00044018013192a3a343da87750f5a10241198017165e1d4c6398cad000a005200bc0070002200c0048abf0026102402580030f5a325474687b50eea215c048882f067a010a009c007197600b400380011006002455f8b2f0026001c5978009157e08cc00084090c7e32b46658015106a047c3e780ad265e20540298c728027001c001827b130632b43d987b50a9e207c3ba88150c0e111c9939343023e1ee2004cfd3000f001c31f8063000e035400b40078012004c00e85b70012018c00e8025220602b42cb811f278e001a012c0630069004e009801c801301a403580d50012006402d8027180a01ac034805b00120094660402780d601a4004801900b6009c593405b803a4ef400980630002016c1d88e86804b00740098011001200944b5806080d7018c0718069804e007400090910031019e2e6801880cb12cc00c40638032007434e8012804f00740098027003901861cb86e1108e212c39387d11e9a44fc41a8eb3065a03b202fc1d507b500ee84582e70075016693980188013007404b8008805716fc00c400981aa0022005c23d0031002600481730dc217fc09d8059280e451c223827300321a7400c814104a6038c039918504fa3f8c736800b264e372c6a2400982e61b8442587d1109220541cb85ff0276016400481411492270457388bb1642103c20a85a910264bcc19182110055016e3b1854f032e0394399405980b21b84420881b00b64f8c071405b8032007402c81390bfe1b749de8169000a0dd43224059a33a0072015c515048d00a6015860e800700a40068001171e014455c81230006302411780578ade07940e0803d85520062014c03d233a00a466140538b2e466c00840298052331435c80188053000c03e8ab9007a32d40148c6b0d4214a42a080971656368c04992571a6d00f665a800300022e3c6048c8d007a014455c81290ade215c0488cc324760cf4417403d80ae00045c78129005231ac65a800318122cac2b781a88053262c65a8019007a153c1a980530b2e4d0c2a88f4501960aac014848480a7004478a8ab9000630240028cc50a5a063c1a18097165500f664680031e2a01f455c8001171e05c415440038006014c01e80588007000c03780a280b30034635870d00022e3c1f9806f084e0cf41ab8b2b00ae4f0404987b31caa1e7c0e082fd05ae0fcc1ed405780a22ae2029c70d008a00e2028cf150031000e00189f4809f000c5da404d80061fe2023c0030b010116001924a8083000c84c403f800638f201dc003038900c600191428053000c5cc4023800645ca010c0030de900564018ccb165e20a460740138052004c0008015002216ac023806a8027004c0108541004609cc000886301420b2c6ff40138052004c0118001002a092c001876308ba1cfc2f6829b051247ec8118ec48053008c00a86131cf5004e8ce80d50006005401886630bda0c44014802304e6008400086dd00220f342a086131e8e10643728149059a210442388490ec21fac3d78727102a15fc71e8263051a022c1b880130142455c07d814c80630004018870f1cea008a018c6dd004200041b8809f002900a600a80210496117439f82a3013a142409685c126a6023a011c24b002a17b403a801c804318fc00ac17301aa004400e800100422e745a1801517fa169401140218042035400e80111776025c56c802517861c2c7f58016804b16941d440218042035400a801d002200a404b919d163e2ca441f80528043035400a801d233a007406a801500022424010806b00474f1c08f8f4702c20062010c0d50dba242437183cd05e2007400a80cd0022153401288fb0046008498a847724a2493c8e0858b0fca43e40619024804300842c2825f0c89009601280298e163faa012c8470e4e00946308b331965009642587d1109220541d38f2718d1008e3328023250a3be2011c0030a9a23ec011873d22a217ec5d340238a9a23ec01086650d9e008c8858a8126763d1c48986570cba07c48e883cf044e023a011c0030a9a23ec33286f5178e1bdc09640218cca49d41f18bc72079007e214817e803300643208023003e009400c401f803e12fc00c91990b2e00442d680290a4a00842a080310bfe113c232849a806300648cc85ad003e0044018844d0c8231e2018c021003246642d6801f097e0f1c018402980520062018c64108ca007c25f80110a8243fc29285271939007e01080030076007c00c87112132312462b8541182a0f241e383bd16ba280c0938019233200447e4843921fe1144018403b82ba0062018c64118b100ae22d84631799008e0118001006200ac5bb4031843e0062011c02327620062017c5a70021) (q (ReplayFast.packedGroup 6 0x5401d802f0b0a161c0058009000a004c0ba811510fa25042a0804700b24632009c035004a088401d4009807600d40d1821b000200740129421001600dc0fa8009002637fc00881df007d004e9a9914f0036004a01fc0350b2e0004098823902ca269a01dc005005a00d402f80670066165499d862d007e0f4404f4017824e005a004c0350002002c0178008802700ec0ba40078026001a021c0130119000e0d98002807b004c43d403b9e96000a01cc49b000500de009819c806b474c001403391d2000a017c5b1000500b63848002801f004c007402b8026301a014c6eb0005009e0098ae8804b1b9c001401980322a72011c3cb0005008600c89a2803f006452a401d8216002c89640198032005404c4019847200040098019001e08cc009801d02a6094c3508011107636546d18d4506860b2c02e85410a5e372a00ec00300261a841e580111b2a249c6ff40198002004c001800f01162dc43848f4b08ce285c1c0802f1ee9002600984670011005e13c86be802b1904001400d84564d8a004c00104a604bc0a98fa6800f003c0408240800b18ec001c027001a001419580510002005c00f800328be09cc04a80af06720cf40198007059e3532003c00700d600549758529106220ec40d82331f42002200bc66700450036028808b002e003401280350026006200bc00d0026002c010802d00de007400b823300ad0086010802780ce01640024021801a004c00c8039008614a400586a100be019c01e802b000a093404d806500f615042428dff06a238e200cc00b010e04a41be856f00be019c01e802b000a070404e92db0126012a00ac0630252010a006c001001a004e033885c801b009c03380188017025c000800d0a9a002c12c826304ca1cf2006c1d3001a022c0008013004201b2009c01303a6022c0068519006e01b2009c0970052074c00580150006022c0068051079a004c1298079002201cc82d4015811600340e9800b0006111c7a3811f012e01dc008801d132204c2006c00d002a022c01d8e7b09a61374022403b811600ec028800d0052074c1e6887b00f23652022cef924b2074c87d80051d3e1974136873c8077008400ac00d01161502006c00d002a00de0e9800b0b5e39ec065854d1e8a001433288a724b20de402640218e1a0114042401583a6003400a870d00d100560e9802900a202aa006c0010019004e098898d0039003602881d30016008404b8003006e003414180611b8100360068091005e0054787801300b500de006803b010601f4141802f131a004e009856126324b2a010ce7b000246742d78021231237fa010c1d3000a16bc01b8435004100de00585af03a615347a280212402191402791348043023c005c1d300aa243431f806d0a8200a42a68579262a43ec309860b001a002c1e6809700e2508492382d1006e41fc00e8237002d002e0e9805521f600342a685790c22182c2319315121a18fc03685410052002c04b8f550092086c03880bd017d002e02a854d0af2184403a800b083e0082005c05521f6074c0148075121a18fc2a0806d05a6003498a80bf0436002a03ac1d300aa43ec006854d0af2182c3099315121a18fc0368541005201c4a10924705a241fc39b803700e901c67e491a91dea011c0c2811504290156051805500a20e24306873c80ab18fc0e9805508ba029202ac0a903a6029c03880550052150403680ab0b5e019c88240a9814e01c402a81d30052150403680a901570f34129807920fd029e0e980a71db20032054c5af0bd61cf2053c1d3014e15cc05240a782ee0ef4038854d1e8a053c086803c80e301548ce863f02be01c433188170ae606fc0e9800d00520f342a0806d2026444c0c181811dea069c83f405580a200a402a80a3828639ec22d83c100e3074c00240558216086c928924f0616034c0a78463102e0f6436790d12191002e2c2800a805301c432080710052241c002402980e200a4051805508c6029640b8004814701c401484631e8d00a6038854d0152028c05285770af220f401481cb0009029603880a90146243412980790c7e15040368da28147028c03891a30009028e054800100a2053a038c38700e1024600e8f0f026101c6045864506e640f40024015802a0034016807128764b2a047c54d1e8a1ba203dc0a1010e33da03bc0251b3a0dc2034c0450009014e029868e8077016c0918042806f3dfc87182f9214500ce19e835b06ae01da00cc01f002604c411980370076102400a80691006022c00c809d0cca0dc4047809100560d0c366807b2512195c19b82ed03ce085c32680328077004c0988233003e005402d8e4d0eea1f3c04580a2806f04c4204801f002a0704401808b06e20d0c00c805b006e14a401d8deb05ea349200cc09d0031028e41a8370802314b400840a18b32004200cc5c30031027e2e38018813b12b400c409b89620062048c1d50031023e0eb801880f7156c00c405f8aaa0062029c5ff0d19007e04583710e1e007c00c403b8116030c0008013006e009c11980b301a23d647ad401f8cce0b9c00f809524422e4c07a803b0446079c20085cf01b100ee201805e803f007c000805306d2422c01d84b30d0d014e17386cf0bf241941ee81d70509012e02d805300f60e0404587af116a012a045c64301160062046c15304a61df4a048fac8117) (ReplayFast.packedGroup 4 0x10016001c001801d00360014045802d002a00340048011001e00ac13c898d0062009a008c0111322005c005801921622c42008c00b19164e746594009801600340038003003a022c00a8009191631a409388970ebd00260058013002a119400e808b0006306c70d40078016000c00e801b000a022c00980150012003450b8a2f04f226343b589c3135a42c41c580208007007400d80050116004c00680070016003400a80990012010c0b2801f0022000c010c00b002a00240124007801600540048021001e08e40088675004608dc00389b921620096232854100a644aa011cda7007a38e2010c2790c022084402945904f218f4010401d801a007403f80a1003e09e4010c60110461edc00489911d1a26f44d38089144d007e00a800914490076005808b001200741728a16803b002c00a80991322002c00a809900360014045800904720b944da8011004242c423285410dd90036098808b001600245a68015005a004c00f8043001a007200fc00b00122d3400a802d03c2007c5b8800d8082004423285410072002c00640218016008200ec01501162e32002c2cf0009006e1658004802700a400240098046001600283ff000a00d4019858506e60e92002c08b006a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35950 : (runProg 6 (evenMask 217) (s35950,get4 s35950 0) p35950).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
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
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2934 := (m.upC 56 0 [57, 60] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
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
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [57, 60] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [57, 60] 1 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5911 := (m.poolC false [23] [57, 60] 1 0 (by decide))
  have Z5915 := (m.poolC false [27] [57, 60] 1 0 (by decide))
  have Z5923 := (m.poolC false [33] [57, 60] 1 0 (by decide))
  have Z5935 := (m.poolC false [39] [57, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z5943 := (m.poolC false [46] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 27] [60] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 30] [60] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 34] [60] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 39] [60] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 54] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [60] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 27] [60] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 43] [60] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 30] [60] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 34] [60] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6199 := (m.poolC false [10, 30] [60] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6207 := (m.poolC false [10, 34] [60] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 20] [60] 0 0 (by decide))
  have Z6255 := (m.poolC false [12, 27] [60] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6271 := (m.poolC false [12, 36] [60] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 39] [60] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6307 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 30] [60] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 33] [60] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 39] [60] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6539 := (m.poolC false [27, 33] [60] 0 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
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
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h64 h84 h93 h94 h100 h107 h110 h112 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u58 := (R u61 (R u57 Z2934 57) 61)
  have u59 := (R u61 (R u57 Z2938 57) 61)
  have u49 := (R u61 (R u57 Z2942 57) 61)
  have u41 := (R u61 (R u57 Z2943 57) 61)
  have u25 := (R u61 (R u57 Z2944 57) 61)
  have u123 := (R u127 (R u121 (R u107 Z3056 107) 121) 127)
  have u125 := (R u61 Z3124 61)
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u53 := (R u62 (R u61 (R u57 Z3129 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3130 57) 61) 62)
  have good : Claims4 f s35950 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3708,Z7220,(R u1 Z4 1)⟩,⟨(R u7 Z707 7),Z4849,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u127 (R u93 Z1594 93) 127),(R Z5635 u112 112),(R u127 (R u93 Z1594 93) 127),(R u127 (R u93 Z1594 93) 127)⟩,⟨(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R Z6554 u28 28),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2581 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4038,(R Z7449 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z887 u20 20),(R Z4996 u100 100),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u107 Z1805 107),(R Z5768 u112 112),(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨(R (R Z2851 u53 53) u63 63),Z6756,(R (R Z2851 u53 53) u63 63),(R (R Z2851 u53 53) u63 63)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4439 u45 45),(R Z7744 u28 28),(R u71 Z370 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5263,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),(R u61 Z6003 61),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u127 (R (R Z3259 u123 123) u125 125) 127),Z6850,(R u127 (R (R Z3259 u123 123) u125 125) 127),(R u127 (R (R Z3259 u123 123) u125 125) 127)⟩⟩,⟨⟨Z553,(R Z4679 u53 53),Z553,Z553⟩,⟨(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R Z5398 u112 112),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2219 107),Z6262,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3489,(R Z6997 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3782,Z7268,(R u65 Z25 65)⟩,⟨(R u71 Z748 71),(R Z4880 u45 45),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1652,(R (R Z5665 u100 100) u112 112),Z1652,Z1652⟩,⟨(R u116 Z2640 116),Z6630,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z288,Z4115,(R Z7524 u28 28),Z288⟩,⟨Z909,(R (R Z5029 u45 45) u112 112),Z909,Z909⟩,⟨(R Z1893 u45 45),(R Z5823 u45 45),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2878,Z6784,Z2878,Z2878⟩⟩,⟨⟨Z446,(R Z4494 u100 100),Z7778,Z446⟩,⟨(R u7 Z1135 7),(R (R Z5294 u53 53) u112 112),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2036,(R u61 Z6047 61),Z2036,Z2036⟩,⟨Z3327,Z6874,Z3327,Z3327⟩⟩,⟨⟨Z579,(R Z4739 u100 100),Z579,Z579⟩,⟨Z1373,(R Z5444 u100 100),Z1373,Z1373⟩,⟨Z2257,Z6330,Z2257,Z2257⟩,⟨Z3533,(R Z7058 u28 28),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3859,Z7337,(R u1 Z41 1)⟩,⟨Z785,Z4927,Z785,Z785⟩,⟨(R u65 Z1703 65),(R Z5700 u100 100),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6698,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u71 Z319 71),Z4244,Z7607,(R u71 Z319 71)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z5054,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1925,(R Z5857 u53 53),Z1925,Z1925⟩,⟨(R u116 Z2923 116),Z6807,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z480,(R Z4562 u112 112),Z480,Z480⟩,⟨Z1191,(R Z5345 u112 112),Z1191,Z1191⟩,⟨(R (R Z2077 u100 100) u112 112),Z6102,(R (R Z2077 u100 100) u112 112),(R (R Z2077 u100 100) u112 112)⟩,⟨Z3382,Z6913,Z3382,Z3382⟩⟩,⟨⟨Z599,(R Z4780 u53 53),Z599,Z599⟩,⟨(R u84 Z1435 84),(R Z5495 u53 53),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R Z2344 u110 110) u125 125),(R u61 Z6383 61),(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3609,Z7123,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3963,Z7406,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z843 65),Z4950,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1757,(R Z5732 u112 112),Z1757,Z1757⟩,⟨(R u126 Z2800 126),Z6733,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4300 u53 53),(R Z7691 u28 28),(R u7 Z337 7)⟩,⟨Z1053,(R Z5239 u45 45),Z1053,Z1053⟩,⟨Z1966,Z5958,Z1966,Z1966⟩,⟨(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),Z6830,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64),(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z514,(R (R Z4635 u45 45) u53 53),Z514,Z514⟩,⟨Z1224,Z5367,Z1224,Z1224⟩,⟨Z2151,(R u61 Z6155 61),Z2151,Z2151⟩,⟨Z3437,(R Z6961 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z657,Z4827,Z657,Z657⟩,⟨Z1553,Z5605,Z1553,Z1553⟩,⟨(R (R Z2475 u46 46) u64 64),Z6498,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3656,Z7157,Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3750,Z7241,(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R Z4855 u53 53),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5641,Z1606,Z1606⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6574,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4071,Z7461,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z894 84),Z5002,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1820,(R Z5775 u53 53),Z1820,Z1820⟩,⟨Z2855,Z6764,Z2855,Z2855⟩⟩,⟨⟨(R u1 Z398 1),(R Z4454 u53 53),(R Z7750 u28 28),(R u1 Z398 1)⟩,⟨Z1112,(R Z5269 u45 45),Z1112,Z1112⟩,⟨(R u71 Z2013 71),Z6014,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 (R u126 Z3291 126) 127),Z6857,(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩⟩,⟨⟨Z561,Z4687,Z561,Z561⟩,⟨Z1322,Z5403,Z1322,Z1322⟩,⟨(R u107 Z2226 107),Z6278,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3500,Z7012,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3818,Z7274,(R u65 Z29 65)⟩,⟨Z758,(R Z4886 u112 112),Z758,Z758⟩,⟨(R Z1658 u94 94),(R Z5670 u100 100),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u116 Z2646 116),(R u61 Z6639 61),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z292,Z4211,Z7541,Z292⟩,⟨Z928,(R Z5034 u45 45),Z928,Z928⟩,⟨Z1902,(R Z5830 u45 45),Z1902,Z1902⟩,⟨(R (R Z2902 u54 54) u64 64),Z6788,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z459,(R Z4507 u100 100),Z7800,Z459⟩,⟨(R u7 Z1146 7),Z5300,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,(R u61 (R Z6063 u28 28) 61),Z2044,Z2044⟩,⟨Z3337,Z6880,Z3337,Z3337⟩⟩,⟨⟨Z584,Z4745,Z584,Z584⟩,⟨(R Z1392 u123 123),(R Z5460 u53 53),(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2261,Z6338,Z2261,Z2261⟩,⟨Z3547,Z7075,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3863,(R Z7357 u28 28),(R u65 Z62 65)⟩,⟨Z796,(R Z4933 u53 53),Z796,Z796⟩,⟨Z1718,(R Z5709 u45 45),Z1718,Z1718⟩,⟨Z2749,Z6718,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z324 71),(R Z4267 u100 100),Z7614,(R u71 Z324 71)⟩,⟨(R u116 (R u84 Z1009 84) 116),(R Z5201 u112 112),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5866,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u121 Z2952 121),Z6811,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z484,(R Z4574 u53 53),Z484,Z484⟩,⟨(R Z1205 u20 20),Z5350,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R Z2081 u100 100) u112 112),Z6118,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨Z3388,Z6926,Z3388,Z3388⟩⟩,⟨⟨(R u93 Z628 93),(R Z4787 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1439,(R Z5588 u100 100),Z1439,Z1439⟩,⟨Z2401,Z6406,Z2401,Z2401⟩,⟨Z3615,(R Z7132 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3990,Z7416,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z851 65),(R Z4979 u100 100),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1761 u100 100),Z5740,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u126 Z2809 126),(R Z6738 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u7 Z341 7),Z4306,Z7707,(R u7 Z341 7)⟩,⟨(R u93 Z1060 93),Z5244,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R Z1974 u110 110),Z5970,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨Z3116,Z6834,Z3116,Z3116⟩⟩,⟨⟨Z522,(R Z4644 u45 45),Z522,Z522⟩,⟨Z1232,(R Z5374 u45 45),Z1232,Z1232⟩,⟨(R (R (R Z2161 u41 41) u46 46) u58 58),(R Z6194 u28 28),(R (R (R Z2161 u41 41) u46 46) u58 58),(R (R (R Z2161 u41 41) u46 46) u58 58)⟩,⟨Z3445,(R Z6972 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4832,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R Z1577 u29 29) u63 63),Z5611,(R (R Z1577 u29 29) u63 63),(R (R Z1577 u29 29) u63 63)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6514,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3665,Z7166,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3760,(R Z7250 u28 28),(R u1 Z16 1)⟩,⟨(R u7 Z725 7),(R Z4861 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5650,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u116 Z2598 116),Z6602,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨Z247,Z4097,Z7471,Z247⟩,⟨(R u84 Z901 84),Z5009,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1827,Z5781,Z1827,Z1827⟩,⟨(R u127 Z2862 127),Z6772,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R u65 Z422 65),Z4463,(R Z7755 u28 28),(R u65 Z422 65)⟩,⟨Z1121,Z5274,Z1121,Z1121⟩,⟨(R u71 Z2021 71),(R u61 Z6027 61),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3303 126),Z6862,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z571 u28 28),(R Z4710 u53 53),(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1338,Z5410,Z1338,Z1338⟩,⟨(R (R u107 Z2239 107) u123 123),Z6306,(R (R u107 Z2239 107) u123 123),(R (R u107 Z2239 107) u123 123)⟩,⟨Z3506,Z7019,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3827,Z7289,(R u65 Z33 65)⟩,⟨Z771,Z4892,Z771,Z771⟩,⟨(R u1 Z1672 1),(R (R Z5684 u45 45) u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2655,Z6658,Z2655,Z2655⟩⟩,⟨⟨Z296,(R Z4223 u45 45),Z7557,Z296⟩,⟨(R Z940 u20 20),(R Z5040 u112 112),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,(R (R Z5839 u53 53) u112 112),Z1911,Z1911⟩,⟨(R u116 Z2910 116),(R Z6796 u28 28),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z469,Z4531,Z7823,Z469⟩,⟨(R u71 Z1165 71),Z5310,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2049,Z6078,Z2049,Z2049⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z590,Z4768,Z590,Z590⟩,⟨Z1424,(R (R Z5481 u45 45) u112 112),Z1424,Z1424⟩,⟨(R u107 Z2278 107),(R Z6362 u28 28),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3566,Z7090,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3875,Z7378,(R u65 Z67 65)⟩,⟨(R Z806 u112 112),(R Z4940 u100 100),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨Z1726,(R Z5713 u53 53),Z1726,Z1726⟩,⟨Z2758,Z6722,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z329 71),Z4275,(R Z7645 u28 28),(R u71 Z329 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5206,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨(R (R Z1950 u46 46) u54 54),(R u61 Z5899 61),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6817,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z488,Z4579,Z488,Z488⟩,⟨Z1212,(R (R Z5356 u100 100) u112 112),Z1212,Z1212⟩,⟨(R u121 Z2117 121),(R u61 Z6135 61),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,Z6935,Z3415,Z3415⟩⟩,⟨⟨(R u93 Z635 93),(R Z4792 u112 112),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1485 93),(R (R Z5594 u53 53) u100 100),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R u127 Z2441 127),Z6422,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3619,Z7140,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4010,(R Z7434 u28 28),(R Z162 u20 20)⟩,⟨Z859,Z4985,Z859,Z859⟩,⟨Z1765,(R Z5747 u53 53),Z1765,Z1765⟩,⟨(R u126 Z2816 126),Z6743,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4342 u112 112),Z7723,(R u71 Z361 71)⟩,⟨Z1076,(R (R Z5250 u45 45) u100 100),Z1076,Z1076⟩,⟨(R u7 Z1984 7),Z5982,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3201 126),(R Z6841 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u107 Z535 107),(R Z4652 u112 112),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R u121 Z1271 121),Z5379,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,Z6206,Z2171,Z2171⟩,⟨Z3454,Z6977,Z3454,Z3454⟩⟩,⟨⟨Z683,(R Z4838 u100 100),Z683,Z683⟩,⟨(R u93 Z1582 93),Z5615,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2542 121),Z6530,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3674,Z7195,Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,Z7260,(R u65 Z20 65)⟩,⟨(R u71 Z740 71),Z4866,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1640,(R (R Z5659 u53 53) u100 100),Z1640,Z1640⟩,⟨Z2632,Z6614,Z2632,Z2632⟩⟩,⟨⟨Z270,(R Z4107 u53 53),(R Z7502 u28 28),Z270⟩,⟨(R u84 Z905 84),Z5015,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1836,(R (R Z5817 u45 45) u112 112),Z1836,Z1836⟩,⟨(R u127 Z2866 127),Z6779,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4483 u45 45) u100 100),Z7769,(R u65 Z430 65)⟩,⟨(R Z1127 u94 94),(R (R Z5288 u45 45) u53 53),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,(R u61 Z6039 61),Z2030,Z2030⟩,⟨Z3321,Z6868,Z3321,Z3321⟩⟩,⟨⟨Z575,Z4723,Z575,Z575⟩,⟨Z1358,(R Z5431 u100 100),Z1358,Z1358⟩,⟨Z2253,Z6318,Z2253,Z2253⟩,⟨Z3524,Z7046,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3831,Z7313,(R u1 Z37 1)⟩,⟨Z779,Z4921,Z779,Z779⟩,⟨(R u65 Z1695 65),(R (R Z5690 u100 100) u112 112),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R u61 Z6675 61),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z315 7),Z4231,(R Z7592 u28 28),(R u7 Z315 7)⟩,⟨(R u84 Z952 84),Z5045,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1921,(R (R Z5847 u53 53) u112 112),Z1921,Z1921⟩,⟨(R u116 Z2917 116),Z6800,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z476,Z4542,Z476,Z476⟩,⟨(R u71 Z1174 71),(R Z5340 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2054,Z6086,Z2054,Z2054⟩,⟨Z3372,Z6909,Z3372,Z3372⟩⟩,⟨⟨Z595,Z4774,Z595,Z595⟩,⟨(R u84 Z1429 84),(R Z5486 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2334,(R u61 Z6371 61),Z2334,Z2334⟩,⟨Z3572,Z7106,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3923,Z7400,(R u65 Z71 65)⟩,⟨(R Z810 u112 112),(R Z4945 u112 112),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨Z1744,(R Z5726 u45 45),Z1744,Z1744⟩,⟨(R Z2767 u125 125),Z6726,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4288 u112 112),Z7669,(R u71 Z333 71)⟩,⟨(R Z1044 u29 29),Z5216,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1957,(R u61 Z5935 61),Z1957,Z1957⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6822,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z492,(R (R Z4623 u45 45) u112 112),Z492,Z492⟩,⟨(R u84 Z1220 84),(R Z5361 u100 100),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6146,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3425,Z6940,Z3425,Z3425⟩⟩,⟨⟨Z647,Z4797,Z647,Z647⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5600 u45 45),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2459,(R u61 Z6435 61),Z2459,Z2459⟩,⟨Z3645,Z7152,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4023 u112 112),(R Z7445 u28 28),(R u84 Z181 84)⟩,⟨Z873,(R Z4991 u100 100),Z873,Z873⟩,⟨Z1788,(R Z5762 u45 45),Z1788,Z1788⟩,⟨Z2831,Z6750,Z2831,Z2831⟩⟩,⟨⟨(R u71 Z365 71),Z4363,(R Z7737 u28 28),(R u71 Z365 71)⟩,⟨Z1088,Z5258,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z5994,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u127 Z3246 127),(R Z6845 u28 28),(R u127 Z3246 127),(R u127 Z3246 127)⟩⟩,⟨⟨Z547,(R Z4662 u112 112),Z547,Z547⟩,⟨(R u121 (R u93 Z1279 93) 121),(R (R Z5393 u45 45) u53 53),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2187 u110 110),Z6234,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3469,(R Z6993 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4843 u100 100),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u127 Z1589 127),(R Z5629 u45 45),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2550 121),(R Z6546 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3689,Z7210,Z3689,Z3689⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3712,Z7222,(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R Z4851 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u127 (R u93 Z1595 93) 127),(R Z5636 u112 112),(R u127 (R u93 Z1595 93) 127),(R u127 (R u93 Z1595 93) 127)⟩,⟨(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R u61 (R Z6555 u28 28) 61),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58),(R (R (R (R Z2582 u49 49) u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4042,(R Z7450 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z888 u20 20),(R (R Z4998 u53 53) u100 100),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u107 Z1808 107),(R (R Z5770 u53 53) u112 112),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2852,Z6757,Z2852,Z2852⟩⟩,⟨⟨Z386,(R Z4442 u112 112),(R Z7747 u28 28),Z386⟩,⟨Z1105,(R Z5264 u53 53),Z1105,Z1105⟩,⟨(R u71 Z2007 71),Z6006,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 (R (R Z3260 u123 123) u125 125) 127),Z6851,(R u127 (R (R Z3260 u123 123) u125 125) 127),(R u127 (R (R Z3260 u123 123) u125 125) 127)⟩⟩,⟨⟨Z555,Z4682,Z555,Z555⟩,⟨(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R Z5399 u53 53) u112 112),(R (R (R Z1312 u25 25) u28 28) u58 58),(R (R (R Z1312 u25 25) u28 28) u58 58)⟩,⟨(R u107 Z2220 107),Z6270,(R u107 Z2220 107),(R u107 Z2220 107)⟩,⟨Z3491,(R Z7000 u28 28),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3783,Z7271,(R u65 Z26 65)⟩,⟨(R u71 Z749 71),(R Z4881 u45 45),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1654 u94 94),(R Z5666 u100 100),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u116 Z2642 116),Z6634,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z289,Z4191,(R Z7526 u28 28),Z289⟩,⟨Z910,(R Z5030 u45 45),Z910,Z910⟩,⟨(R (R Z1896 u45 45) u53 53),(R (R Z5824 u45 45) u53 53),(R (R Z1896 u45 45) u53 53),(R (R Z1896 u45 45) u53 53)⟩,⟨Z2888,Z6785,Z2888,Z2888⟩⟩,⟨⟨Z452,(R (R Z4499 u53 53) u100 100),Z7787,Z452⟩,⟨(R u7 Z1137 7),(R Z5295 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2038,Z6050,Z2038,Z2038⟩,⟨Z3328,Z6875,Z3328,Z3328⟩⟩,⟨⟨Z581,Z4741,Z581,Z581⟩,⟨(R Z1389 u123 123),(R (R Z5447 u100 100) u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2258,(R u61 Z6331 61),Z2258,Z2258⟩,⟨Z3534,Z7061,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3860,Z7346,(R u1 Z43 1)⟩,⟨Z787,(R Z4929 u45 45),Z787,Z787⟩,⟨(R u65 Z1704 65),(R (R Z5702 u53 53) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6713,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u71 Z320 71),Z4246,Z7608,(R u71 Z320 71)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z5197,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1928,(R Z5858 u53 53),Z1928,Z1928⟩,⟨Z2924,(R Z6808 u28 28),Z2924,Z2924⟩⟩,⟨⟨Z481,(R Z4563 u112 112),Z481,Z481⟩,⟨Z1197,Z5346,Z1197,Z1197⟩,⟨(R (R Z2078 u100 100) u112 112),Z6110,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3384,Z6920,Z3384,Z3384⟩⟩,⟨⟨(R Z620 u29 29),Z4781,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1436,Z5496,Z1436,Z1436⟩,⟨(R (R Z2345 u110 110) u125 125),Z6386,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3610,(R Z7129 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3982,Z7407,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z845 65),(R Z4958 u45 45),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R (R Z5734 u53 53) u112 112),Z1758,Z1758⟩,⟨(R u126 Z2803 126),Z6734,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u7 Z338 7),Z4302,(R Z7692 u28 28),(R u7 Z338 7)⟩,⟨(R u93 Z1054 93),(R Z5240 u112 112),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1969,(R u61 Z5959 61),Z1969,Z1969⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),Z6831,(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64),(R (R (R (R Z3094 u28 28) u58 58) u59 59) u64 64)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4639 u45 45),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u84 Z1225 84),(R Z5369 u53 53),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R (R Z2157 u41 41) u46 46) u58 58),Z6166,(R (R (R Z2157 u41 41) u46 46) u58 58),(R (R (R Z2157 u41 41) u46 46) u58 58)⟩,⟨Z3439,Z6964,Z3439,Z3439⟩⟩,⟨⟨Z663,Z4828,Z663,Z663⟩,⟨Z1558,Z5606,Z1558,Z1558⟩,⟨(R (R Z2477 u46 46) u64 64),Z6502,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3658,Z7158,Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3756,Z7243,(R u1 Z13 1)⟩,⟨(R u7 Z719 7),Z4856,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z5645,Z1614,Z1614⟩,⟨(R u116 Z2589 116),Z6578,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4079,Z7463,(R u71 (R u65 Z231 65) 71)⟩,⟨Z895,(R Z5005 u112 112),Z895,Z895⟩,⟨Z1822,Z5776,Z1822,Z1822⟩,⟨(R u127 Z2856 127),Z6766,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4455 u53 53),(R Z7751 u28 28),(R u65 Z415 65)⟩,⟨Z1114,(R Z5270 u112 112),Z1114,Z1114⟩,⟨(R u71 Z2016 71),(R u61 Z6015 61),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u127 (R u126 Z3292 126) 127),Z6858,(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩⟩,⟨⟨Z564,Z4688,Z564,Z564⟩,⟨Z1328,(R Z5404 u53 53),Z1328,Z1328⟩,⟨(R u107 Z2233 107),Z6294,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3501,Z7016,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3823,Z7275,(R u65 Z30 65)⟩,⟨Z761,(R Z4887 u112 112),Z761,Z761⟩,⟨Z1659,(R (R (R Z5680 u45 45) u100 100) u112 112),Z1659,Z1659⟩,⟨(R u116 Z2649 116),Z6642,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z293,Z4212,Z7542,Z293⟩,⟨Z932,(R Z5036 u112 112),Z932,Z932⟩,⟨Z1903,(R (R Z5832 u45 45) u53 53),Z1903,Z1903⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6789,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z462,Z4515,Z7808,Z462⟩,⟨(R u7 Z1148 7),Z5301,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2046,Z6066,Z2046,Z2046⟩,⟨Z3339,(R Z6891 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z585,(R Z4747 u53 53),Z585,Z585⟩,⟨(R Z1393 u123 123),(R Z5466 u112 112),(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2262,Z6346,Z2262,Z2262⟩,⟨Z3550,Z7077,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3864,Z7365,(R u65 Z63 65)⟩,⟨Z798,Z4934,Z798,Z798⟩,⟨Z1720,(R Z5710 u112 112),Z1720,Z1720⟩,⟨Z2752,Z6719,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z326 71),Z4271,Z7623,(R u71 Z326 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5202,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1947 u54 54),(R Z5869 u53 53),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u121 Z2953 121),Z6812,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z485,(R Z4575 u53 53),Z485,Z485⟩,⟨(R Z1207 u20 20),(R Z5352 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R (R Z2082 u100 100) u112 112),Z6126,(R (R Z2082 u100 100) u112 112),(R (R Z2082 u100 100) u112 112)⟩,⟨Z3390,Z6932,Z3390,Z3390⟩⟩,⟨⟨Z629,Z4788,Z629,Z629⟩,⟨(R u84 Z1440 84),(R (R Z5590 u45 45) u100 100),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2426 u43 43) u63 63),(R Z6410 u28 28),(R (R Z2426 u43 43) u63 63),(R (R Z2426 u43 43) u63 63)⟩,⟨Z3616,(R Z7133 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3998,Z7418,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z853 65),Z4980,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1762 u100 100),Z5741,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u126 Z2812 126),Z6740,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u7 Z342 7),Z4307,Z7708,(R u7 Z342 7)⟩,⟨(R u93 Z1064 93),Z5245,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R Z1975 u110 110),(R u61 Z5971 61),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u116 Z3117 116),Z6835,(R u116 Z3117 116),(R u116 Z3117 116)⟩⟩,⟨⟨(R u107 Z523 107),(R Z4649 u112 112),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R u121 Z1265 121),(R Z5375 u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R u61 (R Z6195 u28 28) 61),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3446,Z6973,Z3446,Z3446⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4834 u53 53),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1579 u29 29) u63 63),Z5612,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R u121 Z2535 121),(R u61 Z6515 61),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3668,Z7181,Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3761,(R Z7252 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z733 71),Z4862,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5653 u100 100),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u116 Z2602 116),Z6606,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z267,Z4098,Z7474,Z267⟩,⟨(R u84 Z902 84),Z5010,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1829,(R Z5783 u53 53),Z1829,Z1829⟩,⟨Z2863,Z6773,Z2863,Z2863⟩⟩,⟨⟨(R u65 Z424 65),(R Z4474 u100 100),(R Z7759 u28 28),(R u65 Z424 65)⟩,⟨(R Z1123 u94 94),Z5275,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),(R u61 Z6031 61),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u126 Z3305 126),Z6863,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R Z572 u28 28),(R Z4711 u53 53),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1339 u94 94),(R Z5412 u53 53),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R u107 Z2240 107) u123 123),(R u61 Z6307 61),(R (R u107 Z2240 107) u123 123),(R (R u107 Z2240 107) u123 123)⟩,⟨Z3517,Z7027,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3828,Z7293,(R u65 Z34 65)⟩,⟨Z774,(R Z4898 u53 53),Z774,Z774⟩,⟨(R u65 Z1689 65),(R (R Z5685 u45 45) u100 100),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2665 u123 123),Z6662,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z297,(R Z4224 u45 45),Z7581,Z297⟩,⟨(R Z942 u20 20),Z5042,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1914,(R Z5840 u112 112),Z1914,Z1914⟩,⟨(R u116 Z2911 116),Z6797,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z470,Z4532,Z7827,Z470⟩,⟨(R u71 Z1167 71),(R Z5315 u100 100),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2050,(R u61 Z6079 61),Z2050,Z2050⟩,⟨Z3355,Z6896,Z3355,Z3355⟩⟩,⟨⟨Z591,Z4771,Z591,Z591⟩,⟨(R u84 Z1425 84),(R Z5482 u45 45),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2284,(R u61 (R Z6363 u28 28) 61),Z2284,Z2284⟩,⟨Z3568,(R Z7097 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3881,Z7379,(R u65 Z68 65)⟩,⟨(R Z807 u112 112),Z4941,(R Z807 u112 112),(R Z807 u112 112)⟩,⟨Z1729,Z5714,Z1729,Z1729⟩,⟨Z2761,Z6723,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z330 71),(R Z4283 u45 45),(R Z7647 u28 28),(R u71 Z330 71)⟩,⟨(R u116 (R u84 Z1016 84) 116),(R Z5210 u100 100),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1951,(R u61 Z5911 61),Z1951,Z1951⟩,⟨(R (R (R u121 Z2964 121) u123 123) u125 125),Z6818,(R (R (R u121 Z2964 121) u123 123) u125 125),(R (R (R u121 Z2964 121) u123 123) u125 125)⟩⟩,⟨⟨Z489,Z4582,Z489,Z489⟩,⟨(R u84 Z1213 84),(R Z5357 u100 100),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2119 121),Z6138,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3418,(R Z6936 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u93 Z637 93),Z4793,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R u93 Z1487 93),(R Z5595 u100 100),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u127 Z2443 127),Z6426,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3620,Z7145,Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z163,(R Z4018 u45 45),Z7439,Z163⟩,⟨Z864,(R Z4987 u53 53),Z864,Z864⟩,⟨Z1768,(R Z5748 u53 53),Z1768,Z1768⟩,⟨(R u126 Z2818 126),Z6744,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4353 u53 53),(R Z7734 u28 28),(R u71 Z362 71)⟩,⟨Z1077,(R (R Z5251 u100 100) u112 112),Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z5986,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3204 126),(R Z6842 u28 28),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u107 Z538 107),(R Z4654 u112 112),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5380,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2177,(R u61 Z6207 61),Z2177,Z2177⟩,⟨Z3455,(R Z6982 u28 28),Z3455,Z3455⟩⟩,⟨⟨Z689,(R Z4839 u100 100),Z689,Z689⟩,⟨(R u127 (R u93 Z1583 93) 127),(R (R Z5625 u45 45) u112 112),(R u127 (R u93 Z1583 93) 127),(R u127 (R u93 Z1583 93) 127)⟩,⟨(R u121 Z2544 121),(R Z6538 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3675,Z7197,Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3776,Z7265,(R u65 Z21 65)⟩,⟨(R u71 Z742 71),(R (R Z4876 u45 45) u112 112),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1642,(R Z5660 u100 100),Z1642,Z1642⟩,⟨(R (R (R Z2634 u49 49) u52 52) u59 59),(R u61 Z6615 61),(R (R (R Z2634 u49 49) u52 52) u59 59),(R (R (R Z2634 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z285,(R Z4108 u53 53),Z7505,Z285⟩,⟨(R u84 Z906 84),(R Z5017 u53 53),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1839 u52 52),(R (R (R Z5819 u45 45) u53 53) u112 112),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u127 Z2868 127),Z6780,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4484 u45 45) u100 100),Z7771,(R u65 Z431 65)⟩,⟨(R Z1128 u94 94),(R Z5289 u45 45),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2031,Z6042,Z2031,Z2031⟩,⟨Z3322,Z6869,Z3322,Z3322⟩⟩,⟨⟨Z576,Z4734,Z576,Z576⟩,⟨(R (R (R Z1364 u25 25) u28 28) u59 59),(R Z5435 u45 45),(R (R (R Z1364 u25 25) u28 28) u59 59),(R (R (R Z1364 u25 25) u28 28) u59 59)⟩,⟨Z2254,Z6322,Z2254,Z2254⟩,⟨Z3528,Z7048,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3832,Z7315,(R u1 Z38 1)⟩,⟨Z780,Z4924,Z780,Z780⟩,⟨(R u65 Z1698 65),(R (R Z5691 u100 100) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6678,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4237 u53 53),(R Z7593 u28 28),(R u7 Z316 7)⟩,⟨Z969,Z5049,Z969,Z969⟩,⟨Z1922,(R (R Z5848 u53 53) u112 112),Z1922,Z1922⟩,⟨Z2920,Z6801,Z2920,Z2920⟩⟩,⟨⟨Z477,Z4547,Z477,Z477⟩,⟨(R u71 Z1175 71),Z5341,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2055,(R u61 Z6087 61),Z2055,Z2055⟩,⟨Z3373,Z6910,Z3373,Z3373⟩⟩,⟨⟨Z596,(R Z4776 u45 45),Z596,Z596⟩,⟨Z1430,(R Z5488 u112 112),Z1430,Z1430⟩,⟨Z2336,Z6374,Z2336,Z2336⟩,⟨Z3575,Z7111,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z87,(R Z3927 u100 100),(R Z7401 u28 28),Z87⟩,⟨Z811,Z4946,Z811,Z811⟩,⟨Z1746,(R (R Z5728 u45 45) u53 53),Z1746,Z1746⟩,⟨(R Z2769 u125 125),Z6727,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z334,Z4291,Z7673,Z334⟩,⟨(R (R Z1049 u29 29) u53 53),(R Z5218 u53 53),(R (R Z1049 u29 29) u53 53),(R (R Z1049 u29 29) u53 53)⟩,⟨Z1960,(R u61 Z5939 61),Z1960,Z1960⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6823,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z493,(R Z4625 u45 45),Z493,Z493⟩,⟨(R u84 Z1221 84),Z5363,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u121 Z2126 121),Z6150,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3427,Z6941,Z3427,Z3427⟩⟩,⟨⟨Z652,Z4800,Z652,Z652⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5601 u112 112),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2461,Z6446,Z2461,Z2461⟩,⟨Z3647,Z7153,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4024 u112 112),(R Z7446 u28 28),(R u84 Z184 84)⟩,⟨Z882,(R Z4992 u100 100),Z882,Z882⟩,⟨(R Z1789 u43 43),(R (R Z5764 u45 45) u53 53),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2832,Z6751,Z2832,Z2832⟩⟩,⟨⟨(R u71 Z367 71),(R Z4422 u100 100),(R Z7741 u28 28),(R u71 Z367 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5260 u45 45),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R u61 Z5995 61),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u127 Z3247 127),(R Z6847 u28 28),(R u127 Z3247 127),(R u127 Z3247 127)⟩⟩,⟨⟨Z548,(R Z4666 u112 112),Z548,Z548⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5394 u45 45),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2188 u110 110),Z6246,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3470,(R Z6994 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z4845 u53 53) u100 100),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u93 Z1590 93),(R Z5630 u45 45),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u121 Z2551 121),(R u61 (R Z6547 u28 28) 61),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3691,Z7211,Z3691,Z3691⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3713,Z7223,(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R Z4852 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u127 Z1597 127),(R Z5639 u53 53),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R (R Z2584 u49 49) u52 52) u58 58),(R Z6566 u28 28),(R (R (R Z2584 u49 49) u52 52) u58 58),(R (R (R Z2584 u49 49) u52 52) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4044,(R Z7452 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),(R Z4999 u100 100),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1814 u100 100),(R Z5771 u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u127 Z2853 127),Z6759,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u1 Z389 1),Z4447,(R Z7748 u28 28),(R u1 Z389 1)⟩,⟨Z1108,Z5265,Z1108,Z1108⟩,⟨(R u71 Z2010 71),Z6010,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 (R Z3261 u125 125) 127),Z6852,(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩⟩,⟨⟨Z557,Z4683,Z557,Z557⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5400 u112 112),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2222 107),(R u61 Z6271 61),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3495,Z7004,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3784,Z7272,(R u65 Z27 65)⟩,⟨(R u71 Z751 71),(R Z4883 u112 112),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1655 u94 94),(R (R Z5668 u53 53) u100 100),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u116 Z2643 116),(R u61 Z6635 61),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z290,Z4203,(R Z7527 u28 28),Z290⟩,⟨Z915,(R (R Z5032 u45 45) u53 53),Z915,Z915⟩,⟨Z1899,(R Z5825 u45 45),Z1899,Z1899⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6786,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z453,(R Z4502 u100 100),Z7798,Z453⟩,⟨(R u7 Z1139 7),(R Z5296 u112 112),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2041,(R u61 Z6059 61),Z2041,Z2041⟩,⟨Z3333,Z6877,Z3333,Z3333⟩⟩,⟨⟨Z582,(R Z4743 u45 45),Z582,Z582⟩,⟨(R Z1390 u123 123),(R (R Z5450 u53 53) u100 100),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2259,Z6334,Z2259,Z2259⟩,⟨Z3545,Z7063,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3861,(R Z7355 u28 28),(R u1 Z44 1)⟩,⟨Z790,(R Z4930 u112 112),Z790,Z790⟩,⟨Z1706,(R (R Z5703 u53 53) u100 100),Z1706,Z1706⟩,⟨(R u116 (R Z2713 u100 100) 116),Z6714,(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4247,Z7612,(R u71 Z321 71)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z5198,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1931,Z5860,Z1931,Z1931⟩,⟨Z2928,Z6809,Z2928,Z2928⟩⟩,⟨⟨Z482,(R Z4564 u112 112),Z482,Z482⟩,⟨Z1198,(R Z5348 u53 53),Z1198,Z1198⟩,⟨(R Z2079 u100 100),(R u61 Z6111 61),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨Z3385,(R Z6922 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R Z621 u45 45),Z4782,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1437 84),(R Z5503 u53 53),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6390,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3611,(R Z7130 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3985,Z7412,(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z847 65),(R Z4962 u53 53),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1759 u100 100),(R Z5736 u112 112),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u126 Z2806 126),Z6735,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u7 Z339 7),Z4303,(R Z7693 u28 28),(R u7 Z339 7)⟩,⟨Z1056,Z5241,Z1056,Z1056⟩,⟨(R Z1971 u110 110),Z5962,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6832,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u43 43),(R Z4640 u45 45),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u84 Z1226 84),Z5370,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R Z2159 u41 41) u46 46) u58 58),Z6178,(R (R (R Z2159 u41 41) u46 46) u58 58),(R (R (R Z2159 u41 41) u46 46) u58 58)⟩,⟨Z3441,Z6966,Z3441,Z3441⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4830 u45 45),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1559,(R Z5609 u45 45),Z1559,Z1559⟩,⟨(R (R Z2478 u46 46) u64 64),Z6506,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3661,Z7163,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3757,Z7244,(R u1 Z14 1)⟩,⟨(R u7 Z722 7),Z4857,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5647 u53 53),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u116 Z2590 116),Z6582,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4091 u45 45),Z7469,(R u71 (R u65 Z232 65) 71)⟩,⟨Z897,Z5006,Z897,Z897⟩,⟨Z1823,Z5777,Z1823,Z1823⟩,⟨(R u127 Z2859 127),(R Z6769 u28 28),(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u65 Z418 65),Z4458,(R Z7753 u28 28),(R u65 Z418 65)⟩,⟨Z1115,Z5271,Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z6018,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u127 (R u126 Z3294 126) 127),Z6859,(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩⟩,⟨⟨(R Z569 u28 28),Z4702,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R Z1336 u94 94),Z5405,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R (R u107 Z2236 107) u123 123),Z6298,(R (R u107 Z2236 107) u123 123),(R (R u107 Z2236 107) u123 123)⟩,⟨Z3503,Z7017,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3824,Z7278,(R u65 Z31 65)⟩,⟨Z765,(R Z4890 u53 53),Z765,Z765⟩,⟨(R u1 Z1663 1),(R (R Z5681 u45 45) u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2651,Z6650,Z2651,Z2651⟩⟩,⟨⟨Z294,Z4213,Z7547,Z294⟩,⟨Z935,(R (R Z5038 u53 53) u112 112),Z935,Z935⟩,⟨Z1905,(R (R Z5833 u45 45) u53 53),Z1905,Z1905⟩,⟨(R u116 Z2905 116),Z6790,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z464,(R Z4523 u45 45),Z7814,Z464⟩,⟨(R u7 Z1149 7),Z5305,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2047,Z6070,Z2047,Z2047⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨Z587,Z4748,Z587,Z587⟩,⟨(R u84 Z1422 84),(R Z5469 u53 53),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u107 Z2271 107),Z6350,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3563,Z7078,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3866,Z7370,(R u65 Z65 65)⟩,⟨Z801,Z4935,Z801,Z801⟩,⟨Z1723,Z5711,Z1723,Z1723⟩,⟨Z2755,Z6720,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z327 71),Z4272,(R Z7633 u28 28),(R u71 Z327 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),(R Z5204 u53 53),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R (R Z1948 u46 46) u54 54),(R u61 Z5875 61),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2961 121),Z6813,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z486,(R Z4576 u53 53),Z486,Z486⟩,⟨(R u84 Z1209 84),(R Z5353 u100 100),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R u61 (R Z6131 u28 28) 61),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3412,Z6933,Z3412,Z3412⟩⟩,⟨⟨(R u93 Z631 93),Z4789,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1443,(R (R Z5591 u100 100) u112 112),Z1443,Z1443⟩,⟨(R u127 (R u107 Z2439 107) 127),Z6414,(R u127 (R u107 Z2439 107) 127),(R u127 (R u107 Z2439 107) 127)⟩,⟨Z3617,(R Z7136 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4002 u100 100),Z7419,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z854 65),Z4981,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R Z5743 u53 53),Z1763,Z1763⟩,⟨(R u126 Z2813 126),Z6741,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u7 Z343 7),Z4308,Z7713,(R u7 Z343 7)⟩,⟨(R u93 Z1067 93),(R Z5247 u100 100),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R Z1976 u110 110),Z5974,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R Z3120 u123 123),(R Z6839 u28 28),(R Z3120 u123 123),(R Z3120 u123 123)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4650 u112 112),(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5376,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2164,(R u61 Z6199 61),Z2164,Z2164⟩,⟨Z3447,Z6975,Z3447,Z3447⟩⟩,⟨⟨Z679,Z4835,Z679,Z679⟩,⟨(R u93 Z1580 93),(R Z5613 u53 53),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2538 121),Z6518,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3670,Z7183,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R Z7253 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z736 71),(R Z4864 u53 53),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5655 u45 45) u100 100),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z6610,Z2611,Z2611⟩⟩,⟨⟨Z268,Z4099,Z7479,Z268⟩,⟨(R u84 Z903 84),(R Z5013 u45 45),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1831,(R Z5784 u53 53),Z1831,Z1831⟩,⟨Z2864,Z6774,Z2864,Z2864⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4481 u45 45) u100 100),(R Z7760 u28 28),(R u65 Z427 65)⟩,⟨(R Z1124 u94 94),(R (R Z5285 u45 45) u112 112),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),Z6034,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3317,Z6864,Z3317,Z3317⟩⟩,⟨⟨Z573,(R Z4715 u53 53),Z573,Z573⟩,⟨(R Z1340 u94 94),(R Z5413 u53 53),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R u107 Z2241 107) u123 123),(R u61 (R Z6311 u28 28) 61),(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨Z3519,(R Z7043 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z35,Z3829,(R Z7297 u28 28),Z35⟩,⟨Z775,(R Z4899 u53 53),Z775,Z775⟩,⟨(R u65 Z1692 65),(R (R Z5687 u100 100) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2693 116),Z6670,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z298,(R Z4226 u112 112),(R Z7589 u28 28),Z298⟩,⟨(R u84 Z945 84),(R Z5043 u53 53),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1919,(R Z5841 u112 112),Z1919,Z1919⟩,⟨Z2914,Z6798,Z2914,Z2914⟩⟩,⟨⟨Z472,(R Z4537 u53 53),Z7829,Z472⟩,⟨(R u71 Z1169 71),(R Z5320 u112 112),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2052,Z6082,Z2052,Z2052⟩,⟨Z3357,Z6905,Z3357,Z3357⟩⟩,⟨⟨Z593,(R Z4772 u100 100),Z593,Z593⟩,⟨Z1426,(R (R Z5484 u45 45) u53 53),Z1426,Z1426⟩,⟨(R (R Z2294 u100 100) u112 112),Z6366,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3569,Z7100,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3895,Z7398,(R u65 Z69 65)⟩,⟨(R Z808 u112 112),Z4942,(R Z808 u112 112),(R Z808 u112 112)⟩,⟨Z1732,Z5715,Z1732,Z1732⟩,⟨Z2764,Z6724,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z331 71),(R Z4285 u112 112),Z7667,(R u71 Z331 71)⟩,⟨(R u84 Z1017 84),Z5212,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1954,(R u61 (R Z5915 u28 28) 61),Z1954,Z1954⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6819 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z490,(R (R Z4621 u45 45) u112 112),Z490,Z490⟩,⟨(R u84 Z1215 84),(R (R Z5359 u53 53) u100 100),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6142,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3422,Z6938,Z3422,Z3422⟩⟩,⟨⟨(R u93 Z641 93),(R Z4795 u53 53),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1490 93),(R Z5596 u100 100),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R u127 (R u107 Z2444 107) 127),Z6430,(R u127 (R u107 Z2444 107) 127),(R u127 (R u107 Z2444 107) 127)⟩,⟨Z3642,Z7146,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4021 u112 112),Z7440,(R Z164 u20 20)⟩,⟨Z869,Z4988,Z869,Z869⟩,⟨Z1771,Z5750,Z1771,Z1771⟩,⟨Z2821,Z6747,Z2821,Z2821⟩⟩,⟨⟨(R u71 Z363 71),(R Z4355 u53 53),(R Z7735 u28 28),(R u71 Z363 71)⟩,⟨Z1079,(R (R Z5254 u53 53) u100 100),Z1079,Z1079⟩,⟨(R u7 Z1987 7),(R Z5990 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R Z6843 u28 28),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126)⟩⟩,⟨⟨Z540,(R (R Z4658 u53 53) u112 112),Z540,Z540⟩,⟨(R u121 Z1276 121),(R (R Z5390 u45 45) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u110 110),Z6214,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3456,Z6985,Z3456,Z3456⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z4841 u45 45) u100 100),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u127 Z1586 127),(R Z5626 u45 45),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2547 121),(R u61 (R Z6539 u28 28) 61),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3677,Z7198,Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3778,Z7266,(R u65 Z22 65)⟩,⟨(R u71 Z745 71),(R Z4877 u45 45),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1649,(R Z5661 u100 100),Z1649,Z1649⟩,⟨(R (R (R Z2635 u49 49) u52 52) u59 59),Z6618,(R (R (R Z2635 u49 49) u52 52) u59 59),(R (R (R Z2635 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z286,Z4111,Z7515,Z286⟩,⟨Z907,Z5018,Z907,Z907⟩,⟨(R Z1844 u52 52),(R (R Z5820 u45 45) u112 112),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u127 Z2869 127),Z6782,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z436,(R (R Z4486 u100 100) u112 112),Z7776,Z436⟩,⟨Z1129,(R Z5290 u45 45),Z1129,Z1129⟩,⟨Z2033,(R u61 Z6043 61),Z2033,Z2033⟩,⟨Z3325,Z6870,Z3325,Z3325⟩⟩,⟨⟨Z577,Z4735,Z577,Z577⟩,⟨(R (R (R Z1365 u25 25) u28 28) u59 59),Z5437,(R (R (R Z1365 u25 25) u28 28) u59 59),(R (R (R Z1365 u25 25) u28 28) u59 59)⟩,⟨Z2255,(R u61 Z6323 61),Z2255,Z2255⟩,⟨Z3530,Z7049,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3854,Z7325,(R u1 Z39 1)⟩,⟨Z783,(R Z4925 u100 100),Z783,Z783⟩,⟨(R u65 Z1700 65),(R (R Z5694 u53 53) u100 100),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2703 116),Z6686,(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4239 u53 53),Z7598,(R u7 Z317 7)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R Z5051 u53 53),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1923,(R Z5850 u112 112),Z1923,Z1923⟩,⟨(R u116 Z2921 116),Z6802,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z478,(R Z4558 u45 45),Z478,Z478⟩,⟨Z1182,Z5342,Z1182,Z1182⟩,⟨Z2059,Z6090,Z2059,Z2059⟩,⟨Z3375,Z6911,Z3375,Z3375⟩⟩,⟨⟨Z597,(R Z4777 u112 112),Z597,Z597⟩,⟨(R u84 Z1431 84),(R (R Z5490 u53 53) u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2339,Z6378,Z2339,Z2339⟩,⟨Z3579,Z7113,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z88,Z3931,Z7402,Z88⟩,⟨(R u1 Z814 1),(R Z4948 u53 53),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,(R Z5729 u45 45),Z1755,Z1755⟩,⟨(R Z2770 u125 125),Z6730,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4298 u53 53),(R Z7689 u28 28),(R u7 Z335 7)⟩,⟨Z1050,Z5236,Z1050,Z1050⟩,⟨Z1962,(R u61 Z5943 61),Z1962,Z1962⟩,⟨Z3071,Z6824,Z3071,Z3071⟩⟩,⟨⟨Z496,(R Z4627 u45 45),Z496,Z496⟩,⟨Z1222,(R Z5365 u45 45),Z1222,Z1222⟩,⟨(R u121 Z2128 121),(R u61 Z6151 61),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3428,Z6942,Z3428,Z3428⟩⟩,⟨⟨Z653,(R Z4806 u112 112),Z653,Z653⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5602,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2463,(R u61 Z6471 61),Z2463,Z2463⟩,⟨Z3649,Z7154,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z189 u100 100),Z4026,(R Z7447 u28 28),(R Z189 u100 100)⟩,⟨Z883,(R (R Z4994 u45 45) u100 100),Z883,Z883⟩,⟨(R Z1790 u43 43),(R Z5765 u45 45),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R Z2848 u53 53),Z6753,(R Z2848 u53 53),(R Z2848 u53 53)⟩⟩,⟨⟨(R u71 Z368 71),Z4430,(R Z7742 u28 28),(R u71 Z368 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5261 u112 112),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z5998,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z3257 127),Z6848,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z550,(R Z4667 u112 112),Z550,Z550⟩,⟨Z1288,(R Z5395 u45 45),Z1288,Z1288⟩,⟨(R u107 Z2216 107),(R u61 Z6247 61),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨Z3471,(R Z6995 u28 28),Z3471,Z3471⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4846 u100 100),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u93 Z1591 93),(R Z5632 u112 112),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2556,(R Z6550 u28 28),Z2556,Z2556⟩,⟨Z3692,(R Z7217 u28 28),Z3692,Z3692⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3715,Z7232,(R u1 Z7 1)⟩,⟨(R u7 Z714 7),Z4853,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u127 Z1598 127),Z5640,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2585 u49 49) u54 54) u58 58),Z6570,(R (R (R Z2585 u49 49) u54 54) u58 58),(R (R (R Z2585 u49 49) u54 54) u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4055,Z7454,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),(R Z5000 u100 100),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1819,(R Z5772 u112 112),Z1819,Z1819⟩,⟨Z2854,Z6760,Z2854,Z2854⟩⟩,⟨⟨(R u1 Z392 1),(R Z4453 u53 53),(R Z7749 u28 28),(R u1 Z392 1)⟩,⟨Z1109,Z5266,Z1109,Z1109⟩,⟨(R u71 Z2012 71),(R u61 Z6011 61),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 (R (R Z3263 u123 123) u125 125) 127),Z6856,(R u127 (R (R Z3263 u123 123) u125 125) 127),(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩⟩,⟨⟨Z559,Z4686,Z559,Z559⟩,⟨Z1317,(R Z5401 u112 112),Z1317,Z1317⟩,⟨(R u107 Z2224 107),(R u61 Z6275 61),(R u107 Z2224 107),(R u107 Z2224 107)⟩,⟨Z3498,Z7011,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3789,Z7273,(R u65 Z28 65)⟩,⟨Z754,(R (R Z4885 u53 53) u112 112),Z754,Z754⟩,⟨(R Z1656 u94 94),(R Z5669 u100 100),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u116 Z2645 116),Z6638,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z291,Z4210,Z7532,Z291⟩,⟨Z917,(R Z5033 u45 45),Z917,Z917⟩,⟨Z1900,(R Z5826 u45 45),Z1900,Z1900⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6787,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z456,(R Z4503 u100 100),Z7799,Z456⟩,⟨(R u7 Z1141 7),(R Z5299 u53 53),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2042,(R Z6062 u28 28),Z2042,Z2042⟩,⟨Z3335,Z6878,Z3335,Z3335⟩⟩,⟨⟨Z583,(R Z4744 u112 112),Z583,Z583⟩,⟨(R Z1391 u123 123),(R Z5452 u100 100),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2260,(R u61 Z6335 61),Z2260,Z2260⟩,⟨Z3546,(R Z7072 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3862,(R Z7356 u28 28),(R u1 Z45 1)⟩,⟨Z795,Z4931,Z795,Z795⟩,⟨Z1712,(R Z5705 u100 100),Z1712,Z1712⟩,⟨Z2748,Z6716,Z2748,Z2748⟩⟩,⟨⟨(R u71 Z322 71),Z4263,Z7613,(R u71 Z322 71)⟩,⟨(R u84 Z1007 84),(R Z5200 u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1937,(R Z5864 u53 53),Z1937,Z1937⟩,⟨(R u121 Z2951 121),Z6810,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z483,Z4567,Z483,Z483⟩,⟨(R Z1203 u20 20),Z5349,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2080 u112 112),Z6114,(R Z2080 u112 112),(R Z2080 u112 112)⟩,⟨Z3386,Z6925,Z3386,Z3386⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z4786,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨(R u84 Z1438 84),(R Z5587 u100 100),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2347 u125 125),Z6398,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3613,(R Z7131 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3988,(R Z7413 u28 28),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z849 65),Z4963,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1760 u100 100),(R Z5739 u53 53),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u126 Z2807 126),Z6737,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4304,Z7698,(R u7 Z340 7)⟩,⟨(R u93 Z1058 93),(R Z5243 u53 53),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R Z1972 u110 110),(R u61 Z5963 61),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u116 Z3114 116),Z6833,(R u116 Z3114 116),(R u116 Z3114 116)⟩⟩,⟨⟨(R Z519 u43 43),(R Z4643 u45 45),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u84 Z1227 84),Z5371,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2160 u41 41) u58 58),Z6190,(R (R Z2160 u41 41) u58 58),(R (R Z2160 u41 41) u58 58)⟩,⟨Z3443,Z6971,Z3443,Z3443⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4831 u112 112),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1574 u29 29),(R Z5610 u112 112),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2479 u64 64),Z6510,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3663,Z7164,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3759,(R Z7249 u28 28),(R u1 Z15 1)⟩,⟨(R u7 Z723 7),(R Z4860 u45 45),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5648 u53 53),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2596,(R u61 Z6587 61),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4094 u112 112),Z7470,(R u71 (R u65 Z233 65) 71)⟩,⟨Z899,(R Z5008 u53 53),Z899,Z899⟩,⟨Z1825,(R Z5779 u53 53),Z1825,Z1825⟩,⟨(R u127 Z2860 127),Z6771,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u65 Z421 65),Z4462,(R Z7754 u28 28),(R u65 Z421 65)⟩,⟨Z1118,(R Z5273 u53 53),Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6026,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3301 126),Z6860,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R Z570 u28 28),Z4704,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1337 u94 94),Z5406,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R u107 Z2238 107) u123 123),(R u61 Z6299 61),(R (R u107 Z2238 107) u123 123),(R (R u107 Z2238 107) u123 123)⟩,⟨Z3505,Z7018,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3825,Z7283,(R u65 Z32 65)⟩,⟨Z770,Z4891,Z770,Z770⟩,⟨(R u1 Z1666 1),(R (R (R Z5683 u45 45) u53 53) u100 100),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2652,Z6654,Z2652,Z2652⟩⟩,⟨⟨Z295,Z4215,Z7548,Z295⟩,⟨(R Z938 u20 20),(R Z5039 u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1909,(R Z5835 u45 45),Z1909,Z1909⟩,⟨(R u116 Z2909 116),Z6795,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z467,(R Z4526 u112 112),Z7822,Z467⟩,⟨(R u71 Z1158 71),(R Z5308 u53 53),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2048,Z6074,Z2048,Z2048⟩,⟨Z3352,Z6894,Z3352,Z3352⟩⟩,⟨⟨Z588,Z4749,Z588,Z588⟩,⟨Z1423,Z5471,Z1423,Z1423⟩,⟨(R u107 Z2272 107),Z6358,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3564,Z7088,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3868,Z7377,(R u65 Z66 65)⟩,⟨Z805,Z4939,Z805,Z805⟩,⟨Z1724,Z5712,Z1724,Z1724⟩,⟨Z2757,(R Z6721 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),Z4273,Z7636,(R u71 Z328 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5205,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R (R Z1949 u46 46) u54 54),(R u61 Z5883 61),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2962 121),Z6814,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z487,Z4578,Z487,Z487⟩,⟨Z1210,(R (R Z5355 u45 45) u100 100),Z1210,Z1210⟩,⟨(R u121 Z2115 121),Z6134,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,Z6934,Z3413,Z3413⟩⟩,⟨⟨Z632,(R Z4791 u45 45),Z632,Z632⟩,⟨(R u93 Z1484 93),(R Z5592 u100 100),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u107 Z2440 107),Z6418,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3618,Z7138,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z159,Z4006,Z7428,Z159⟩,⟨(R u65 Z856 65),(R Z4983 u45 45),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1764 u100 100),Z5745,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R u126 Z2815 126),Z6742,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4322 u100 100),Z7714,(R u7 Z344 7)⟩,⟨Z1072,(R Z5248 u100 100),Z1072,Z1072⟩,⟨(R u7 Z1981 7),Z5978,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3200 126),(R Z6840 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u107 Z529 107),(R Z4651 u112 112),(R u107 Z529 107),(R u107 Z529 107)⟩,⟨(R u121 Z1270 121),(R Z5378 u53 53),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2166,Z6202,Z2166,Z2166⟩,⟨Z3452,Z6976,Z3452,Z3452⟩⟩,⟨⟨Z680,Z4836,Z680,Z680⟩,⟨(R u93 Z1581 93),Z5614,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2541 121),(R u61 Z6519 61),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3672,(R Z7192 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,Z7258,(R u65 Z19 65)⟩,⟨(R u71 Z739 71),Z4865,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1638,(R (R Z5656 u100 100) u112 112),Z1638,Z1638⟩,⟨Z2613,(R u61 Z6611 61),Z2613,Z2613⟩⟩,⟨⟨Z269,(R Z4106 u53 53),Z7494,Z269⟩,⟨(R u84 Z904 84),(R Z5014 u112 112),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1833,Z5786,Z1833,Z1833⟩,⟨(R u127 Z2865 127),Z6775,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4482 u45 45) u100 100),(R Z7765 u28 28),(R u65 Z428 65)⟩,⟨(R Z1126 u94 94),(R Z5286 u45 45),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2024,Z6038,Z2024,Z2024⟩,⟨Z3319,Z6865,Z3319,Z3319⟩⟩,⟨⟨Z574,Z4722,Z574,Z574⟩,⟨Z1341,Z5415,Z1341,Z1341⟩,⟨Z2242,(R u61 Z6315 61),Z2242,Z2242⟩,⟨Z3521,Z7045,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7300,(R u1 Z36 1)⟩,⟨Z777,Z4901,Z777,Z777⟩,⟨(R u65 Z1694 65),(R (R (R Z5689 u53 53) u100 100) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6674,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4227 u112 112),(R Z7590 u28 28),(R u7 Z314 7)⟩,⟨(R u84 Z947 84),Z5044,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1920,(R Z5845 u112 112),Z1920,Z1920⟩,⟨(R u116 Z2916 116),Z6799,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z473,(R Z4539 u53 53),Z7845,Z473⟩,⟨(R u71 Z1171 71),Z5321,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2053,(R u61 Z6083 61),Z2053,Z2053⟩,⟨Z3359,(R Z6907 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z594,Z4773,Z594,Z594⟩,⟨(R u84 Z1428 84),(R Z5485 u45 45),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2332,Z6370,Z2332,Z2332⟩,⟨Z3570,Z7102,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3915,Z7399,(R u65 Z70 65)⟩,⟨(R Z809 u112 112),(R Z4944 u45 45),(R Z809 u112 112),(R Z809 u112 112)⟩,⟨Z1743,(R (R Z5725 u45 45) u112 112),Z1743,Z1743⟩,⟨(R Z2766 u125 125),Z6725,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4287 u112 112),Z7668,(R u71 Z332 71)⟩,⟨Z1023,(R Z5214 u45 45),Z1023,Z1023⟩,⟨Z1956,(R u61 Z5923 61),Z1956,Z1956⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6821,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z491,(R (R Z4622 u45 45) u112 112),Z491,Z491⟩,⟨(R u84 Z1219 84),(R Z5360 u100 100),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R u61 Z6143 61),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3424,Z6939,Z3424,Z3424⟩⟩,⟨⟨(R u93 Z644 93),Z4796,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5598,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨(R u127 (R u107 Z2446 107) 127),Z6434,(R u127 (R u107 Z2446 107) 127),(R u127 (R u107 Z2446 107) 127)⟩,⟨Z3644,Z7147,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4022 u112 112),(R Z7444 u28 28),(R Z165 u20 20)⟩,⟨Z871,Z4989,Z871,Z871⟩,⟨(R Z1787 u43 43),(R (R Z5761 u45 45) u112 112),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2825,Z6749,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z364 71),Z4358,(R Z7736 u28 28),(R u71 Z364 71)⟩,⟨Z1082,(R Z5256 u100 100),Z1082,Z1082⟩,⟨(R u7 Z1990 7),(R u61 (R Z5991 u28 28) 61),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u127 Z3245 127),(R Z6844 u28 28),(R u127 Z3245 127),(R u127 Z3245 127)⟩⟩,⟨⟨Z546,(R (R Z4659 u53 53) u112 112),Z546,Z546⟩,⟨(R u121 Z1277 121),(R Z5391 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u110 110),Z6218,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3458,Z6987,Z3458,Z3458⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z4842 u100 100) u112 112),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u127 Z1588 127),(R (R Z5628 u45 45) u53 53),(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2548 121),(R Z6542 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3679,Z7208,Z3679,Z3679⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3780,Z7267,(R u65 Z23 65)⟩,⟨(R u71 Z746 71),(R (R Z4879 u45 45) u53 53),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1651,(R (R Z5664 u45 45) u100 100),Z1651,Z1651⟩,⟨(R (R (R Z2637 u49 49) u52 52) u59 59),Z6626,(R (R (R Z2637 u49 49) u52 52) u59 59),(R (R (R Z2637 u49 49) u52 52) u59 59)⟩⟩,⟨⟨Z287,Z4114,(R Z7523 u28 28),Z287⟩,⟨Z908,Z5019,Z908,Z908⟩,⟨Z1871,(R (R Z5821 u45 45) u112 112),Z1871,Z1871⟩,⟨Z2874,(R Z6783 u28 28),Z2874,Z2874⟩⟩,⟨⟨Z440,(R Z4490 u100 100),Z7777,Z440⟩,⟨(R u7 Z1132 7),(R Z5292 u112 112),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2035,Z6046,Z2035,Z2035⟩,⟨Z3326,Z6873,Z3326,Z3326⟩⟩,⟨⟨Z578,Z4738,Z578,Z578⟩,⟨Z1370,(R Z5439 u53 53),Z1370,Z1370⟩,⟨Z2256,Z6326,Z2256,Z2256⟩,⟨Z3531,Z7050,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3858,Z7327,(R u1 Z40 1)⟩,⟨Z784,Z4926,Z784,Z784⟩,⟨(R u65 Z1701 65),(R Z5696 u100 100),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6690,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u71 Z318 71),Z4243,Z7605,(R u71 Z318 71)⟩,⟨(R u84 Z1001 84),(R Z5052 u53 53),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1924,Z5855,Z1924,Z1924⟩,⟨(R u116 Z2922 116),Z6806,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩,⟨⟨Z479,(R Z4559 u45 45),Z479,Z479⟩,⟨Z1186,(R Z5344 u45 45),Z1186,Z1186⟩,⟨Z2072,Z6098,Z2072,Z2072⟩,⟨Z3378,Z6912,Z3378,Z3378⟩⟩,⟨⟨Z598,Z4778,Z598,Z598⟩,⟨(R u84 Z1434 84),(R Z5492 u112 112),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6382,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3606,Z7121,Z3606,Z3606⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z3947 u112 112),Z7403,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z823 1),Z4949,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1756,(R Z5730 u45 45),Z1756,Z1756⟩,⟨(R Z2771 u125 125),Z6731,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4299 u53 53),(R Z7690 u28 28),(R u7 Z336 7)⟩,⟨(R u93 Z1051 93),Z5237,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1963,Z5954,Z1963,Z1963⟩,⟨(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R Z6829 u28 28),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64),(R (R (R (R Z3092 u52 52) u58 58) u59 59) u64 64)⟩⟩,⟨⟨Z499,(R (R Z4634 u45 45) u53 53),Z499,Z499⟩,⟨Z1223,(R Z5366 u112 112),Z1223,Z1223⟩,⟨Z2136,Z6154,Z2136,Z2136⟩,⟨Z3434,(R Z6949 u28 28),Z3434,Z3434⟩⟩,⟨⟨Z654,(R Z4809 u53 53),Z654,Z654⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5604 u53 53),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2472,(R u61 (R Z6495 u28 28) 61),Z2472,Z2472⟩,⟨Z3651,Z7155,Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z194,Z4030,(R Z7448 u28 28),Z194⟩,⟨(R Z885 u20 20),(R (R Z4995 u100 100) u112 112),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1791 u43 43),(R Z5766 u45 45),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R Z2850 u63 63),(R Z6754 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R u71 Z369 71),Z4431,(R Z7743 u28 28),(R u71 Z369 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5262,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6002,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u127 (R (R Z3258 u123 123) u125 125) 127),Z6849,(R u127 (R (R Z3258 u123 123) u125 125) 127),(R u127 (R (R Z3258 u123 123) u125 125) 127)⟩⟩,⟨⟨Z551,Z4676,Z551,Z551⟩,⟨(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R Z5397 u112 112),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58),(R (R (R (R Z1310 u25 25) u28 28) u30 30) u58 58)⟩,⟨(R u107 Z2217 107),(R u61 (R Z6255 u28 28) 61),(R u107 Z2217 107),(R u107 Z2217 107)⟩,⟨Z3472,(R Z6996 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z705,(R Z4847 u100 100),Z705,Z705⟩,⟨(R u127 (R u93 Z1592 93) 127),(R (R Z5634 u53 53) u112 112),(R u127 (R u93 Z1592 93) 127),(R u127 (R u93 Z1592 93) 127)⟩,⟨Z2560,(R u61 (R Z6551 u28 28) 61),Z2560,Z2560⟩,⟨Z3696,Z7219,Z3696,Z3696⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35950 ok35950)
