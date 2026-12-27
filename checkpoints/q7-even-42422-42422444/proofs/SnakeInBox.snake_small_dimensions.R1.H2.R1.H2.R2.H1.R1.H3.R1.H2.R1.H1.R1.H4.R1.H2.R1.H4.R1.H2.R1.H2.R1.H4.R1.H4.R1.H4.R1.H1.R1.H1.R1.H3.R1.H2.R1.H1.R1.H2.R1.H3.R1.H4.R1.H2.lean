import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1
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
private def s27809 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1867915) (lf 90117) (lf 90117)) (node (lf 15235113123) (lf 116561655005256) (lf 15235113123) (lf 15235113123)) (node (lf 125908377182403) (lf 1103509464806129726) (lf 125908377182403) (lf 125908377182403)) (lf 136904835899593)) (node (node (lf 1155211) (lf 123155503644696) (lf 1155211) (lf 1155211)) (node (lf 10994520702000933650442) (lf 1035944470984310868) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 114912724082829) (lf 8559955859918876213260) (lf 114912724082829) (lf 114912724082829)) (lf 1121531563521933496)) (node (node (lf 14161207443) (lf 105565196386356) (lf 14161207443) (lf 14161207443)) (node (lf 169328347856932) (lf 1130488178260787212) (lf 169328347856932) (lf 169328347856932)) (node (lf 6376054807) (lf 8560226109981379395658) (lf 6376054807) (lf 6376054807)) (lf 3195163)) (node (node (lf 10671579283) (lf 136351656640566) (lf 10671579283) (lf 10671579283)) (node (lf 12953559213) (lf 1103496268921569316) (lf 12953559213) (lf 12953559213)) (lf 105785658228184424395685918) (lf 3391859))) (node (node (node (lf 1204363) (lf 918833290231054360) (lf 1204363) (lf 1204363)) (node (lf 15369281669) (lf 1035953272043389000) (lf 15369281669) (lf 15369281669)) (node (lf 8412670172896167501956) (lf 1103512764549021776) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 7449747505)) (node (node (lf 139275) (lf 125356540788790) (lf 139275) (lf 139275)) (node (lf 846773498580074636) (lf 14630764634) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1712335) (lf 882806692101259286) (lf 1712335) (lf 1712335)) (lf 1720444884563640382)) (node (node (lf 14295408787) (lf 15302295604) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 1130488178797658132) (lf 101717107859607) (lf 101717107859607)) (lf 6510256201) (lf 3309867)) (node (node (lf 1810573) (lf 8265096210403906191418) (lf 1810573) (lf 1810573)) (node (lf 106115691405495) (lf 1103509463195516966) (lf 106115691405495) (lf 106115691405495)) (lf 15101321425) (lf 94568201674776))) (node (node (node (lf 4630683653) (lf 864774699795087384) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 1035945575730430038) (lf 15503646887) (lf 15503646887)) (node (lf 44535120437257) (lf 828753600028393480) (lf 44535120437257) (lf 44535120437257)) (lf 2056403)) (node (node (lf 1695883) (lf 119860459044954) (lf 1695883) (lf 1695883)) (node (lf 11745452199) (lf 1103458883646619656) (lf 11745452199) (lf 11745452199)) (node (lf 114912724066449) (lf 936849888569327652) (lf 114912724066449) (lf 114912724066449)) (lf 3449251)) (node (node (lf 100615582834835) (lf 8043645207327418089526) (lf 100615582834835) (lf 100615582834835)) (node (lf 136902151184567) (lf 1130494776001740822) (lf 136902151184567) (lf 136902151184567)) (lf 1558297154224275482) (lf 3408193)) (node (node (lf 14966579355) (lf 12483280954) (lf 14966579355) (lf 14966579355)) (node (lf 106115691421881) (lf 1103486374122078256) (lf 106115691421881) (lf 106115691421881)) (lf 1099005867797004484) (lf 12214255627))) (node (node (node (lf 40133852274697) (lf 8265096191712208519192) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637880997) (lf 8265105231896812109908) (lf 15637880997) (lf 15637880997)) (node (lf 128106595131529) (lf 8191291192222633558024) (lf 128106595131529) (lf 128106595131529)) (lf 8523800631)) (node (node (lf 1187977) (lf 14631141466) (lf 1187977) (lf 1187977)) (node (lf 864788446912544912) (lf 138001058430984) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14430134467) (lf 1044939579503476798) (lf 14430134467) (lf 14430134467)) (lf 3244303)) (node (node (lf 10268893333) (lf 954863185017077814) (lf 10268893333) (lf 10268893333)) (node (lf 1414164371814629418) (lf 1103478676064174106) (lf 1414164371814629418) (lf 1414164371814629418)) (lf 15101305037) (lf 3178841)) (node (node (lf 15100747921) (lf 1008911878103760960) (lf 15100747921) (lf 15100747921)) (node (lf 14161584323) (lf 134703731900490) (lf 14161584323) (lf 14161584323)) (lf 15504007335) (lf 1671307)))) (node (node (node (node (lf 286727) (lf 1032203) (lf 286727) (lf 286727)) (node (lf 1315079680977813508) (lf 8265105225299742343240) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 125908377215173) (lf 1103496271069052996) (lf 125908377215173) (lf 125908377215173)) (lf 1117020816129425608)) (node (node (lf 1155085) (lf 15302066200) (lf 1155085) (lf 1155085)) (node (lf 783720904639398026) (lf 119861129461846) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 990906280989769924) (lf 828744804740546580) (lf 990906280989769924) (lf 990906280989769924)) (lf 2105595)) (node (node (lf 1220629) (lf 9150485879449511854132) (lf 1220629) (lf 1220629)) (node (lf 9002857885867424759956) (lf 134702523580428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 16577650839) (lf 3195173)) (node (node (lf 14698373275) (lf 7896071256936496496698) (lf 14698373275) (lf 14698373275)) (node (lf 1548461) (lf 1130496976098770982) (lf 1548461) (lf 1548461)) (lf 123710025162911) (lf 3424633))) (node (node (node (lf 1597587) (lf 6863008534118911098904) (lf 1597587) (lf 1597587)) (node (lf 125906229436549) (lf 126457259802696) (lf 125906229436549) (lf 125906229436549)) (node (lf 15503843529) (lf 1130534363252768862) (lf 15503843529) (lf 15503843529)) (lf 7047094321)) (node (node (lf 253963) (lf 1008908582655885370) (lf 253963) (lf 253963)) (node (lf 4228259887) (lf 125359358984288) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1071957876451164182) (lf 14966972619) (lf 14966972619)) (lf 17249018049)) (node (node (lf 12147925125) (lf 12080627764) (lf 12147925125) (lf 12147925125)) (node (lf 105015642742935) (lf 1130500273425743892) (lf 105015642742935) (lf 105015642742935)) (lf 5704851481) (lf 3309873)) (node (node (lf 2080595991) (lf 117660227125306) (lf 2080595991) (lf 2080595991)) (node (lf 105015911309487) (lf 1130500274902138922) (lf 105015911309487) (lf 105015911309487)) (lf 1153045214564942032) (lf 83572212875288))) (node (node (node (lf 11074084997) (lf 8043681219631762702360) (lf 11074084997) (lf 11074084997)) (node (lf 11208532105) (lf 14631403610) (lf 11208532105) (lf 11208532105)) (node (lf 7047094345) (lf 882806691161735176) (lf 7047094345) (lf 7047094345)) (lf 1728691)) (node (node (lf 927837191354318986) (lf 13691617406) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16040452263) (lf 1130485978969063432) (lf 16040452263) (lf 16040452263)) (node (lf 8265082710607389065360) (lf 882806693175001126) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227913)) (node (node (lf 118209782145171) (lf 9150449851752004452406) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953526453) (lf 134702523662358) (lf 12953526453) (lf 12953526453)) (lf 122610245066907) (lf 3547567)) (node (node (lf 1302681) (lf 9150485886046581620800) (lf 1302681) (lf 1302681)) (node (lf 141300197744825) (lf 1130514568956166192) (lf 141300197744825) (lf 141300197744825)) (lf 1099005867796758692) (lf 981886982677020730))) (node (node (node (lf 9740205143286557491204) (lf 954846692342661144) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15637815433) (lf 963886876946251860) (lf 15637815433) (lf 15637815433)) (node (lf 1486230763019452426) (lf 5534689831825006821388) (lf 1486230763019452426) (lf 1486230763019452426)) (lf 16712130743)) (node (node (lf 1712273) (lf 1117015864433901664) (lf 1712273) (lf 1712273)) (node (lf 3959873587) (lf 1103492968507588616) (lf 3959873587) (lf 3959873587)) (node (lf 8043744303020015894674) (lf 1071964475802632260) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3178773)) (node (node (lf 12416393367) (lf 963870384271835190) (lf 12416393367) (lf 12416393367)) (node (lf 105015911211163) (lf 1130507970409906202) (lf 105015911211163) (lf 105015911211163)) (lf 1810637) (lf 3211615)) (node (node (lf 1335331) (lf 125357211500608) (lf 1335331) (lf 1335331)) (node (lf 1859779) (lf 134705074077790) (lf 1859779) (lf 1859779)) (lf 9076870068535266394278) (lf 125358553333767)))) (node (node (node (node (lf 286739) (lf 954857689203769368) (lf 286739) (lf 286739)) (node (lf 99517413499043) (lf 963880279876485192) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111747289221) (lf 1130517869235929162) (lf 117111747289221) (lf 117111747289221)) (lf 16040902830)) (node (node (lf 11611021453) (lf 136349643374616) (lf 11611021453) (lf 11611021453)) (node (lf 97318390292645) (lf 9150593984532266614870) (lf 97318390292645) (lf 97318390292645)) (node (lf 1695823) (lf 936849887495585812) (lf 1695823) (lf 1695823)) (lf 2105565)) (node (node (lf 46732801155093) (lf 116560312827956) (lf 46732801155093) (lf 46732801155093)) (node (lf 1499191) (lf 1130514566540247052) (lf 1499191) (lf 1499191)) (lf 8120885333) (lf 3211559)) (node (node (lf 1269901) (lf 105565599039546) (lf 1269901) (lf 1269901)) (node (lf 69823350956091) (lf 138001058676774) (lf 69823350956091) (lf 69823350956091)) (lf 8265145767599913156766) (lf 3187075))) (node (node (node (lf 872488965) (lf 819738703521300504) (lf 872488965) (lf 872488965)) (node (lf 10847144907794593103878) (lf 1117002667207360584) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 117661570236610) (lf 828743704423596040) (lf 117661570236610) (lf 117661570236610)) (lf 2007267)) (node (node (lf 647215) (lf 1008911881190768704) (lf 647215) (lf 647215)) (node (lf 7449468971) (lf 15436906598) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 936849887898239002) (lf 16040845519) (lf 16040845519)) (lf 3187075)) (node (node (lf 1237015) (lf 8043618185729653817398) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925142) (lf 1130514567077117972) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 8120967193) (lf 3424567)) (node (node (lf 6375596055) (lf 981886981804605498) (lf 6375596055) (lf 6375596055)) (node (lf 864796144299327646) (lf 1130514568553513002) (lf 864796144299327646) (lf 864796144299327646)) (lf 15369789635) (lf 116559776407636))) (node (node (node (lf 13221601413) (lf 9150485864056349065240) (lf 13221601413) (lf 13221601413)) (node (lf 15637815463) (lf 1117015866581385312) (lf 15637815463) (lf 15637815463)) (node (lf 14027399365) (lf 1071957875511640072) (lf 14027399365) (lf 14027399365)) (lf 2007253)) (node (node (lf 5435957261) (lf 1117009267364134996) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381430800) (lf 1130493675550572552) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1008921229187940496) (lf 1044936279760633894) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 3178765)) (node (node (lf 963870386017198226) (lf 109963377180726) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 16711622837) (lf 1130514567211335702) (lf 16711622837) (lf 16711622837)) (lf 9224371956933029675162) (lf 3260741)) (node (node (lf 15100797081) (lf 9150539929242110165056) (lf 15100797081) (lf 15100797081)) (node (lf 12953526449) (lf 1130525564072607792) (lf 12953526449) (lf 12953526449)) (lf 61029808365607) (lf 1116994971498381370))) (node (node (node (lf 10268844169) (lf 117657945423896) (lf 10268844169) (lf 10268844169)) (node (lf 1044931881714614408) (lf 123159530176596) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 120410416455883) (lf 6272559594774731063308) (lf 120410416455883) (lf 120410416455883)) (lf 1117028512710705334)) (node (node (lf 1812111379) (lf 15302230142) (lf 1812111379) (lf 1812111379)) (node (lf 12148170899) (lf 1130525561388253192) (lf 12148170899) (lf 12148170899)) (node (lf 117112149942421) (lf 1071971072872398928) (lf 117112149942421) (lf 117112149942421)) (lf 3326229)) (node (node (lf 12416393353) (lf 1026943872557383734) (lf 12416393353) (lf 12416393353)) (node (lf 9224227824150619963546) (lf 1103509462390210586) (lf 9224227824150619963546) (lf 9224227824150619963546)) (lf 69825498701911) (lf 3342687)) (node (node (lf 11208532131) (lf 963882483865796680) (lf 11208532131) (lf 11208532131)) (node (lf 11953868501719538221060) (lf 134706147819630) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 8121032777) (lf 14362435670)))) (node (node (node (node (lf 1138821) (lf 125355869536280) (lf 1138821) (lf 1138821)) (node (lf 11611185285) (lf 1026943873765343304) (lf 11611185285) (lf 11611185285)) (node (lf 7822338331541218279556) (lf 1130534361910591562) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 909393)) (node (node (lf 13758472325) (lf 900819992575541302) (lf 13758472325) (lf 13758472325)) (node (lf 846773498580123812) (lf 125358687895638) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989323) (lf 8781695095570539806740) (lf 6375989323) (lf 6375989323)) (lf 1810621)) (node (node (lf 10268876947) (lf 981883683269722164) (lf 10268876947) (lf 10268876947)) (node (lf 11437512780695877238806) (lf 1103509461450686476) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6510272537) (lf 3162411)) (node (node (lf 1220749) (lf 8265042167208377647162) (lf 1220749) (lf 1220749)) (node (lf 69823216705591) (lf 1130514568285077542) (lf 69823216705591) (lf 69823216705591)) (lf 1004422578034032798) (lf 3383707))) (node (node (node (lf 1409392645) (lf 102264782405656) (lf 1409392645) (lf 1409392645)) (node (lf 12282290339) (lf 14228750420) (lf 12282290339) (lf 12282290339)) (node (lf 126458200178882) (lf 828747002958528520) (lf 126458200178882) (lf 126458200178882)) (lf 2023651)) (node (node (lf 1433745) (lf 954873083708735560) (lf 1433745) (lf 1433745)) (node (lf 11879702699) (lf 1867902) (lf 11879702699) (lf 11879702699)) (node (lf 114912858317001) (lf 8560172040397571784730) (lf 114912858317001) (lf 114912858317001)) (lf 3260675)) (node (node (lf 84023517438318590189256710) (lf 9150422830154240180278) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 106115288719541) (lf 1130531059751780372) (lf 106115288719541) (lf 106115288719541)) (lf 12691900407449786056728) (lf 3244351)) (node (node (lf 1564831) (lf 15302344762) (lf 1564831) (lf 1564831)) (node (lf 1581121) (lf 1130531061228175402) (lf 1581121) (lf 1581121)) (lf 1035953273856082082) (lf 1409163))) (node (node (node (lf 7231862348606289805445) (lf 1008918476918358040) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12416589989) (lf 136354744336504) (lf 12416589989) (lf 12416589989)) (node (lf 14027399305) (lf 8191237149027105013768) (lf 14027399305) (lf 14027399305)) (lf 8121147495)) (node (node (lf 9731940489) (lf 14362706006) (lf 9731940489) (lf 9731940489)) (node (lf 12953460909) (lf 1130496974085505032) (lf 12953460909) (lf 12953460909)) (node (lf 14698586323) (lf 8560226095687728234544) (lf 14698586323) (lf 14698586323)) (lf 3293453)) (node (node (lf 13745439023113) (lf 13691699254) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711622809) (lf 1103509462121775126) (lf 16711622809) (lf 16711622809)) (lf 14832853205) (lf 3244363)) (node (node (lf 1843353) (lf 119859653066816) (lf 1843353) (lf 1843353)) (node (lf 1597507) (lf 1130534360165761072) (lf 1597507) (lf 1597507)) (lf 131407277777063) (lf 12886040640))) (node (node (node (lf 106507) (lf 1026940572009185304) (lf 106507) (lf 106507)) (node (lf 1400875) (lf 15302557780) (lf 1400875) (lf 1400875)) (node (lf 927853687049044106) (lf 7231790286609372577804) (lf 927853687049044106) (lf 927853687049044106)) (lf 141303956185273)) (node (node (lf 12013707411) (lf 136350985601144) (lf 12013707411) (lf 12013707411)) (node (lf 12550824099) (lf 1130534357481406472) (lf 12550824099) (lf 12550824099)) (node (lf 1098995421161226388) (lf 8560199085085080240196) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3277079)) (node (node (lf 10404224882845061103626) (lf 1117018064128245814) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 12685107381) (lf 134702523777060) (lf 12685107381) (lf 12685107381)) (lf 69825364451407) (lf 3309929)) (node (node (lf 11476983971) (lf 1117004871196672072) (lf 11476983971) (lf 11476983971)) (node (lf 117111478853827) (lf 1130514569895690302) (lf 117111478853827) (lf 117111478853827)) (lf 15638257893) (lf 119856096591962))))) (node (node (node (node (node (lf 155653) (lf 136354743648267) (lf 155653) (lf 155653)) (node (lf 8338730055520019054755) (lf 9150539933640156676168) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111747322053) (lf 1130531062570352702) (lf 117111747322053) (lf 117111747322053)) (lf 16712016101)) (node (node (lf 1269899) (lf 9150593950447406153752) (lf 1269899) (lf 1269899)) (node (lf 102816082665643) (lf 136353669906516) (lf 102816082665643) (lf 102816082665643)) (node (lf 121509793849541) (lf 8781316788803793485836) (lf 121509793849541) (lf 121509793849541)) (lf 1153058410180968632)) (node (node (lf 12013756563) (lf 7822320306140008218676) (lf 12013756563) (lf 12013756563)) (node (lf 169328347856916) (lf 1130496974353940492) (lf 169328347856916) (lf 169328347856916)) (node (lf 14967038163) (lf 8781587038866296668234) (lf 14967038163) (lf 14967038163)) (lf 3244315)) (node (node (lf 12550660251) (lf 12214845494) (lf 12550660251) (lf 12550660251)) (node (lf 1581245) (lf 1103509463061299236) (lf 1581245) (lf 1581245)) (lf 105785658223678075989245982) (lf 3252619))) (node (node (node (lf 1335435) (lf 1026919681287946264) (lf 1335435) (lf 1335435)) (node (lf 99517413499013) (lf 15302459464) (lf 99517413499013) (lf 99517413499013)) (node (lf 14430052547) (lf 1130534362313244752) (lf 14430052547) (lf 14430052547)) (lf 860241)) (node (node (lf 253969) (lf 12215222326) (lf 253969) (lf 253969)) (node (lf 1433647) (lf 1035953273654001760) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 936849887629803542) (lf 14966989007) (lf 14966989007)) (lf 1720444884563509310)) (node (node (lf 12147957909) (lf 1117018063994028084) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 1103472078591655956) (lf 135802102669463) (lf 135802102669463)) (lf 8120967253) (lf 3178801)) (node (node (lf 14832279693) (lf 1026937275755954234) (lf 14832279693) (lf 14832279693)) (node (lf 106115691405487) (lf 1130531060959739942) (lf 106115691405487) (lf 106115691405487)) (lf 17248821471) (lf 981868290979348504))) (node (node (node (lf 4630814725) (lf 918844285347495960) (lf 4630814725) (lf 4630814725)) (node (lf 1035927981531652258) (lf 14362968150) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7047028805) (lf 7674638242969750470664) (lf 7047028805) (lf 7047028805)) (lf 2056371)) (node (node (lf 1433759) (lf 123158993928288) (lf 1433759) (lf 1433759)) (node (lf 12819226795) (lf 1130480481410842632) (lf 12819226795) (lf 12819226795)) (node (lf 123709085556881) (lf 828755801064947750) (lf 123709085556881) (lf 123709085556881)) (lf 3383707)) (node (node (lf 118207768879251) (lf 8265006136212335362102) (lf 118207768879251) (lf 118207768879251)) (node (lf 12416639129) (lf 1130496975025029142) (lf 12416639129) (lf 12416639129)) (lf 122610379350219) (lf 3440961)) (node (node (lf 12819095703) (lf 1116994970625966138) (lf 12819095703) (lf 12819095703)) (node (lf 12953575613) (lf 1130507971886301232) (lf 12953575613) (lf 12953575613)) (lf 1099005867797004452) (lf 12214951990))) (node (node (node (lf 9739988966106397196292) (lf 1026937273474252824) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 1026938377012428884) (lf 15637717129) (lf 15637717129)) (node (lf 1044949476249731208) (lf 8560226073697495678984) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 7986667575)) (node (node (lf 11879456905) (lf 1117012565899018330) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 1103486371437723656) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1071961177267748926) (lf 14430134419) (lf 14430134419)) (lf 3260687)) (node (node (lf 84122774184073) (lf 8265105215404137693238) (lf 84122774184073) (lf 84122774184073)) (node (lf 1414164371814629402) (lf 1130500273828397082) (lf 1414164371814629402) (lf 1414164371814629402)) (lf 1843421) (lf 3277145)) (node (node (lf 15101075609) (lf 1035953271506518080) (lf 15101075609) (lf 15101075609)) (node (lf 15235326147) (lf 138002266783818) (lf 15235326147) (lf 15235326147)) (lf 16577847527) (lf 136353133191288)))) (node (node (node (node (lf 548871) (lf 1138814) (lf 548871) (lf 548871)) (node (lf 11611185315) (lf 1026938376207122504) (lf 11611185315) (lf 11611185315)) (node (lf 117111478853765) (lf 1103509465208782916) (lf 117111478853765) (lf 117111478853765)) (lf 1957999)) (node (node (lf 1206973497100812292) (lf 1117018062114979864) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 837765199746654346) (lf 981902374967394390) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 990906280989769868) (lf 7010438369321756573716) (lf 990906280989769868) (lf 990906280989769868)) (lf 2056413)) (node (node (lf 29138736029715) (lf 13691682868) (lf 29138736029715) (lf 29138736029715)) (node (lf 9002839869819446395028) (lf 138001058463756) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1108007568553951382) (lf 3227941)) (node (node (lf 120409073868947) (lf 8043645209526441345082) (lf 120409073868947) (lf 120409073868947)) (node (lf 1564735) (lf 1103478676869480486) (lf 1564735) (lf 1564735)) (lf 122610245099727) (lf 3449251))) (node (node (node (lf 1597603) (lf 7084369463003828371480) (lf 1597603) (lf 1597603)) (node (lf 8412526040113556504708) (lf 1035937873914544200) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503909065) (lf 1103512766159634536) (lf 15503909065) (lf 15503909065)) (lf 1666396739890462770)) (node (node (lf 253959) (lf 12483657786) (lf 253959) (lf 253959)) (node (lf 7449485359) (lf 1035951068054077536) (lf 7449485359) (lf 7449485359)) (node (lf 16040714443) (lf 7674701301061115166742) (lf 16040714443) (lf 16040714443)) (lf 17248821441)) (node (node (lf 14295408773) (lf 7084387493895012302902) (lf 14295408773) (lf 14295408773)) (node (lf 135802505322647) (lf 134702523645972) (lf 135802505322647) (lf 135802505322647)) (lf 8120868889) (lf 3375413)) (node (node (lf 4228112411) (lf 963872583295090746) (lf 4228112411) (lf 4228112411)) (node (lf 105015911309471) (lf 138001058709546) (lf 105015911309471) (lf 105015911309471)) (lf 6913024067) (lf 100067101990966))) (node (node (node (lf 13221568645) (lf 8265042148516679974936) (lf 13221568645) (lf 13221568645)) (node (lf 15637733541) (lf 119860458668122) (lf 15637733541) (lf 15637733541)) (node (lf 5436416009) (lf 909828288926007304) (lf 5436416009) (lf 5436416009)) (lf 9224480056518695862450)) (node (node (lf 1187857) (lf 963886880033259604) (lf 1187857) (lf 1187857)) (node (lf 16040583343) (lf 1103466580228128776) (lf 16040583343) (lf 16040583343)) (node (lf 941365585509941392) (lf 909828290939273254) (lf 941365585509941392) (lf 941365585509941392)) (lf 3260681)) (node (node (lf 118209782210711) (lf 864791192469504054) (lf 118209782210711) (lf 118209782210711)) (node (lf 106115288703129) (lf 138001058545686) (lf 106115288703129) (lf 106115288703129)) (lf 122610245001371) (lf 3178821)) (node (node (lf 1581215) (lf 1008918479602712640) (lf 1581215) (lf 1581215)) (node (lf 12953575601) (lf 1103496269726875696) (lf 12953575601) (lf 12953575601)) (lf 1892455) (lf 1008908580441292858))) (node (node (node (lf 9740205143287027277830) (lf 8043744270026546003992) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 15637880969) (lf 9150566961834990714964) (lf 15637880969) (lf 15637880969)) (node (lf 1486237360290619402) (lf 5682263784414951669772) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 16577781975)) (node (node (lf 14027202705) (lf 123156846067808) (lf 14027202705) (lf 14027202705)) (node (lf 12282405043) (lf 1130514566271811592) (lf 12282405043) (lf 12282405043)) (node (lf 1744981) (lf 936859785516154954) (lf 1744981) (lf 1744981)) (lf 3195157)) (node (node (lf 10268876937) (lf 8265123229802647207990) (lf 10268876937) (lf 10268876937)) (node (lf 102816351084699) (lf 1103489671180615706) (lf 102816351084699) (lf 102816351084699)) (lf 1826911) (lf 3277151)) (node (node (lf 2617548835) (lf 126456722931776) (lf 2617548835) (lf 2617548835)) (node (lf 14161633475) (lf 138003608961118) (lf 14161633475) (lf 14161633475)) (lf 1908841) (lf 125358553333771)))) (node (node (node (node (lf 548883) (lf 963864888458526744) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 8265123239698251857992) (lf 125905692565667) (lf 125905692565667)) (node (lf 125907840311429) (lf 1130525565817438282) (lf 125907840311429) (lf 125907840311429)) (lf 16040706222)) (node (node (lf 13758505101) (lf 10201579544) (lf 13758505101) (lf 13758505101)) (node (lf 97318390292621) (lf 1035953272982913110) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 999900282278887444) (lf 5436465227) (lf 5436465227)) (lf 2105533)) (node (node (lf 46732801122309) (lf 9150539922645040398388) (lf 46732801122309) (lf 46732801122309)) (node (lf 34638307581975) (lf 1103496267310956556) (lf 34638307581975) (lf 34638307581975)) (lf 5839167513) (lf 3227943)) (node (node (lf 1548443) (lf 9150449853951027707962) (lf 1548443) (lf 1548443)) (node (lf 35738356211759) (lf 1103486373450989606) (lf 35738356211759) (lf 35738356211759)) (lf 1008928926708973726) (lf 3219847))) (node (node (node (lf 1409359877) (lf 7084387477402337886232) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 963886882180743252) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 126457663258818) (lf 7010429355525432049672) (lf 126457663258818) (lf 126457663258818)) (lf 2007251)) (node (node (lf 81605370723245044590002182) (lf 12886310976) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 1117019166726881382) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 999900282681540634) (lf 1712209) (lf 1712209)) (lf 3195139)) (node (node (lf 30238650343447) (lf 8264979114614571089974) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076626847213796245654) (lf 1103496267847827476) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 8120770585) (lf 3359035)) (node (node (lf 6375858207) (lf 1026943872825819194) (lf 6375858207) (lf 6375858207)) (node (lf 864796144299262110) (lf 1130517867088445482) (lf 864796144299262110) (lf 864796144299262110)) (lf 15369789603) (lf 117659288035414))) (node (node (node (lf 11074183301) (lf 900803496814116888) (lf 11074183301) (lf 11074183301)) (node (lf 12416508041) (lf 123158993551456) (lf 12416508041) (lf 12416508041)) (node (lf 15638012101) (lf 7674701293364533772296) (lf 15638012101) (lf 15638012101)) (lf 2007221)) (node (node (lf 3288473609) (lf 1008923975818674262) (lf 3288473609) (lf 3288473609)) (node (lf 11879702701) (lf 1103473177297993736) (lf 11879702701) (lf 11879702701)) (node (lf 5839167571) (lf 1071957877524906022) (lf 5839167571) (lf 5839167571)) (lf 3195149)) (node (node (lf 963870386419859607) (lf 954875283403079734) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12953526425) (lf 1103496267982045206) (lf 12953526425) (lf 12953526425)) (lf 9224371956933029609626) (lf 3342661)) (node (node (lf 15101075615) (lf 954868682575216704) (lf 15101075615) (lf 15101075615)) (node (lf 17248559289) (lf 1103509463866605616) (lf 17248559289) (lf 17248559289)) (lf 13208400242012188368994) (lf 102263910547514))) (node (node (node (lf 13490069641) (lf 9150548914451132366872) (lf 13490069641) (lf 13490069641)) (node (lf 1044936279761125512) (lf 9150593983432754987092) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 120410282221763) (lf 6493920523659648335884) (lf 120410282221763) (lf 120410282221763)) (lf 2039929)) (node (node (lf 1812127763) (lf 15436447846) (lf 1812127763) (lf 1812127763)) (node (lf 12550856883) (lf 1103509461182251016) (lf 12550856883) (lf 12550856883)) (node (lf 121510330671253) (lf 1071978769453793374) (lf 121510330671253) (lf 121510330671253)) (lf 3162391)) (node (node (lf 828746454143238280) (lf 123157516910646) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9224218816401005428890) (lf 1130534358689366042) (lf 9224218816401005428890) (lf 9224218816401005428890)) (lf 69825498701903) (lf 3490145)) (node (node (lf 11476967587) (lf 1008918480139583560) (lf 11476967587) (lf 11476967587)) (node (lf 1459205866317692932) (lf 138004682702958) (lf 1459205866317692932) (lf 1459205866317692932)) (lf 1621361843598311496) (lf 1117010364661170262)))) (node (node (node (node (lf 1204357) (lf 11543969816) (lf 1204357) (lf 1204357)) (node (lf 15369347237) (lf 123158724870216) (lf 15369347237) (lf 15369347237)) (node (lf 8412634141899923931268) (lf 1130525566220091472) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 909361)) (node (node (lf 112711552835717) (lf 954863188104085558) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 15302606938) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 828753600967917590) (lf 7449731147) (lf 7449731147)) (lf 1153058959936684220)) (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (node (lf 101717107957911) (lf 1103512759985618956) (lf 101717107957911) (lf 101717107957911)) (lf 8120885321) (lf 3195179)) (node (node (lf 1548437) (lf 981896881435787322) (lf 1548437) (lf 1548437)) (node (lf 96111964126363120197550110) (lf 1103496269055787046) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 1843297) (lf 3408255))) (node (node (node (lf 2483134469) (lf 837753102030815256) (lf 2483134469) (lf 2483134469)) (node (lf 15503515811) (lf 1117009269511618644) (lf 15503515811) (lf 15503515811)) (node (lf 1646665) (lf 7231817306008113594376) (lf 1646665) (lf 1646665)) (lf 2023635)) (node (node (lf 1695889) (lf 125357748748360) (lf 1695889) (lf 1695889)) (node (lf 11879702695) (lf 136354743697528) (lf 11879702695) (lf 11879702695)) (node (lf 123709085573325) (lf 8560226083593100328986) (lf 123709085573325) (lf 123709085573325)) (lf 3285391)) (node (node (lf 84023517546404981246148614) (lf 837769594705231926) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12416639157) (lf 1103512760522489876) (lf 12416639157) (lf 12416639157)) (lf 12691900407449651839000) (lf 3277119)) (node (node (lf 1826975) (lf 125356808847418) (lf 1826975) (lf 1826975)) (node (lf 175926223028272) (lf 1130534359763107882) (lf 175926223028272) (lf 175926223028272)) (lf 128108474425541) (lf 136350985707640))) (node (node (node (lf 73735) (lf 13691453464) (lf 73735) (lf 73735)) (node (lf 11879620745) (lf 15436709990) (lf 11879620745) (lf 11879620745)) (node (lf 15638012041) (lf 8560172030501967134728) (lf 15638012041) (lf 15638012041)) (lf 8121147447)) (node (node (lf 1187981) (lf 1117010366875762774) (lf 1187981) (lf 1187981)) (node (lf 11879686289) (lf 1103478674856214536) (lf 11879686289) (lf 11879686289)) (node (lf 14295916739) (lf 882809992917844030) (lf 14295916739) (lf 14295916739)) (lf 3326221)) (node (node (lf 1677910037) (lf 1026937275487518774) (lf 1677910037) (lf 1677910037)) (node (lf 9150449853405433594008) (lf 1130534358420930582) (lf 9150449853405433594008) (lf 9150449853405433594008)) (lf 14832853197) (lf 3342667)) (node (node (lf 1581201) (lf 981890280339488832) (lf 1581201) (lf 1581201)) (node (lf 5033730115) (lf 134702926594110) (lf 5033730115) (lf 5033730115)) (lf 16577798375) (lf 112163608944712))) (node (node (node (lf 221195) (lf 9150566928849641881624) (lf 221195) (lf 221195)) (node (lf 10994520702000933650442) (lf 1117018066141511764) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 981897982156300426) (lf 7453151215494289850380) (lf 981897982156300426) (lf 981897982156300426)) (lf 1153058410315284712)) (node (node (lf 14161191059) (lf 8486322028001467220020) (lf 14161191059) (lf 14161191059)) (node (lf 12550824083) (lf 1103463281961631756) (lf 12550824083) (lf 12550824083)) (node (lf 9003002017000365523092) (lf 8191291225207982391364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 3293463)) (node (node (lf 10404368998033136959498) (lf 125356540411958) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12685107373) (lf 1130507971080994852) (lf 12685107373) (lf 12685107373)) (lf 69825364451359) (lf 3285391)) (node (node (lf 12013854883) (lf 7896161336625625464904) (lf 12013854883) (lf 12013854883)) (node (lf 125907571876035) (lf 1103496270666399806) (lf 125907571876035) (lf 125907571876035)) (lf 136904835915977) (lf 1117015862219309152))))) (node (node (node (node (node (lf 286725) (lf 15436177510) (lf 286725) (lf 286725)) (node (lf 1351717) (lf 954873080621727816) (lf 1351717) (lf 1351717)) (node (lf 125907840344261) (lf 1103512763341062206) (lf 125907840344261) (lf 125907840344261)) (lf 15638241481)) (node (node (lf 1400971) (lf 1008889887871205400) (lf 1400971) (lf 1400971)) (node (lf 102815948431523) (lf 14228111444) (lf 102815948431523) (lf 102815948431523)) (node (lf 112713566560397) (lf 828753600296828940) (lf 112713566560397) (lf 112713566560397)) (lf 2056411)) (node (node (lf 14161240211) (lf 8265042163909842763828) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 1103478675124649996) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430134423) (lf 8560289163674697580624) (lf 14430134423) (lf 14430134423)) (lf 3277083)) (node (node (lf 12550627475) (lf 1116992771602710582) (lf 12550627475) (lf 12550627475)) (node (lf 12685058221) (lf 1103512761596231716) (lf 12685058221) (lf 12685058221)) (lf 123710025195735) (lf 3375481))) (node (node (node (lf 1597579) (lf 98966247473176) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 1117018065336205384) (lf 125906229502117) (lf 125906229502117)) (node (lf 15503794371) (lf 1103509466953613406) (lf 15503794371) (lf 15503794371)) (lf 860209)) (node (node (lf 385041) (lf 112162669690938) (lf 385041) (lf 385041)) (node (lf 3288719403) (lf 15302656096) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 999900282413105174) (lf 16040730831) (lf 16040730831)) (lf 1720444884026638398)) (node (node (lf 14295441557) (lf 126455917625396) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841255) (lf 1103473178103300116) (lf 105015642841255) (lf 105015642841255)) (lf 6510256153) (lf 3211569)) (node (node (lf 990895282450497676) (lf 9150539925943575281722) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 106115691405471) (lf 1130534359494672422) (lf 106115691405471) (lf 106115691405471)) (lf 15101305041) (lf 10201686040))) (node (node (node (lf 9463472261) (lf 7822320290746845429784) (lf 9463472261) (lf 9463472261)) (node (lf 11879637157) (lf 117661435412566) (lf 11879637157) (lf 11879637157)) (node (lf 4899512329) (lf 8560081958509419560968) (lf 4899512329) (lf 4899512329)) (lf 1859795)) (node (node (lf 1695903) (lf 15302492332) (lf 1695903) (lf 1695903)) (node (lf 16040452267) (lf 1130484879457419272) (lf 16040452267) (lf 16040452267)) (node (lf 123709085524113) (lf 828759099599880230) (lf 123709085524113) (lf 123709085524113)) (lf 3178761)) (node (node (lf 118208171548823) (lf 1026926280371077174) (lf 118208171548823) (lf 118208171548823)) (node (lf 16711622839) (lf 1103478675795738646) (lf 16711622839) (lf 16711622839)) (lf 121510733373595) (lf 3506497)) (node (node (lf 14966579351) (lf 918844288031850560) (lf 14966579351) (lf 14966579351)) (node (lf 106115691389105) (lf 1103489672657010736) (lf 106115691389105) (lf 106115691389105)) (lf 9003056068993060733092) (lf 112162669420602))) (node (node (node (lf 79791760533807327459983364) (lf 116558433779736) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12416589961) (lf 117661971955796) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 8560289124092278980616) (lf 1663051) (lf 1663051)) (lf 16712130791)) (node (node (lf 14026940553) (lf 125359359361120) (lf 14026940553) (lf 14026940553)) (node (lf 3691421747) (lf 1130507969201946632) (lf 3691421747) (lf 3691421747)) (node (lf 14698569923) (lf 936856486981271620) (lf 14698569923) (lf 14698569923)) (lf 3293455)) (node (node (lf 101715094462613) (lf 1026938374999162934) (lf 101715094462613) (lf 101715094462613)) (node (lf 1414162721943142426) (lf 134702523695130) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14832804045) (lf 3342681)) (node (node (lf 15101075601) (lf 15302393920) (lf 15101075601) (lf 15101075601)) (node (lf 1663171) (lf 134704134553680) (lf 1663171) (lf 1663171)) (lf 16040911015) (lf 963886877818667092)))) (node (node (node (node (lf 155659) (lf 810742501127651352) (lf 155659) (lf 155659)) (node (lf 12148056227) (lf 117661166649416) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 1103512763743715396) (lf 125907571875973) (lf 125907571875973)) (lf 8523735143)) (node (node (lf 1206973497100812292) (lf 125354527146008) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 837764100167843978) (lf 1026943874704867414) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 990904631520952460) (lf 828753600833699860) (lf 990904631520952460) (lf 990904631520952460)) (lf 2056381)) (node (node (lf 46732801122323) (lf 8265096207105371308084) (lf 46732801122323) (lf 46732801122323)) (node (lf 9002857884217955877012) (lf 1130507969470382092) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510272597) (lf 3309861)) (node (node (lf 8043618172539877081226) (lf 8265006138411358617658) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738356244535) (lf 1130500274633703462) (lf 35738356244535) (lf 35738356244535)) (lf 122610245099679) (lf 3473785))) (node (node (node (lf 873787397950750852) (lf 1026920780799590424) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1368103) (lf 136352864600136) (lf 1368103) (lf 1368103)) (node (lf 15503909059) (lf 1130534363923857512) (lf 15503909059) (lf 15503909059)) (lf 2023669)) (node (node (lf 385055) (lf 102266125140026) (lf 385055) (lf 385055)) (node (lf 3154468903) (lf 15033417824) (lf 3154468903) (lf 3154468903)) (node (lf 1827023) (lf 8781695096670051434518) (lf 1827023) (lf 1827023)) (lf 141303889002688)) (node (node (lf 14295670933) (lf 7822257256844736544822) (lf 14295670933) (lf 14295670933)) (node (lf 7010591510958326464662) (lf 1103486372243030036) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 8120967241) (lf 3391797)) (node (node (lf 6375596059) (lf 8265123232001670463546) (lf 6375596059) (lf 6375596059)) (node (lf 7084410014100092207262) (lf 1130507971483648042) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 6913024035) (lf 102266125246522))) (node (node (node (lf 10000375941) (lf 1026930676404387864) (lf 10000375941) (lf 10000375941)) (node (lf 12416589991) (lf 125359359623264) (lf 12416589991) (lf 12416589991)) (node (lf 57729796874249) (lf 936849886690279432) (lf 57729796874249) (lf 57729796874249)) (lf 2040053)) (node (node (lf 1140957193) (lf 125358554054740) (lf 1140957193) (lf 1140957193)) (node (lf 8781505959783715651750) (lf 1130488177992351752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1008921229322190992) (lf 936849888703545382) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3293449)) (node (node (lf 819742003801809042) (lf 918844287360761910) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 136902151184565) (lf 1130507970141470742) (lf 136902151184565) (lf 136902151184565)) (lf 120410684874907) (lf 3195205)) (node (node (lf 1843359) (lf 1026937276158607424) (lf 1843359) (lf 1843359)) (node (lf 17248559295) (lf 1130517867491098672) (lf 17248559295) (lf 17248559295)) (lf 57731273482279) (lf 12482723851))) (node (node (node (lf 10268778629) (lf 8265105198911463276568) (lf 10268778629) (lf 10268778629)) (node (lf 828759099600830600) (lf 981901275455766612) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175256455500754599946) (lf 6051198665889813790732) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16577781943)) (node (node (lf 1204243) (lf 1867948) (lf 1204243) (lf 1204243)) (node (lf 12550840499) (lf 1103496267042521096) (lf 12550840499) (lf 12550840499)) (node (lf 5704933397) (lf 999913478834339920) (lf 5704933397) (lf 5704933397)) (lf 3227925)) (node (node (lf 12416393365) (lf 119858981978166) (lf 12416393365) (lf 12416393365)) (node (lf 9224227824150620029098) (lf 1130517866014703642) (lf 9224227824150620029098) (lf 9224227824150620029098)) (lf 53332690034775) (lf 3293535)) (node (node (lf 2885984291) (lf 12885934144) (lf 2885984291) (lf 2885984291)) (node (lf 15235375299) (lf 134705745166440) (lf 15235375299) (lf 15235375299)) (lf 8121032807) (lf 1117009265149542484)))) (node (node (node (node (lf 548899) (lf 981879286968041496) (lf 548899) (lf 548899)) (node (lf 125906229436579) (lf 119860189937736) (lf 125906229436579) (lf 125906229436579)) (node (lf 125908377182341) (lf 1103509465611436106) (lf 125908377182341) (lf 125908377182341)) (lf 131407076245678)) (node (node (lf 112711552868493) (lf 900818893063913524) (lf 112711552868493) (lf 112711552868493)) (node (lf 95119232770189) (lf 15302574166) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 1071957876316946452) (lf 6376005711) (lf 6376005711)) (lf 2007261)) (node (node (lf 10182981044251920580612) (lf 117659824472116) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 11437512784544503578662) (lf 1130517865075179532) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 6510272585) (lf 3260711)) (node (node (lf 1810587) (lf 918844287629197370) (lf 1810587) (lf 1810587)) (node (lf 69823350956087) (lf 1130507971215212582) (lf 69823350956087) (lf 69823350956087)) (lf 1008928926708908190) (lf 3416479))) (node (node (node (lf 2483101701) (lf 8043618169236979400728) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 981901280690258004) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 126458200129730) (lf 828744803935240200) (lf 126458200129730) (lf 126458200129730)) (lf 2007219)) (node (node (lf 1187979) (lf 1116998272247857216) (lf 1187979) (lf 1187979)) (node (lf 7449468967) (lf 126459139047526) (lf 7449468967) (lf 7449468967)) (node (lf 6510223433) (lf 1044936278955327514) (lf 6510223433) (lf 6510223433)) (lf 3219847)) (node (node (lf 47832447000599) (lf 1026922981836144694) (lf 47832447000599) (lf 47832447000599)) (node (lf 9076653869361651826838) (lf 1130525562193559572) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 12691792315561036808216) (lf 3391803)) (node (node (lf 1302683) (lf 123157785346106) (lf 1302683) (lf 1302683)) (node (lf 864796144030826654) (lf 1130525563669954602) (lf 864796144030826654) (lf 864796144030826654)) (lf 15504007363) (lf 123156846174304))) (node (node (node (lf 13221666949) (lf 954875281389813784) (lf 13221666949) (lf 13221666949)) (node (lf 15637880999) (lf 126459139686502) (lf 15637880999) (lf 15637880999)) (node (lf 13490495625) (lf 7453367386077380771848) (lf 13490495625) (lf 13490495625)) (lf 2023543)) (node (node (lf 5435957257) (lf 125358688272470) (lf 5435957257) (lf 5435957257)) (node (lf 106114751783085) (lf 1130494775062216712) (lf 106114751783085) (lf 106114751783085)) (node (lf 6107603027) (lf 1044936280029069354) (lf 6107603027) (lf 6107603027)) (lf 3244301)) (node (node (lf 963870386419851410) (lf 981896881167351862) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 16711688377) (lf 1130517865746268182) (lf 16711688377) (lf 16711688377)) (lf 9224362949183415074970) (lf 3162443)) (node (node (lf 1253521) (lf 117660629778496) (lf 1253521) (lf 1253521)) (node (lf 17248559281) (lf 1130531061630828592) (lf 17248559281) (lf 17248559281)) (lf 15638257891) (lf 954868683447631936))) (node (node (node (lf 13490135177) (lf 963853891597418520) (lf 13490135177) (lf 13490135177)) (node (lf 1044936280432230536) (lf 1008922873220038740) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 120410416439491) (lf 828743704692031500) (lf 120410416439491) (lf 120410416439491)) (lf 206716307161192)) (node (node (lf 10134659219) (lf 16644407416) (lf 10134659219) (lf 10134659219)) (node (lf 12282388643) (lf 1130531058946473992) (lf 12282388643) (lf 12282388643)) (node (lf 1098999269653364932) (lf 7674728344649111994430) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3211543)) (node (node (lf 1269787) (lf 1008906380545622070) (lf 1269787) (lf 1269787)) (node (lf 9224227823600260169882) (lf 1130496975964553252) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 52232909938767) (lf 3514795)) (node (node (lf 12013838499) (lf 1035940077903855688) (lf 12013838499) (lf 12013838499)) (node (lf 11953868501719538221060) (lf 1103489673596534846) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 136904835916005) (lf 1008926172627337306)))) (node (node (node (node (lf 1335429) (lf 1116987275789402136) (lf 1335429) (lf 1335429)) (node (lf 12148056197) (lf 9150593976835685220424) (lf 12148056197) (lf 12148056197)) (node (lf 8412670170696942895236) (lf 1103509466014089296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7449944145)) (node (node (lf 13758734477) (lf 963870387358842934) (lf 13758734477) (lf 13758734477)) (node (lf 846773498580123788) (lf 126458467762266) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 8191120063133374562326) (lf 7449862223) (lf 7449862223)) (lf 69826438225983)) (node (node (lf 117108257235091) (lf 9150593965840568942644) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015777091751) (lf 1130534357749841932) (lf 105015777091751) (lf 105015777091751)) (lf 5839069209) (lf 3244331)) (node (node (lf 1810581) (lf 1008918479200059450) (lf 1810581) (lf 1810581)) (node (lf 96114251527134608588390430) (lf 1130517866820010022) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6510338129) (lf 3441023))) (node (node (node (lf 4630618117) (lf 1026926278357811224) (lf 4630618117) (lf 4630618117)) (node (lf 12282355879) (lf 1008923977966157910) (lf 12282355879) (lf 12282355879)) (node (lf 5436416069) (lf 7674539163777948139528) (lf 5436416069) (lf 5436416069)) (lf 2023603)) (node (node (lf 1302667) (lf 13423181896) (lf 1302667) (lf 1302667)) (node (lf 12819243183) (lf 136354877866086) (lf 12819243183) (lf 12819243183)) (node (lf 123709085573321) (lf 828753601907441700) (lf 123709085573321) (lf 123709085573321)) (lf 3293443)) (node (node (lf 84023517546408279848181766) (lf 7822284278442500816950) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 101717107974297) (lf 1130534358286712852) (lf 101717107974297) (lf 101717107974297)) (lf 1794139) (lf 3350935)) (node (node (lf 10671579287) (lf 1035930177333149754) (lf 10671579287) (lf 10671579287)) (node (lf 21475369022) (lf 134702523875376) (lf 21475369022) (lf 21475369022)) (lf 125909316706469) (lf 954863185889493046))) (node (node (node (lf 188423) (lf 1117004867975446552) (lf 188423) (lf 188423)) (node (lf 15637815461) (lf 16644669560) (lf 15637815461) (lf 15637815461)) (node (lf 128107132035269) (lf 7674755336560062316552) (lf 128107132035269) (lf 128107132035269)) (lf 8523800679)) (node (node (lf 11879456909) (lf 117659287928918) (lf 11879456909) (lf 11879456909)) (node (lf 106114751766673) (lf 1130500272620437512) (lf 106114751766673) (lf 106114751766673)) (node (lf 14295916691) (lf 936853188446388286) (lf 14295916691) (lf 14295916691)) (lf 3162383)) (node (node (lf 1677910025) (lf 8486457137089800208438) (lf 1677910025) (lf 1677910025)) (node (lf 1531963) (lf 1130494776270176282) (lf 1531963) (lf 1531963)) (lf 1810651) (lf 3244369)) (node (node (lf 1843345) (lf 1026943873228472384) (lf 1843345) (lf 1843345)) (node (lf 1614019) (lf 138001461477438) (lf 1614019) (lf 1614019)) (lf 15638257831) (lf 119860458774618))) (node (node (node (lf 352267) (lf 981868290106933272) (lf 352267) (lf 352267)) (node (lf 1342097980609806346) (lf 125358553677908) (lf 1342097980609806346) (lf 1342097980609806346)) (node (lf 981897982089117834) (lf 7674512144379207122956) (lf 981897982089117834) (lf 981897982089117834)) (lf 9445854497302812360888)) (node (node (lf 10403111059) (lf 100067638165556) (lf 10403111059) (lf 10403111059)) (node (lf 6863008549520194945170) (lf 1130484879725854732) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1098999269653250196) (lf 8560226106682844512324) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3326231)) (node (node (lf 10404369013426501148682) (lf 126456051843126) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 1548475) (lf 1103489671851704356) (lf 1548475) (lf 1548475)) (lf 105784551419033653416149022) (lf 3482023)) (node (node (lf 15235080355) (lf 8265096218100487585864) (lf 15235080355) (lf 15235080355)) (node (lf 117111747289283) (lf 1130517868430622782) (lf 117111747289283) (lf 117111747289283)) (lf 16712016103) (lf 123154631475296))))) (node (node (node (node (node (lf 548869) (lf 16644137080) (lf 548869) (lf 548869)) (node (lf 160531180961796) (lf 8043744296414825070664) (lf 160531180961796) (lf 160531180961796)) (node (lf 112713432342661) (lf 1130534361105285182) (lf 112713432342661) (lf 112713432342661)) (lf 16712016073)) (node (node (lf 1663115) (lf 1035953268822163480) (lf 1663115) (lf 1663115)) (node (lf 102816082649251) (lf 1117009264277127252) (lf 102816082649251) (lf 102816082649251)) (node (lf 114912724033677) (lf 936849886958714892) (lf 114912724033677) (lf 114912724033677)) (lf 2056379)) (node (node (lf 7748434236364146507923) (lf 109963242962996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9002857885867424759972) (lf 1130500272888872972) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 14967038103) (lf 3293467)) (node (node (lf 14698111123) (lf 7822284280641524072506) (lf 14698111123) (lf 14698111123)) (node (lf 1548469) (lf 1130534359360454692) (lf 1548469) (lf 1548469)) (lf 123710025162959) (lf 3408249))) (node (node (node (lf 1335443) (lf 9150395792063801491480) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 125357748371528) (lf 125905692565637) (lf 125905692565637)) (node (lf 14430101705) (lf 1130531064717836382) (lf 14430101705) (lf 14430101705)) (lf 663601)) (node (node (lf 647185) (lf 981886984891613242) (lf 647185) (lf 647185)) (node (lf 3288719399) (lf 1117018066946818144) (lf 3288719399) (lf 3288719399)) (node (lf 1695947) (lf 1044936278686892054) (lf 1695947) (lf 1695947)) (lf 17249018081)) (node (node (lf 117108257235077) (lf 136351522422836) (lf 117108257235077) (lf 117108257235077)) (node (lf 105015642841239) (lf 1103478675661520916) (lf 105015642841239) (lf 105015642841239)) (lf 8120868937) (lf 3244337)) (node (node (lf 1302559) (lf 954865384040333370) (lf 1302559) (lf 1302559)) (node (lf 106115691372719) (lf 1103478677137915946) (lf 106115691372719) (lf 106115691372719)) (lf 17248821457) (lf 1116976279800709144))) (node (node (node (lf 10000343173) (lf 7896107267041817853976) (lf 10000343173) (lf 10000343173)) (node (lf 12416508069) (lf 1008926176989413466) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 855785093397463048) (lf 57729259970569) (lf 57729259970569)) (lf 1859763)) (node (node (lf 1695919) (lf 1671340) (lf 1695919) (lf 1695919)) (node (lf 12819226791) (lf 1103464381204840456) (lf 12819226791) (lf 12819226791)) (node (lf 1008921229322191048) (lf 855785095410728998) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 3211529)) (node (node (lf 118209782161559) (lf 105565330604086) (lf 118209782161559) (lf 118209782161559)) (node (lf 136901614297241) (lf 1130500273559961622) (lf 136901614297241) (lf 136901614297241)) (lf 122610245066955) (lf 3522881)) (node (node (lf 14966841503) (lf 109964048269376) (lf 14966841503) (lf 14966841503)) (node (lf 12953575609) (lf 1130511270421233712) (lf 12953575609) (lf 12953575609)) (lf 1099004218327990436) (lf 954865384912748602))) (node (node (node (lf 9740205138888510980100) (lf 9150539907251877609496) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637881009) (lf 9150548947436481200212) (lf 15637881009) (lf 15637881009)) (node (lf 12175256455500754599946) (lf 8781695088973470040072) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 16712130775)) (node (node (lf 1450129) (lf 15033794656) (lf 1450129) (lf 1450129)) (node (lf 3959857203) (lf 1103489669972656136) (lf 3959857203) (lf 3959857203)) (node (lf 14698569875) (lf 999906881764573252) (lf 14698569875) (lf 14698569875)) (lf 3326223)) (node (node (lf 10268893321) (lf 117659958689846) (lf 10268893321) (lf 10268893321)) (node (lf 105015911276699) (lf 138001058578458) (lf 105015911276699) (lf 105015911276699)) (lf 1810645) (lf 3391835)) (node (node (lf 1008911880251703440) (lf 1117018064799334464) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 1728707) (lf 138002669437008) (lf 1728707) (lf 1728707)) (lf 16577781927) (lf 1008922874092453972)))) (node (node (node (node (lf 286731) (lf 900814493675225112) (lf 286731) (lf 286731)) (node (lf 15369281699) (lf 9150548940839411433544) (lf 15369281699) (lf 15369281699)) (node (lf 125908377247941) (lf 1130534361507938372) (lf 125908377247941) (lf 125908377247941)) (lf 16040902862)) (node (node (lf 1206973497100812292) (lf 126454038577176) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 837765199679471754) (lf 123159664394326) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 990906280989720716) (lf 882806691967041556) (lf 990906280989720716) (lf 990906280989720716)) (lf 2105589)) (node (node (lf 29138736029701) (lf 1026937275353301044) (lf 29138736029701) (lf 29138736029701)) (node (lf 9002857885867424645268) (lf 1103489670241091596) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 5839167561) (lf 3162407)) (node (node (lf 1269909) (lf 1026926280639512634) (lf 1269909) (lf 1269909)) (node (lf 35738356244511) (lf 134702523793446) (lf 35738356244511) (lf 35738356244511)) (lf 1008928926708973774) (lf 3539321))) (node (node (node (lf 1089541) (lf 100065759117336) (lf 1089541) (lf 1089541)) (node (lf 10846928735012479320070) (lf 13422805064) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 15503909071) (lf 5460866824533992112136) (lf 15503909071) (lf 15503909071)) (lf 2056437)) (node (node (lf 647199) (lf 900825490133680192) (lf 647199) (lf 647199)) (node (lf 4228243499) (lf 1117015861346893920) (lf 4228243499) (lf 4228243499)) (node (lf 1958095) (lf 828753601236353050) (lf 1958095) (lf 1958095)) (lf 3162371)) (node (node (lf 7822230218758660702340) (lf 7896044233139708969014) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 9076653869361651925158) (lf 1130507970007253012) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 6510157849) (lf 3359031)) (node (node (lf 4228112407) (lf 119859250413626) (lf 4228112407) (lf 4228112407)) (node (lf 864796144299327662) (lf 1103489672254357546) (lf 864796144299327662) (lf 864796144299327662)) (lf 15504023779) (lf 13691617419))) (node (node (node (lf 11074117765) (lf 109961363914776) (lf 11074117765) (lf 11074117765)) (node (lf 11879637129) (lf 15034056800) (lf 11879637129) (lf 11879637129)) (node (lf 7047028745) (lf 999900281473581064) (lf 7047028745) (lf 7047028745)) (lf 2007269)) (node (node (lf 3288473613) (lf 14228488276) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1103472077786349576) (lf 1450033) (lf 1450033)) (node (lf 1008921229322158224) (lf 999900283486847014) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3326217)) (node (node (lf 963857191877664914) (lf 7822320307239519846454) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12416622745) (lf 1103489670912180246) (lf 12416622745) (lf 12416622745)) (lf 9224371956933029675210) (lf 3227973)) (node (node (lf 12953313433) (lf 116561118134336) (lf 12953313433) (lf 12953313433)) (node (lf 12953559217) (lf 1103503966308384816) (lf 12953559217) (lf 12953559217)) (lf 61029942616103) (lf 12483387450))) (node (node (node (lf 13490004101) (lf 1026938372985896984) (lf 13490004101) (lf 13490004101)) (node (lf 1044936280432230564) (lf 1026943874570649684) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 113813212455107) (lf 6124985642184786214924) (lf 113813212455107) (lf 113813212455107)) (lf 16577650871)) (node (node (lf 1543675923) (lf 136354744074360) (lf 1543675923) (lf 1543675923)) (node (lf 12148170915) (lf 1130517864806744072) (lf 12148170915) (lf 12148170915)) (node (lf 5704818709) (lf 1044949475108126800) (lf 5704818709) (lf 5704818709)) (lf 3277077)) (node (node (lf 101715094446217) (lf 981884782781349942) (lf 101715094446217) (lf 101715094446217)) (node (lf 9224227824150620029082) (lf 1130525562596212762) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 69825498701915) (lf 3318163)) (node (node (lf 2886000675) (lf 1116998269160849472) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 138004280049768) (lf 1613893) (lf 1613893)) (lf 7047274569) (lf 1008923973604081750)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008900884732313624) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12148121765) (lf 981894678385999944) (lf 12148121765) (lf 12148121765)) (node (lf 8412670172896167502018) (lf 1130531063375659082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 131407076245678)) (node (node (lf 11610988677) (lf 12081004596) (lf 11610988677) (lf 11610988677)) (node (lf 97318390243469) (lf 1117018066275729494) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449747535) (lf 7674701299961603538964) (lf 7449747535) (lf 7449747535)) (lf 2007229)) (node (node (lf 83418980840614172431630340) (lf 119858847760436) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 11437512784544503578646) (lf 1130525561656688652) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 8120967255) (lf 3309863)) (node (node (lf 10403094669) (lf 7822320309438543102010) (lf 10403094669) (lf 10403094669)) (node (lf 34638576148527) (lf 1103489671985922086) (lf 34638576148527) (lf 34638576148527)) (lf 1008928926440472734) (lf 3359103))) (node (node (node (lf 4630585349) (lf 1026922979822878744) (lf 4630585349) (lf 4630585349)) (node (lf 88859811120685952352403462) (lf 1008922878454530132) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 126458200178888) (lf 7010438362724686807048) (lf 126458200178888) (lf 126458200178888)) (lf 2056439)) (node (node (lf 1302673) (lf 112163609215048) (lf 1302673) (lf 1302673)) (node (lf 7449600047) (lf 16644866168) (lf 7449600047) (lf 7449600047)) (node (lf 12396644407632502259728) (lf 7674728324857902694426) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 3252619)) (node (node (lf 84022336846697872777953286) (lf 102266795671606) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653868811560468630) (lf 1103509461987557396) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 12691900401952093700120) (lf 3211583)) (node (node (lf 1302679) (lf 1008908579568877626) (lf 1302679) (lf 1302679)) (node (lf 860289795624386718) (lf 1103509463463952426) (lf 860289795624386718) (lf 860289795624386718)) (lf 15504007331) (lf 1409035))) (node (node (node (lf 13221798021) (lf 963882480644571160) (lf 13221798021) (lf 13221798021)) (node (lf 15637733513) (lf 1867980) (lf 15637733513) (lf 15637733513)) (node (lf 15638077641) (lf 7674728314962298044424) (lf 15638077641) (lf 15638077641)) (lf 8523817079)) (node (node (lf 5436219409) (lf 1035945573582946390) (lf 5436219409) (lf 5436219409)) (node (lf 12953460911) (lf 1103475376321282056) (lf 12953460911) (lf 12953460911)) (node (lf 14430150867) (lf 936849889374634032) (lf 14430150867) (lf 14430150867)) (lf 3260685)) (node (node (lf 1253401) (lf 125358017265718) (lf 1253401) (lf 1253401)) (node (lf 136902151184537) (lf 1130525562327777302) (lf 136902151184537) (lf 136902151184537)) (lf 15101305051) (lf 3195211)) (node (node (lf 1581209) (lf 963875881829974080) (lf 1581209) (lf 1581209)) (node (lf 9445602264933595545776) (lf 1103512762401538096) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 16040927463) (lf 1008911878976176192))) (node (node (node (lf 900803498022609028) (lf 8265123213309972791320) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 1044936280432214152) (lf 1035953272848695380) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 8043708269824413548682) (lf 7010429357724455305228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 136905775456441)) (node (node (lf 10403094675) (lf 1409150) (lf 10403094675) (lf 10403094675)) (node (lf 12282388627) (lf 1103512759717183496) (lf 12282388627) (lf 12282388627)) (node (lf 1098999269653364884) (lf 7674755369545411149892) (lf 1098999269653364884) (lf 1098999269653364884)) (lf 3227927)) (node (node (lf 50031738740763) (lf 15302311990) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559227) (lf 1103478676735262756) (lf 12953559227) (lf 12953559227)) (lf 69825364451415) (lf 3457383)) (node (node (lf 15235063971) (lf 13691846728) (lf 15235063971) (lf 15235063971)) (node (lf 1459212463588810756) (lf 1130511271360757822) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 128108608659657) (lf 14630871130)))) (node (node (node (node (lf 1597573) (lf 94568201568280) (lf 1597573) (lf 1597573)) (node (lf 15369412773) (lf 1008916276150272072) (lf 15369412773) (lf 15369412773)) (node (lf 8412670172895966150788) (lf 1130531063778312272) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7449944113)) (node (node (lf 7527046280383705464964) (lf 981884785868357686) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846771849111306380) (lf 1035947769519194202) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 855785094336987158) (lf 14027448523) (lf 14027448523)) (lf 1720444884563640414)) (node (node (lf 12147925139) (lf 1035953270701211700) (lf 12147925139) (lf 12147925139)) (node (lf 105015777091735) (lf 1103464382010146836) (lf 105015777091735) (lf 105015777091735)) (lf 8120885273) (lf 3260715)) (node (node (lf 1548429) (lf 13691732026) (lf 1548429) (lf 1548429)) (node (lf 96114251522628260181950494) (lf 1130525563401519142) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (lf 193520556818512) (lf 3539327))) (node (node (node (lf 2483200005) (lf 105563317338136) (lf 2483200005) (lf 2483200005)) (node (lf 15503581351) (lf 125358688534614) (lf 15503581351) (lf 15503581351)) (node (lf 57729796874309) (lf 8559982879317617229832) (lf 57729796874309) (lf 57729796874309)) (lf 2056419)) (node (node (lf 1433739) (lf 1117002670294368328) (lf 1433739) (lf 1433739)) (node (lf 16040468655) (lf 16644030584) (lf 16040468655) (lf 16040468655)) (node (lf 123709085556937) (lf 882806693040783396) (lf 123709085556937) (lf 123709085556937)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 7896071254737473241142) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12953526455) (lf 1130488178931875862) (lf 12953526455) (lf 12953526455)) (lf 52232909840411) (lf 3375425)) (node (node (lf 12819095707) (lf 136351925076026) (lf 12819095707) (lf 12819095707)) (node (lf 21475369008) (lf 138001058758704) (lf 21475369008) (lf 21475369008)) (lf 128108474179749) (lf 1008906381418037302))) (node (node (node (lf 319495) (lf 7896161310237346398232) (lf 319495) (lf 319495)) (node (lf 12416491657) (lf 1671294) (lf 12416491657) (lf 12416491657)) (node (lf 114912455598217) (lf 8560199052099731406856) (lf 114912455598217) (lf 114912455598217)) (lf 8523800663)) (node (node (lf 14026940557) (lf 125358956707930) (lf 14026940557) (lf 14026940557)) (node (lf 12953460881) (lf 134702523547656) (lf 12953460881) (lf 12953460881)) (node (lf 14698602707) (lf 999903583229689918) (lf 14698602707) (lf 14698602707)) (lf 3211535)) (node (node (lf 1677893641) (lf 116560447045686) (lf 1677893641) (lf 1677893641)) (node (lf 34638576050203) (lf 1130496975293464602) (lf 34638576050203) (lf 34638576050203)) (lf 15101305045) (lf 3342673)) (node (node (lf 1843393) (lf 123158187999296) (lf 1843393) (lf 1843393)) (node (lf 13624713411) (lf 134703329247300) (lf 13624713411) (lf 13624713411)) (lf 16040911075) (lf 1671179))) (node (node (node (lf 614411) (lf 1026943870544117784) (lf 614411) (lf 614411)) (node (lf 1342104577880973322) (lf 126458065109076) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 114912724082885) (lf 8191020978444014092300) (lf 114912724082885) (lf 114912724082885)) (lf 1153058410315284664)) (node (node (lf 12013723795) (lf 102266661453876) (lf 12013723795) (lf 12013723795)) (node (lf 1482805) (lf 1130485979237498892) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 8560289157077627813956) (lf 1761367) (lf 1761367)) (lf 3162395)) (node (node (lf 85232590957989897410068490) (lf 1035927978309894198) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12953559221) (lf 1130514568150859812) (lf 12953559221) (lf 12953559221)) (lf 105785658228184424664121374) (lf 3359091)) (node (node (lf 12013887651) (lf 1026937276695478344) (lf 12013887651) (lf 12013887651)) (node (lf 125907840311491) (lf 1130525565012131902) (lf 125907840311491) (lf 125907840311491)) (lf 15638257865) (lf 1867787))))))
set_option maxRecDepth 524288 in
private def p27809 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21c24f80c89bfb1e0c37b4dfb8dee1ca63c186e08d7f1afc394400985560b446dc8723001201743588b430e3209f26fcc07b00fa2d7a6fbc2c7010237bc055868703720ecc1db83b9063a0ca406d80c903222eac5a58bbf16ce0ac40d4807b092201746dc80d709422f9a6facb6303522d1a379c7910de537ce0318db7816636dc3624df18ef61c126f7c68703f20a3a59ec31d075d02ae0558dd917b102ae59e80ab0d1a0b3c14c82c31baa2fca59ec1b91679205640a870e9bdb1a146da8db9184636c46e04de9835204da6d0c2c706652cf66f783111bd202ac14b8bd91bda2be4069805b052a2eec15286871b420ecc1638199174a2cf46de80330e1e1ac4362806317e6056418f8b5a9bdf1a1c6d083ae9bdb097c5f94d7185a235c41174deb8f221c3a6f4c0ab1bcf37646ef4de58f261c026f1c53f02f5377e3468687053a0a8404282c31bbd37861508ddf83e60a3a6eec0b31bb71c043c986de9bb306e434382bd1baf0f2c1d94dd58d0e06e46e7c3c70765372e07a814c9b571be43bd871491c704dc031881f8de620563c886c487631e4c37540ab8d0e36841d783b10d0a207c0dc8da10d0e0ecc16383af0156370c5dd86430c6e2d6c1998dab068a0d0c471851f1029371622c8076903f368434383af07621a1c6e18bbb1b8a372c1d982c7075e02ac321863716b60ccc6d58345068623e428f881e9b8f12840644dc38d0e02146e14dc59b8e0ee46e28dcb01561a1403e8dcf1852375c15182c7057a2e945ec805f1ba9375e03e83b901561a1c1db831106522e9402f81ef055a08bc38786b10e460f2c5ec8dd705a1373e03e8dc7077237146e580ab0d0e36c46e783b706220ca45d2805f03de0ab411787130d6e1b8405983cb1baf032c1dc8bd91b6a033c0698c23163a2be4040804502ce01dc06484b9013d373e6d88685017e031c15182c7057a36ec5d28bd916e6017c6dc853f1b6a033c6e78c189ba3120423d4dc79b8e37126e7c47b1846120458e4dc59b9602ac343868516b637146148dd10766031c1618599177613fc6d5cdcf01da03cc6d54dd19b8a30a45ad805d01561a141dc8dd105460af41618bd9177601f46eacdb51ba7349c6114dd19b961a1c6e94d53810e354a6e2cb5b00ba372c05586870d0a36c42bb8daf00fe14fc5b98083031a37140768bbb1b9e0ee46e88dd3876e0cfc5f94dd181560a8c15e8bd91b72033c0c88b1c9b9f017434383af07660c4415182c7027e2e9437d81ef045e373635f87169b5f1a146d74dcb8d0a071c0df8c2916e614fc6d74dc98e2e02cc35f86e49b8f1a1c1d883ae9b771a1c3428dba9b8b1a1c6e1c2c3051537066938c28815702ac5b981a916b62fcc056c687063e0f1c1d740ab8152028c0c78191167a2c7401c808b0da61ad439281a7015a028c34380ab07660ee41e582d117b136fe0418dba9b7b07bc11740ab834e02b405586870d0a02fc06382c7058636f45d28bbb185207bc2cc859509fe077c1d78311045e1c5435d86f91b7e2dcc0c680ed01fa03dc5ad8b3d02b604ea6dfc1a907622d6a6dec6870d0a06c40d68b5b16e636ee07e818c9b730b4405987231b6f1e4436e4db58d0a035c16887230d621b7405984931b5d36ce0dc83b69b631a1424c8daf9aea30626d6c687016e02e41db4dab9b4e2dca6d4c21f1ae5369e34386851b4b020c0c64d118cae34426d1c6410c6e10cc21a84ad0a150ec618f8bf2875f0ec406183ae9b430f1c5f94d9f8ca2100c2b284f49b3b194433f41fb83f607f43254d9b8c9a17ec33d4d99828e0cca6cbc093091d36561818d938f0e1cb63ca872c9b23194c6c846c18f121b043a183ba9b230bac1844d8f8cd2193435483410cfd36366ac802c8d871b0c39f4d898c9a135c6c44d8b8cc21a8a6c4c12d09ed361e1de83170e7e1cbe3cc872e9b0b194426b8567024a13da3cbc7970f321caa6c1c2e50605360609a83169aff1a1c1b7837105f20a226bec3830d3513461608288898f131c05d84d08b83193c2e041f583ea07cc6b64d7b86de35b404281f305860a226bcc5070a06041a6bbc3e51a6535d604384a707ca11f26b9c65306920dfc1834a5594b217b452a46838d4e1a0a6b8c70f1adf1e4439143738d0e0dec1b94d6d8d0e0dca0e2c4ad038a141c2c84d6b87021a6a6b4c4330cd610c26b3c0e102d601da6b2c77b0df1358e2538d618866357e2ea85db0c9535761bc82ed060d356e060802c9ab307d40fb864a9aaf129c2184d55810e2bc46a9c4a908f93546333858e9a9f12c40644d4d8ac2122a6a5c6390c8a142a6a4c4a3037616426a3c6a90d05351633286809a8715bc2cf4d418ac2123a69fc64d0d0534f62d08d3b8946133a69cc687138134de07382e09a6b0afc30a4d33810e129c23b49a98c6e142c4d44d318b4e169434d4d2f8946133c05b85949a5b2bac29f8af093531a1c4d44d2b8a1619ac6944d21810e0f7c6904d29894211442c9c3dd0865163e2c980c50b1d347e2508d1e9a4f06ec2d084a30b29349625084590865348e072845f00ed348623f849f08ed347e22c84ce842b08a410a802c9a3b19043198d1b8ad20e2434d4d198ad21a6a68bc6490c760d0c12083329a2b17946844d13897a13140644d118cea1a843c28d0f8f321e5a686c4db09ba00b2685c2e9071a0d82684c1f90582090a683c4b514a1) (q (ReplayFast.packedGroup 6 0xc4c4c1896d0ade25ca2bdc05f048a2d8c4518b6905521a143e687d913061f044b683290e1e1e4439182d10196035c0648b6d0af6349c5b9869d16dd1f663e6824511462da4346868707320c4c47b8b3f029a009c147829904362ae23e6c24511462da43468687115624dc1898b3f029a009c1478299043626e21c7cb5d048a2d8c4518b6905521a34343838f1a7222ac3e787cd13220e5419487130f061c7413f8b5f051e07cc150809d133d0e3e6e788a313ca2d741228b6316d2190c31b8947065e0d0c1c780cb01a6035c06781e7159a2db45808a150102344a1c7c9470622017c15487d907220e3c40583290e2e1dbc3728e15101202ca70ac4910192184c0748b73092e2db2194c05f0d0e0ca23ecc05f0d0e1f6416887270f061c4c194cdbd045e0ca45af4dcf914606dc4f2cb5d16d2190c31b8687167e0cdc1898947126d228e1228dce8d87091c14c42459bb2395c31786430c7e18dc3618b6911460b644a389e507223974197824504a2385272ec62f0c7e09641338e158b862ae24f2ce570d862da445182d9128e0b4c32186371c2a09044f2832e9c2b184470a8b7291471b0c5b48e570c5e190c31f863711ee0e441cc88b311460cfc197824504a2170c47646c39cae190c31b87251cba093419b86c3128e0b64730c8f70732228a4a3c947071a0e644f6494793060e444a346c38c7e18bc72e825904ce170c39286430c6e093419b89e512ee395c16782e90d860d8a4f2c63f0c5e096413385c31cbe2792361c3bb0d861cca72fc2d911d939763928e570c8618dc1988e5d05b223dc72f88a29cbb190c31b83311cae39744a389ed1cbf0e645ee4e5d8c8618dc1988e5717ba0e441c689829caf190c31b86871a7222ac16c89911bb2397c3928e5d0662395a72ec6870c5e18fc72e4e5f8c5e18fc3438b671cbb096413385c31371396e1ca89369cb309141974e57926e0e545ee4e5585021c743c18713015a394e2e5860e9b9f391c6e78dd516cd38ce0e183329b9f391c0df8e331b9e2efa728c65f0ae21a8a727c4991c2e2fe2726cbf90936301a725c35506a62afc44981df0a622ab2392c1bd0e4939260dc83b29c8f0b2c15e80a09c6706fc39286430c6e1a1c16780a10596373c1db8e33066539161658e43894a184a375c6eb0f261b1a720c2e706c61ccc3cc87850ce934b66968acc8af7124425584a5096215ec6dc80d71836304429f8b6c8af705dc2bd8b6e9c7f12c43094e3d859e028471dc2cb1c7312bc3094e37894a032271ac5cb0c2138ce12086109c6312647054e2f818a184a6e7c6871b9d38ae0e18e2a9c5b0b3c0504e2b863e0532714c7910e31389e3428d75176138963c187129c471e0c3644e218d0a126c7054e1f80ba02cc6fd813e9c3b035c0594e1b8f321cca60fc6210c3e307a60bc61f182d386622a80769c0f07bc7034e178d0a35d270ac9eb0c1a27b26c9cd930ce9384e30f8bb89513142c2808a889c2318845f34d67808e359a707c9830c1a25f26cacd950ce9383634386430c6e06e46ea8333076d382e6ba8b989c131e4c3694df7862236f2050c0ab0c3602826fac6b11835377e00a846c9ba3116450a4dc38f261c6a6d3c0451b891ca63948712978f017c0564b3182f203c40cc8b30953b1b743c886d0942b28540b38076942b1a343458045008e069235dc49f0d751ade37080b2865307a414740ad83de08c2050c0090156370c19480cb0d6e070c3928b63014201140b38077015a2f445c686b50d0a18fc31b8d7508b62f242f4853f15391ad62e7845b17a902b60e186b081432e340e18e0b175207bc3928b6301420ad402f868515ba03545e680ad1a4e09d45e88df70d6a1c4411885cb1aea115c6948bc9178e14fc2228a148d7702043428dd08d6f0ca40518dc3015600245c682b500be2d1c0dc8e0b175207bc35b8add0322377c5b1822f01e61c5435d86f9026e05640cc8b288d6f00240558bbf171a18fc31b862f04d6097c2f48bd50b86173c55843298372370c0408009171a02ac6d38e0b1752383406383291bea3822194c1ef056a017c342872516c61adc1188d7517920ca45e8853f1b77183455046b78e4a2d8c6dd82b500be1c4c35b86e1016606b41948bd09c1b00245c680ab1b86382c5d481ef0102369c6dd82b500be1a1c321863707660edc19f831101b60ccc11780c90e4a1c4c5b186b70dc202cc0d684ad17a1382e04086870c8618dc161828b052a0ecc1db828f067e007406d833304da09bc0b3845b00ed369e343807b00fa2d8c5d48da70586009c1474e099b760ad402f80b30dc21adc3898ddf00be1a1c1178dbd03d22ea4161828e9bbf1a1c1888dde9beb06446fa4dc39b861a1c6efc3af078e2efa6e1c009171a377c6e18ba903de2c1c03c80ab056a017c1888e07845e1c4435a8df78e3609f26ddc685093636ce6ba8bc89617011c22c8d668e4b020c6dd46b1895a0ca634281e58a0e1662004c0ab0d0e0b1c6fb8db30012069c1d983b7067e2efc1dc80a3056201f458582d10e461c9435886b50e321b4c045800504f900260558db31bee377c6e182c70d0e06e46ea83b3076e0ca45df8b0b07721a140048491092e12743dc80c901d207942ca8c1a801301f406780089b6737dc6ef8dc3058e1a1c5d5831d1b6538160318003026d380e04582d10da638063c987249bff) (ReplayFast.packedGroup 6 0x30c34286131b62397270ac68517fe35d429f8bf89c1b389c29f8bb49c0f2eb41588c069bdb1a741cf4dc981661b743c886c500cd27661578e569317388c3ae496b855e0d7c00a828092971a14730493b8dba02ca495ce6305522eb23cac795056a0adc5ca4795974a0acc60346d989363982369c3290dba172c3c886c50f290e76343869d06be27020e9c1b703a50ca66e4823083a7074c06280c31c0e074c0dd8b57036a2cfc06186851c2e2d4429f8aa10d3a38345a641d38c8618dc098898b0da627641c58313066e0ca46f681bb06261b6407983130566031406180bd00b61a1c49d835f03a608d411785cb03d2185c1478bbb0d3a072c4a541d3834e1a1438b87130ede1e0c37d8739027e0e742b885771282074c4b546d98d0e2fac5e883d10db224aa6f6c98b0da6276418981310c8618dc1c583370652016c0698de31bda06ec614807b05661a1c70a8bb506be24da70ac1a7018a030c05e86850d0e0a3c015847d1b72126c6094ded80b60acc18980d31bc60ca403d81a71bda1a7424e8e1486530acc0da81a7018a030c05e8b6f06521c4c3c18739073a1a743098b7292771a14343893b1261276673a8131018606ec73986d3039606d45b486851c2e2fe429f89d89bc7031406186128e1f182c05046d3826206d40618e4b03761b4c7068b688da7030c0988e4b1ce6262c0628e750da603cc03d81a700b61a143878bfd01aa125405986df0f261c046ba8de317f11e56219843b00cd1c3e38780f30262016c73b82310e2e1dbc70b8bf90a7e1e5273bc0c5018618dc32085cb0c2e301c2e78c0308ae142c21b479580f6069c383817a8f031e543c0862a8da70ad43694e758262030c7064e739c1a2ffa725c1310c8618dc1c583370af51b6603d82b3018602f402d868706be2ed4147829303d22c5c11780cd0062022c36c871696df06ec5b7493b8ad604c431b86870c8224ec2bb850b125d262e09881b501861a14321863716ba38340dd8337172a2e7c4c58e7713b71a143438e4b071a0e544d8498b8186031473a8e7292831a14343894113b60e644c54e7583762e7c06181311c1a2e540da8b5d0d0a1a1c34e8e7517120d7c4d88e778a7e382a73ac1bb173e030c0988e0d172a1a7415b8e31036a2d7403d81a7018a02f402d86850d0e0a3c015847d173214fc4ed8b9107a22e340698db89ce7184c5d24e6d8b9610da6dbc05b1cd90e6e1af839a80d736dc035470f818602f434381e903de1c3a738c3dd086139be02d806a9cdb00d40314e6b8062022a734c5cb0c2d399e5dd89e5170d399602d8df29cc70abc1528bc29cbb3974730cd751825397606280c3093638146144e5b80b600dc22380649c631a147184e57856e2eea702c5e50c2d17662ec861691c7016c702876f0e2e08bc008800511c5381602d86cd0df638126d8c49d1b611ca639482349c971a14343896f072224c270ac0b3073a1b8c39dc77b0e75381e3098b5a9bdf2f0c1898b469bb737f43814dcf8af626426b7c76f0e4134e669c8b7293cb07cc4f24d3986be2eea3a7c7830e9d2db60f9829c85270204343829305152d8e15f8612953b2a740594b3d8dbe02ca597c35f0166376c0bc4b2197520d7c5e14b018d0e2cf24f6c0850e652796343808505220a324c1c05b019a022c03289779c461b524a3c0f3026d228e1af827a90170af41d9480980fa09ea3ecc39107751f36346868705420a7c3e0c2b9051d1cce34387328e6b1e5439a47898e421b663b786d88ecf0c0c3a1473383f20b0414747258ede1af238cc6570ce90e3e3cd87950ecd0c0e3c58788848b0b9c181418d848a228c0c6838e8da7184c60346c384d6300a0c6c7c10d861c945a6805d17861a1434381b5031a0644013802901ee2c345978079019e00e404586d30da21e4c3c886df0e321ccc14780c705460b1423e8c0717f2188424d8bfd0166349c0d88bfe8e672c3403c8bc3175a0a9413e81ef03da2e545bd824717b91c3e1478bac8d871c9434686890d861c3c3e6873307ae0644150821b1c961f641cc89768fb31a1c4dc470f8f821a343218637066e0cc411e8def048e0cfc14c870e8d871f0434686430c6e0ee4387857b066e0cc411e8def0d8515ee1dc86870fb10e3e451868716d215ec1c783b90fb3251c72d8d38871f228c5b4857b0f9a09145b182a90d1a1a2439983d7071e2d7c6fc880b05322d7412f81ef159a09f406987191ade0b421c7c6890d1a09144518b690af61ccc1eb835306920e3c0618b630d1618bc32082c1058a2d745b987d91252224c4c18313167e053407a880916411f6634289e48e671a1c3ec457b871e09145b188a316d20aa43218637062208f45ae832f067e0cec1a1857b04f20b145b98b630d0a2c0439989e513d92c065b98b630d0a34e44f2c69d16de349c3108b6c8e671a2c3178641072224a444982e706ca1ccc3cc872b06060424404c11109ee2a12387c687115623dc1c888b28af7017c5af8df91c0d0e3e4518b69048a1a34344880916ba0e3c2bd83d7067e1c3a404cb690f821a3434486871bde202c40488ab11ee0e44459833f07ad2026346880890172da434687cd10130a641238b668fb3251c4c847cd8d0e3984455457b848a1f04451868d0d1208b41c783b907ae0cfc1a9857a8f831a340428081053a1ee2387c685036e06ec0e98b3f16de))) (q (q (ReplayFast.packedGroup 6 0x26440f18d27107205745aa4e759cee0abc0d5807b00b639d25adc68503a612b42cc84ff00b62d6c745c0f31d153a3e15d861296ab37d45aa4e8d80b62a225adc6b116b509fe0d5807b04fd3a2602d800700cd3a162588df89cef1a146ba80ad0d0a39dc74284970936349c6084e859cee0adc0d580ad00f6074c02d868501661b843c186f71d0a27b435884ad1d1a2d0a742ce77015a399c74280ad03560adc03d805b01661b843c186f71d122d060e9805b0d0a1ac42568b411d1b166407984ff1d17057409c4e89856e016c05986e10f061bdc36e87910e460e2c0e986850c8618dc74480c70b3213fc3588337168e15ec1684b4780b637bc5a3815d02793a2604281d30d1a1a1c145828f03e60a842568e8781b60322742c085015a074c15c8e81895a39fe07380c89ccf0adc03d81ab03a61a145c486b1095a399c5a14e77815a0a043428c191cee124c6e94e77977602143998ba507161e540d5807b03a61a1435884ad16b6399e2cc80f3062613fc70f4e558dc21e0c38986dd0f221b145dd80850e662e941c5879503a6016c3438e67057207ac6db828f045e055c0138311062605345ad428189620a046fcc2c90c250a060e984b103560a044e086b10d762e245a1815d15170c4c47149c185520acc5c6439d8d0a12c42cc84ff035601ec35886bb171209fc5a1428189622d8a13fc0f30626387a056c6851aea2a2c1ce807b03a609fc06580d3019a03545e88b17183637640408bff05262ed41af80ad0576371a056c6871382034c5e880cd162e0a4c5da80a518522e7c0f782810e3a1e0c389860d014a016c056429385720a4a13fc39d182609fc5ff8a8b073a02840e98687057a39fc1d9427f95160e74614849b00f6016c0d582b701661b7c3c9871b1bf227b413f8bb49bf32a2c1ce8c29093601ec0d5805b056e02cc36f87930e362e7c6fc8bb51c730d7c0f782809bf30e745458c29093601ec0d5805b056e02cc6fc861b17a137e636e87910da20e7403d82b9052639ac58b4c07810e127c07580c8815702ac60347d3813a123a1cec6851aea14fc3e98e850a7e37e45d88a8b073916062cd85809bf32a2c3e9853f05722f2430d8c1896ff00dc22280668fa73954545853f183236c40d6807b03a6016c71c8bb1056239dc3e98bf91bf202cc36f86e10f261e0c38d87131d0e2dfa6fcc0d31bf11f4e5d8868706be1a743e980e9019139de2508e549c732a2c29f8c191b6206b403d8e771c721b4a73bc0d3019a2f241498b109cab2a2c29f8e811cee2ec472a8e859c8e2fe273bcc1118320ae473b4e818a7e304406a8a8b183236c40d6807b03a6016c74086d317620ac405986df0dc21e4c3c1871b0e262dfc7428bf91d0f37640044e8598223064343835f0d3a1f4c06480e71cef18845e44b7f8562074c3438b9916fe2fe41db83111ced2dfe5cc81ef0562228e03d88a28da7016c34380850e660a3c5cc802b03d207cc15a8b7f016600d43694e818a7e304406a8a8b183236c40d6807b03a6016c3438e3917620ac405986e10f061c4c72a8e15076e0c4473b8b99063a2f8a73bc05b1b79395629f839d873a306271cc0c1151614fc60c8db1035a01ec0e9805b0d0e1ccc1478b99004e07a40f982b516fe02cc01a86dd0dc21e443c186c50e26018c1178157062205341db8e7306262fe2545c6851aea39dc545807b00b638e42528e8105460b241628b9f1caa2ed2741c05b1c693a067218e399cee304c03d805b183603542498e39018e0a8c16482cb058a2e7c5ff8bb503de06ac71a4e7f878a2faa73bce390a7e2a2c03d86851aea39da583c0d3019a2c1a73bc2c505920a8c063805b17622e6472ac1ef1ca938d672983289bf337645e44aff8d1a1a1c042828b051e03240f98df8951705dc5458e3505962bfc5ff4e3595fe2ffc6ea8bea95172a2c71a82cb1c2938d673b8a8b0a7e2fe41658dd517c52bfe03d868706be2ed40428733058a2bfc1478b9f182607a41598e351c86306a71ac05b01aa124c71a83289cf712bc30b4e778956184a70bc2cb0c252a2e29f817700f61a1c1af8e0d010a1ccc162828f03d22bfc7218a8a9bf3037c1504aff8d0e0214162828f00561a14255847c9517016c6088b99095e035424a82b30c2e2a262e58328937f0a8c30949a9894a1aee162861283a706343428687037206ec35d81d313522ffc4dac35f135d26a635d86850d0e26bc0e986bb037606e40db86850c6e19041af8a891699074e06180c503a6184c35d81bb037206dc4f68685175a2d0c5da8bbb0d3a26a42808a8a935306ec0db86370c82142a35dc1bb03a637e406680d513da38340dc8e1506be06dc35d86430c6e1a1c32089a902ba20e40e781d1132226d42bd851706620d1c4df46bb9ce62bfc35d8b549bf306340da81d313da37e40d380c50186016c73b81b7037206ec4ec8e1701661b7c3c987010e361d5c70286851aea39ec73c80f302fe0d7c73ec46b17f139ee3428bad176a2eec550c69d154139e65a68b5112d725ac23646e78dce02ca73bc1b503a627b46fc81a7018a030c02d81b9037638544ec8e0d1c2e39d605986df0f261c6c13fc35f04fd39ce5ab853f16a13976614853f1b5d395e5ad849b16a1392e4f68e051c9527664ec82af0562381460349d993da2eb470289d89c97389c24d8bba9c0f27647034e17818a) (ReplayFast.packedGroup 6 0x2cc5c686e10f061bdc7108b471c762f425a3c1d30d0a166428384ff168d38ee0d5807b00b60adc05986e30ef61dac36f87930eae1b743c886c500d61a742bf84b51c7d388613f806b0d0a12b4705caa117a1119e71d846712db12bc6fc446783a61a14257846703cb06ac0d481e488cf3884257807b08ce2e5435d82a716422eb2233c07b00b6388415480b30dbe1e4c3ab8701095e01ac342860f12da0d7c0bf801300223a342338e0a92db12bc3078613058a25b42eb844d1771388613f807b178606ac25786bb1bf22ea45c689c1164307bc741496d80f62e247298eae90731a1434387f7964226ba3e4cbc31cfa2f6213fc06b03a61a1413f89ed057625b42488e211c96184c6d887c90156126c41c80eb0fee03223e4cdb100d6074c34286870f92395a41cc6851836304441c85949c43124424b84931ced37ee2568dfb1c421b4c72b8e7d8d0a1a1c1af869d1361388625784a1184537ee2508bb293b312c42528c1a92db074c3428dfb12da06ac0d48dd903cb2a240f28b4c92db37646fd827f057601ac03d81d300b6276405986e10f061bdc7108e7d17fe25b47404e7d857627b403581d30d0a1a1c72b85991cc21f261af87c91d01398627f805b0a0e3a2c5a14e578d0a1a1c4da8bb49c4301ec02d8dfb04fe0aec4ec80b30dbe1e4c3ab806b0d0a395c7108dfb04fe0aec4f6806b02ea074c342868701ce03243e487f90d3a34e272bcdfb1d1e09fa6fdcdd91bf612b45444dfb84fe27b42578e0700d601ec02d868501661b7c3c987571bf638866ba8e7c9bf709fc4f684af1c0e01ec02d80b300d61a143438eab1ba626d42568bb49ba71a145504a89835606b45ff427f9bb209fa394c72901651b661568dbc84ff1a1413f86d909222d8c72646d9951209fc36c8b5b9d4a2ffa36cca8904fe2ff40758b9500d601ec0e9805b035a1b645b1879501661b7c3c9871b12da032415c8bad03de09f24b6c6850fed1b66544827f0da712845fe427f951201ac0e986850c8618dc13f84910da62d8c6ba86b1066e395c36c8e21062625b236cc6851ba51b4e34286d31b621b6461446d389222d8a13fc1ab00f6016c36984ad16c61e5405986e10f061bdc5a086d3151212b40e98b630f2a1a142cc84ff0ad609fc6938b548da706ac03d805b15122d6c5b1879501661b8c3bd876b0dbe1e4c3ab86dd0f221b1403586850d0e37ec4da86851aea06ac03d81d31cf2398471382b90da539e660d8bb501d63a22730c1ab00d6074c342869d0ff215fc2cd80e701920ae45d98e610876133a730c06b00f638fa6fdc1ab00f6016c05986df0f261c040358ea896b706ac544806b00f6016c3428687095e1e5405986dd0f221b442508c1b18461a744d8835f1cd63a52544ce6116b62a2403d81d300b61a14256859916c613fc3ca8dfa9ccf1e4c3ab4b5b96b63986248849709262d8c6d74b5b83562a24035807b03a6016c3428e610b3213fc5b1879501661b7c37087930f061c6c3ab86f716b62d046ba86b104fe39e473380e71d13021415c80c888f7021c23d4e61895a2a2271fce8908cd2a26035807b00b61a147568e551c7e2ffc5ca81ad1aea2fe45b1879501661b7436f87910f261b143ab846707b20054744843b1511395634284950926398271fcead16c61e5403d81ab00b602cc2258e3e95132a242194e3f8dbe1e4c38081ab00d601ec71f8ea70d0a35d4371877b0ed61b7c3c98757035601ac03d8e551d461a742ce857e9d5f016c05986dd0f221b14033800506513ab6035807b00b61a142488ead17fe06b46ba84af17f21e5405986dd0dbe1e443c986d10e361d5c2338007002a3abc13e8bac9d5f0a4c0478b0c9d5b016c257849100f606ac3ca80b308961a146ba86df0f261d5c0358e3f1d562a84248806b00f63a8a755c6df0f261c040d5806b00f63aa672a8ea786be05f2751c46d18253a6e34e85829c7f1b743c886c51d111c0e5868293175902b6009817a80d702b4381806b01a603547528dd91d311c3e25180c880d702b4387806b1d4e0b1c71f80088e1f3a6c754870f00d701ac05687031d453aa674d860b0e061a147548e4d9aea393274dce9b0e0602ac70b8ea7815a1c0c752806b9d361c0c0358df90156125c755800917860aac7534eab80d60aec6ec87031d3601ac6fc80ab092e2764753406b8e0601ac05584971d5237640504ea98f2a3a9e056868503a63a6c2cc84ff0e0601ec02d8dfb8d622d3407981a902ba26fe0598dfb027101ae74d89bf0e063a6c3428e1700d635d42498bf880d702b40e9870300f6016c3588b4d03520574225806a9d4b1a146938bfc9d471a146938dd917f93a86342847d810e11f274dc4ad01591c0e05681d30d0a1c0c06580d3019a035474c8e9706be3a6c04084ad1d3a349c1c5856b0c8618dc3438df516aa2e7419b8e9f862624da74ec2bb01913a6e3428d2716293a663428d2717993a5e3428d271d2b2c541498bb29d272eec1498b1c8e071a146ba87029d23125c73bcdf91b5d39d622084b69073021c342847d07be11ec15d8c07019203746a047039cee0d7c0d580ad00f6074c02d86851cea12442cc84ff10721ac45a880f302ba04e437b87830e0605e241cc0ad1cee39d4342849106be126c24988391bf2374a41cc68503a612442ca838b0ad6074c34286430c6e1a1c35883370af6)) (q (ReplayFast.packedGroup 6 0xc4c39984ad0b3213fc09f86f90ef61c5412d8b7503d608ba3abc2690bd11cce3428bb51c1a15fe34e896e814b063405282bf05021a2c342857f095e185c2eb87571d021664040842b09161ccc7528c0308921f6a3abc0a5057e1a2c342870301c60324040848b0e6638543ee47338d0e0d7c3e7472384ca2f72381c6430c6e0cdc03586850d0e2b545648ae51a5a20e22bfc2bf0c8618dc19b806b15b22eb45c48b4301c60c4c25787c301910a063458689050206342c1857f01c61ac40b3870303ce37442d4470382ce038c321863707a20cbc0a680210ddf0b5c064457f81760a042c1857f084e28522c1c06b0d0a1a1c572835f135e1ac4696457f82ce190c31b815304ca0cba2b9c71b00d62b5471c8ae488cf1b8c3bd876b08ce1ac45da446780d62b640b38bb11776126c5af8bad0d0a1a7429f857f0b06146443e428180d62b641328baa815b02b415782ad172902b60568bac84ff2b341328b6683cb1dec37741d385b60322035c06b031905f61268330815b0acc5c440a5894a2d8a035c1d3015a032c06980d500d602945838bcd010202841658e36814b3764035c0ad01aa034c03580a503ca05f474c87c917a105f60e9806b015a034c06680d502fa032c342827f161a020425080c905a6238213fc6850d0e01ac4da81e580d602b406980d5014a1a140f28e991786382c5ec41e5815a033438180ad019a035474b80a51d26074c035868503ca2a8473c41e580d602b406980cd01aa12840bec6850d0e2f345fe89b51d29029605680d501a6032c03581d30d1a1a14344868703ca12945b18467160e2f0c040835f01920b245c680a50dc224c41eb8def06a620d40a680f502be2ca2052c1d303ca12945b180ad01aa034c2338bc306be01ac0658b07010203241648b8d014602940be41e5815a035406680d30196074c5e68b15057e0204058c4af019102b613f80b1014202c405684911c2d02c603586850d0e0a044da80ad01621a1472640b1815a02c416484910c2502c605681e50162393c5ad40b18e461a1469385730d0e1a14035828106be02b413f81d30d1a1a245cf80b112621b8418983d716ae0d4c41a814d01ea057c59a40b186be01ac0588b9e8ae70a041af868700d61a144d880ad0ae626b4718873303be1b82399c06b016302bc058817d80f6016c1888dbd0e2e1dbc383817c8e470a04056849103ca01ac0e986850c8618dc3438bfd1bf20d7c5ce8d75182212645aa8df506260cdc49846e193b62502140c0ad0d0a0a046d886e10e46126c693894a8e471a146e046f786860cba370c0ad03ca1a14611849b1aea3042140c0ad0dc22eb4713849905022ed2370c4910d75119e5e68ba9058a2bfa056c27f015a028405682cb03ca119c721896d1739119e23386e1054a074c056868705960edc18881e500f6016c6de87170ede1b9405981ad13b2184a370c46703ca02b41658e4503a61a1c1db831107660ee402d8bb3010a1ccc1478b9d03d20a9c6b840ad88ce079413f806b00f6016c34287f70e4627b449580b30dbe1e4c38087570dc21bdc6ba8bf9015a11b237bc7f716411b864b581e50fee01ec02d846704fe1c8c4f6892b01661b8c3bd876b0dc21e0c37b806b17762eb45d98dfb1682384c22b85dd086d2d065dd806b09fe398474d8e5692d707943fb807b00b6119c13f872313da24ac05986df0f261c044b58b410f2a2ff25a0c06b164301ec753496b93da2ecc3cac4a51bf11c8e0f287f700f6016c4b5879501661b743c886c500d61a143918bfd172a35d45fc8b211a522dfc5fb4b2181661b7c3c987570b96377c194472383ca1fdc03d805b12d61e5405986e10f061bdc0358723174a2d046e98b9e8e4707943fb807b00b625ac3ca846700d61a1459087230b9636ec03d805b01661b743c886c51c9634a40338445181d2c863428c231b761c8e05986dd0f221c8c394831113b60b424b5c1e50fee09fc03d84af12d6398c5a38b2117292d1e03d805b01661b7c3c9870100d63a9a4b5c4af12d61aec5d6496b83ca1fdc257846705521aec7138b8900f6016c05986df0f261d5c257806b0c1e377c74647f783563a94544446784fe119c050846703ca09fc7228bcc88cf079413f8bcd00d601ec02d8bc303561fdc5ec82b701661b7c37087930f061c6c3ab86f708ce2d1c4f6896b17512d1e2508bc317b206ac0358b8d168e374c5e84a9f8bd22a7a3fbc1e504fe2f34252806b0d0a1a1c35d87f683cb07942488497092636bc7488e17092e124c6d78e55092201ac0e986850c8618dc3438613058a389c6ba86b117f22e6419b8b5110730d7c189893088cf1a146d941e584fe119c05088390c42119c0f289ed1c0e01ec02d806b107238fc0d580b30dbe1e4c3ab871b1c41079671d81d30d0a0794233879500f6016c05986dd0f221b14725844b00cd392e03d805b01661b7c3c9870100d6000c0bd4e3b9072119c71d89ed1c0e38fc0d5807b00b602cc36f87930eae1c6c4f6846700d612b472b8dd31c4138ee2568a8908ce20e43ca8e3b1c7f18840554e3b88ce031c06086871c760a3c0f48e3f0c422e9271fc07b00b602cc37087830e2601ac6dc822f0622276a71dc07b00b602cc36f87930eae1c6c233806b0c4238866d7896b177520e613f846700d601ec02d868517862f6441c81ab1aea0adc04287331792) (ReplayFast.packedGroup 6 0x2cc1498af1052a09ac5f5428180d62b646968e7d15e102ce5e8857f0a7e02cc369427f938206ac03d806b0c8618dc57c8ba51852038402f8db10a7e1b4c370817104be0c4419b8b87036e07ac0f3822f0b361c5c3b787070eda05ec2be80ed09fe053a052c27b011e01ac346868907ae02945758bc9183209ac60b40a58d12023c34683d704f6029413f828105262e7a140c27f01660ee402f839b050209ac14982958c3e309a140c06b1a5a2bc434e833f050205a40db868510fa0214035868d0d1618bc32186870c82053401380f5051a2b1427b829514da0c3408889188737126c05989c1035601ec1498b17019e36e2149c6850a7e2a8213fc0b3077227040d5807b00d62be45d28c2902e2017c6d8827f163a01140358af901c201dc6da8459184509fe067839a81670214035868715ba2f645e880e102e2097c29f869d0166007402287cd051902ce0358add17b22e34342863f0c6e01dc13586b5153d0296344808f0d1a0f5c13d806b0dba072c0598ad517122e7c1498723014a39f2059c08f04f61b7424d82cd0c8618dc059808101b609fc19b82811b8e0f4213fc49b0166036c040827b011e0b343428687019209fc2c1835f07a202944d7427f80d62b6425083d08167017c047857f04f627040d5807b04fe1c8c58180cf08ce02ca36ec06b0d1a1a143438af91a7230a412f853f0dc915fe0358add171a2ea439083d087372e9402f8db88463017c118428b810a1a343438de1051509ee047868d0d0e09ec04282c505160a3c0f982a101b60e6c058457384d62f8a1cdc27b058a38ba13dcde304f509fe04787230d1a0a743218637066e1a145c48bb5168614fc189889e84f7023c4e081ab00f601ac346868504fe2bac5cc8bb100be07bc1af827b073612c42ca8d270e660a6412f8be2873701ac575804506be2e6402f8bc9138206ac03d8c1307361e4c36f8573182215e40b88be28af303846e2457381ae1254059439b80f61c04598427b97622f24346868b0d0a1a1c14e8b11019e229c13d88ad0e361e4c36f80b30af2304c693857e84ff023c13f80e90dba1c8c1cd8045014a15cc36940a5808a0d7c3428d27138206ac34686870a7e2e7c02f80a50f261c44381870517d61b8c6de470586be1a1c4c8470381d21a3434483d70ae705c46e240a580f602921cdc6851a4e023c4e0807b00d62b543818d2d00be07bc369857302d21e4c3888737073637dc370439b86be06ac03d83b907360c440a680ed02fe1c143bd871f04f51c8e1af808f0d1a1a1c14e88aa8e430d7c3428d2700d61a343438add17a214fc369825f0dcb0a6445346dd81d21a1469389c1035601ac56c8ba917122ed402f84990a7e1b4c0b88da700f62c0c06780b30dba1b7c3c887930da21c04067807b02f6000c04546e3872a22b412f8298873b1b8c059427f811e1a34342827f073a2e241af82930962165437287330532097c5c846e58d1a1a2c343829d0aff122c452429385262e7a1cec08f04fe27040d5807b0d1a1a1402f83d1096216542bf839d06be07bc39982990e4609ec12f87210ede1b945f384931c391cce022808101c21a2c04f81d91c321222391c68d0532097c5df439d93822ea45d980d7073915fe3468687053a15fc1af88aa8aff27045d48b031766033c1cec49307390f4602f89c103560f442bf835f0526306c249872285270f44022808101c21a34345853f0da605c412f807705320a4c04f472380f62f4406b80b30dbe1e4c052c7010332029459a457f97522ed45d9853f0da609ac3148bb887a31a34345829d09160f441af857e8df314fc45346d38d1a190c31b8689065e0f5c370457f8d0e22921e8c68d053a1a145da853f11810a4e22a848884ff27040d5807b00d62b545778ad915ba017c06b849306be07bc05986df0f261c6c13d40a581e205e2047c6430c6e1904052808f16d22d7413f8b7316de15ac34e81b7066e2cfc28583130a0225a213fc0c516c5023e13f808f00d62bac1328be2811f02940dd86430c6e1b4c19b83d1014a069c06180bd0c7e1a1c37c89e505260a3c015808f050209a42f48d24850301ac3428ad515922be46968af1062615fa047c07b0c7e18dc04782690bd20a0237cc6f906be1f2439146f997762e245a183130e651b4e0db80a487a3378c052427f80d61be2052c0a500d609fa052c3d1014a021415c806b0eae2b9405580e3019209a4369861d18051d5e03d83d1014a021415c829313ca190c31b81ab1d021f3c3ed87c3066e1d5c13482818d16122c14087dd1c1e0c4c5ce861d17451f765d283130fb91d5e31f86370ead1f763428e5d12a91f6e035808f15d51f3e0758dc68f870294042868705720a3c01382930d1a1a2c32186370f85023e0358af909362b5402f808e8f870994197814d02c606922bdc0eb0e1d0f4605284af0572184a140c68b09161a143438e731336292c1cc8954811f01ac56a8aef15a22b0c159803b01a22a7404740a5814a06340d581a9151202b63588b4c814b01ac140818d014a1be43218637066e0d7c05687c30d0e1f3c2bd8b9107a226423e7c31304ca2d2a3e4c7c91cae1b8473e83d117e51f2629f8e7306262e7a3e1c35f0e471a1c49b46f98e462b92056c06b0d0e2b5474f8ac8814b02940c686430c6e0a0419b80ad00d61a1456c8bad17122d0c5dd805f01e6)))) (q (q (q (ReplayFast.packedGroup 6 0x2c7603a8462962f16cc2d8802c962b193c34d4b1186f61a6a3b3c76707792c360ee81cd01912c1e096830c9607049427b4aff825a13da57cc07f09361d5257ac0811d0d2bc62ad855495df11ec23e83df1a81152625681b50a0615240ee85908e1f06ec074870e95d71bcc3684ae5806e034c22380668b17162c26f854e95c306bc189813695bb137c2ab85850a9d251e1ee8507128d2b660db83cb03cd2b560dc81e695a3140409f4acd806a019a564c02901f203ec21c8ac58bbe178c3254ac38b72192a1e7c651079d2a862b3869a953f0af417043e987d20f9c3254a9d80fa0abc5974a89870e0c1a536c8150461160e18985831b5608ba1e7c3d5079e1a6a525c4a10865285626b84f493db18e433e49e585d60c1a4edc4ad087127662298432938316840f349b5806211044d8c06512ef25dc046499b87660ed41be899a935f03340188062935b159434d49a986be06ac0bc499b85e635b24c8c389053d260e1d280c88af70af40e3857a9297071c4a5471d83da09f438e820692df135c6cf496b87c610724aac4b10f990cae19583270c95252e1658d4e928f12b4218436185ce0d82315c3110759134e269862a92831284218493b86021cb43a083ba8d73359435c4937894213223bac0db0ee924c605c80b7076524ae1e4869a923300ac20d48df889e39ba460c44b1cdd22b6013822a914f13bc08a48a5838e1e0a44fc3dd087120e627f85cb087120d66ac822a8fef388c03347dd895e164a3edc6530c9a0d6a315c62b0e551f3616586148f93128421c47c38386372a3e0c3dd08a610723ccc35d07720eb23c9c3dd08391e463a383bc87c70f8c1f0864a8f17018c40f87228f070b2c1da477f8b461a6a38ec70b0e391dce067803b0ee51df607484c88ef70cd40a74779819e0a9c01d81eb045e1c443bbce0901191dd669884ce866b19bc197432d865a18f419a477380f2380a194c05f06511ca602f87288ee3196c720476f87ca358a1cfc05f073d1db606a8e748ed7127474d476580f2260a3b1c6871af51d7e03c8e6a8eb71a146aa406780b6019a031c05b00c501a602d806880cb016c032417980f605e2117c05f045d09f603e827c82f701ec0bd417f80f605fa234c07f08d108ce02f8232846f017c11b423580be08d209fc05d027d04e602e81388277017409d413d80ba04f209bc05d026d11ae03f846a811b01e4046446d80fe11b2358c64d0d611cc63c587308e171e0c38546ed8f061bb23aac79112751abe3c886ae8e931e443aa47478e921d1a3abc7750ee51d4e3be87768c571e64315473d8e7a1dc23a6c73d0ec91ce639e875e8e6f1cf43a947338ede1de2386c76f0e191c9e3bd876a8e4b1dec3b146b38f261aca384c7930e991af63c987088c571dfc31540178d7a005a35cc6b9002d1ace35980168d5f1abc00b46d980be1b62391c0f300ba37a2390c6651b351c7e2b38d888e37199c6ce44d1810a1342341c64d0d051c5e3268d448e2719346a3470581ca347a381c0e91a7911de0438476813f020404f45c38c9e170a185c65306150c36329830c88f3021c23c428f810a0a3a144c08505110a36042828c86df1a1c1b7467b8c9a19ea27bc65109ed154634285508aa71a142a945558d0a15522a7c6850a9d172632785c88b8b193c2e245c78c9e171a27ec65109f913e632884f889eb194427a44fb8ca213ea184c65306110c3e329830e860f194c183467d8c9a19f2340c64d0d0119fe326867e86eb1a1c1ba43718d0e0dc21b6c68706d902ce04280b28e03194c6ae46ff87ca355a37cc06b15dd1b960358adc8dc701ac57a46e1836e05a40a646df836e05846e546dd8d5a1a6a364c6c90f061c9c16846d3836e059c0a646c3870a0a6235ac3d30d351ac6333867a8b33380438d45838356017c18989468aff16846a44579837616622b9c5950b2e137c2aa446781d2132a1e8c6910d320f5a1cfc2b303560d7c6de839f0e261e0c39c439b8e7a1d6a140c7910dfd022e03c80cf0076022a13fc0170e4a1c5a0c6c029083d023e0478175031902ce34387c081630afc05840ad80d62b82047c06b011e02b4566825316cd02b6047806b015a023c4f6868d0c8618dc344827f08ce02cc129824907ae0a645f1828107a20cc41cd428186be1a1434386f917d502ce233835f04fe023c4f6806b01660a042b9824715c115ce34686850d0e1b92140c06b1d0a34b2059c06b15ba1a1457c80b30501119e04789ed00d62b641298baa84ff023c127827e852b06dc064427f80d6093457040ad95ca094c5ee40ab8282041a047c08f031902960228578811f023c0528bf901562e545e1806b15ca09fc0dd8ea5015a2dec12f8bdc815b12c403d8295035202b214ac1eb01ae124c153805f1c6909fe5ff853f17ba01ac572862f0c7e05c412f827f0526171c4d4868d0d0a0a6446f42938096348a13fcbfd178601ac57286290d8502ae0358ae5015609ac5ee40ab81562f0c30f8c0284f70b1430b40a584f6023c34280a51a4e0a5413f8e11011e09ec34280a51a4e0a4c14a40b39a4e02ca1e8c1bb0d6109fe13f8bbe87371a1c1af8dce852b2f646118bf300d62be4135862918590a4e13f80b304d6307a13fc06b15ba3a64135861d17a902ce035862115dd029613d808f00d6029457585731832305c5e440a5814a09ec047806b04fe) (ReplayFast.packedGroup 6 0x13460fc84d0977703345dd454d820a15346d243f3808610fc1f94df78952152c2ca4df581fa38aa6abc3851aad2f460198bd09a4f007c1ef8d2705d6351a308c1f10485183e30780c70c2137c628985190a3e29ca6f7c04b08c201da6f6c6d50e16081a6f4c56509f537861888baa9bbf193c6334dd588fe34846e9cb67083137460d78d869b9f159c5a34dc58c8a13ea6e0c5af0b8136f62be873d0df936ee0f5822e8ba718342e94db98c1a0e546074db59852133a6d9c0d3054e1d544df86c50006018a6d8cdd5011d36be71686e49b4f07bc1944bc7855a2f1a6cecd931b0536262d785c29b0f0acc5454d818aca2d1a6bdc6570d3d35560f58d54868319a41a087ba92770b9449d4d718c0e1a026b7c2371b5604fa652c38303cd324e6278ca502b2324a6b5c3bb1ac71d1c3cf4d5d8aba1a6a6abc22516d32da41834d55854e0ca26a7c37b06dd35260f582b50461351e590812e8fef12dc3fb875c81b3011406c80769a8b124c23683f10e9e1d626a0cd5b08652f9e25784328c2f02ec05c86168e0f0f7c23b417986be1c1c0bc800300222f9a383c7071be235bc36b88a3000a023268cc37d1a3134f629f817e9a7306cc15b8dec97cf0a945f34d2d835203cc09f4d2789c234961f6864a9a4705840a74d1f855a08da689c1af027d162e2ad84710b15337e20a80530b8d32ce68985a897530ddc5d44cad8d0e0ddc34d4c9d89ae3266337864a98cf1aac6b547c98f92118a5b7c669068a19fa536c66f0a150cf619e8bac8ffb06e45ea45f78b5e17da3fcc5c30b82015c5b747f58712027414e47d587f61034016418d803606323e3c39507791ef633287bb8d5219f214dc29b0d691ece0408085044a0a7a14dc081010a0b6410b829a8f5b085c18747a194da019a35ac7ad03be1ad22fbc5f70b811ad63d086b50f751ea61bf83068d6b1ad43548c1f0f661ea42b587c70f57021c041855d0aa51ea63d584ff0d6a1ef406080bf017a0edc2cb81d7010a020c6598cdf07320d7c3d4813519391f1e3e387f50ae21fe23e3c56d0aee1ff23dac0c1016a021c04087c68f631aa4303867c8f4f15a424547a18f421ec40ef85230f691e863d387a103be14c43da47a78f4e02040418383024a06923d3c5650f5d1ad661383550f4e1f541a986b50ace319c3d046b586a61e8435a8c678a561ec235ac65107061ad2616c21b053530a62af8b46984f02fc05e8087076e023a331c6631b011e9e1c180870102008400c808306a60d243d383c707a6077c04787fb184e069409786510d35309e2b385250fd9308e040808505391f8e0408085053d1f5e12c829c8f970e143e547d58702020404287d185b20a723e5c217053d1f1e267848a8a8315bc2a047bf89be15523dec7c7004202f40a6815502621f2c0eb8d850f7a1f443ea852303b21f5a3decd850f7a148c0ec87be8fa3196c174838d1b0d1f2e01080bd029a05a40aa87cb0d260e2460f87ba8f97008405e81550102020c36f86e1034a1a442b48c1f0fc51f1e36f8021017a05340aa8d850f8e1b840ec87cb18461a4c3e84c238102020c0d286910fa3148c3e88c1f8cce19fa60dc6670d5219fa60cc1ff0402192a4ecc3dd13b1305e23c847d0ab62e62607c65d0d41300e07381b901912ffe07381bb01912ed66488441191d278e25784369393128426548f9809201da3c1cbff18061e0c60781b9075e0d6c5da838707160ed405f82c7058635b40c78185061a1b8412f821d041a085c10f802d183223e44e48ab513c617c451049e38e321e3c3a383bd13c5272632c85ed139219d43c78747077a27a24e4c60d1a2123e655988f90cba18343508c170f3e17bc3a383bd1391306633585b50bd1305e64c8cad18ce056440e4c0f97fe0d6c5da81b9075e303c06383b4981f0e1c0dc8c0f17aa02fc6b6818f030a0c3410e820d1827108c0164c1189be2cc257fc4d715fd1e0e0dc8782981f2f5406480831ad9300e5ff835b176a06e41c383af04c20c340c78b7f1ad92ffe0dc81e70ac6193435383af0d0e0df434d4bf982ba31a25fbc0e901b631f25dfc1b9177d2fce29f846c97d7014c0974be7811a1e244044be38bca090a5eec6a70d352f660dc8bc895f306e45df81e6856306a407981788017126c15880d1011a1b44714874908d211ac005801515f205dc40448a78082229a5eac085058603225e8c0d300c51bae22284ef0dd601925e6c0ef01e631aa5e4c2bd07691bae375811497871acc3634bbf81720ed25ddc97700c526fe02e89be9773015c0164bb585da0eba2ccc2a505a21664404427d854a07b413e4bb3837a03f40aa4bb1895a10da5b9c4a716e52eb6175838706112eae0df836905860eb206ec0dd013d2ea61d082f306d92e961aa87129747048c1844b9f842e0c1a5cec55f09e92e6626f8550972b10142e04b8d89ea2e2632285c0970f13646cf4b7f85860ed25bdc4d909e92dd606f84cc96e70f942194421813a0a8220bc417003e10825b7c3df08312da632385c696cf156426c84f696c70bb46b64b5f8592185a5aec66f06612d6e26b84f896af102427e4b5586fe087c1874b518d5616a25a6c2e5072a0c5a5a5c6450b86170402b83e108312d1e26b84f69687103c27e4b41881e171a59fc55d16612cd633781470a152cc60c48550965f10242e04b298b6600b2590c56709e9)) (q (ReplayFast.packedGroup 6 0x243632385b31db524161be836f1ca60be478549039206242448e85211225240e4828e450a5a240a482c9050a4e2432166c88310a21484433420186fa0b340c48b7b04023a6c2b485971d2a38d274dc0bd1de538d62518471091108061008e34859b2dec1668e95880a35fa729c0831e2535fe74a8e531d3635fa78ec1f31e153c6e783836c850f080c14380c89d2b3c7478d8e949e3b2984539851b13f93c6e288852714113c663568ef09df7020c0118eda9dd7083c7854ba981d2365a338c97f1e32123a166cef10ad22dec16685f70d5a3bec762808101323c745d486711dd53bee2d88efc9dd715a47628f1b0102026477d8f0a9aff299c28a8a0292ff15a41be848d0912064426780c71afd0dae32b865b0cb225fa166ceeb1de21ab41be864f0d0e3c8401280290b6217042e385f904c2092c12e860f1e463c94338864b059a0f346bf80c7086d0b36012856903060d9c1b582cd03b60644064846f09193c9676a83a10306053c1964f23805615a41be864907d63b6c0c8848c9e4315a4762808101323c2c78fc5b3041e171a78ece3f050e3c2a78dc37d0c8a192427485c7030a1d8a775cef103ae1ab25bdceeb16f53b8e77888c696f7159c5bd8ee29e3311bc2674f1786fa3c0c0dc836e9e2b159c27e4f1386de0dc40428f069e23207428c88da9e1f14c428b852d108d3c3605a80bd03cd3c2e1be8f07005a061476d4f099e12147c2998a089e13212c28d886c9e0f0be417d802c9e0b020c04081a49dc7159c77184f49e07069406d81e69dc7231c26d86490c8a0df42b38b410ec63b8c762cec509193c0624680df099d3bfe11085c49dfb18142e04efb8c9e1a1c17c85b30c953b862b38ee09df319b41208ef78b5e17e42f44d6b9ad61a82598c5c11662172277ac5e9095e10c2779c0c3038e35fa778c64f1a313bbe2fe867c8f7b17f43de4eed8bfa1c5a0fac1f51aea07fe2ae84d1040207fa0fac8ed03ea3bae20788c683eb07d4774c55916f507d647681f5081e3b9e1ef8d3283eb07d44634ee58ade3a920fac56509ea1594043864509b6171c23e849f091e013c686837d03ea3b8e0cb84fc9dc3049427e4ed98d0e3b6276fc3951ca13b7633685b70c953b6e6b6836f05860a2276cc2f319393b5e02a841a9da716cc10785c29d1f19ac3254e0b8cda382a720c05700a613ea71fce3f05111b06360867492770e5449d43bf859e0efa6cbc5691b2d38fe2d98e8e9a331a1c68c4e3980ae1072692c52312e12ca62e485c308262ca2100c37d0ab63b4c238818909a2154432286490ec60dbc2e3841304021ff2598c6470ec50806049820103490c06172830089a315741be8e3888eb0fac692428d8a22148c54641ff9c7e390459884d1010e0a341be81891822031c06284751ab615440d28d7f03fe18ec0978d2302da075c19983b49dab0ddc17983a106dd38fe01380291c7d3b4e273818b0aa13ab675689289da30f9425384788f231e443cf4ecf84360a62766c511151d3b2e2b2847f093e13d426d84d908f92c463438b109d93127c2674e8b87023a2a763c12100593b1623e849f091d3b0e50c853310fd3b06296853110993afe06283b49d7b00a400f812e9d7710143e944c189820322753c389013a3a9a5eec64d17b93ae6270802c9d6f19841ca86a09d6b0724064420183aa04ba0f9c20103e6170a759cea506070c0c3ce4eb18a46149c50d45f7880a17da756c39511f93aae07484ce9d5318941dd4ea785b23972752c65d0c1a1a7a751c275052209ca4f5c60d13d52ed65da8c309d3f183453f4e4f8a4a393a74dc5170a5a27ea74cc02d05f63a5e271864a9d2b28742878a909d270b741504e918186079a747c1f30b8d3a362f485fb08613a2e16c82a09d0f17e42e14e858a4214345064e83880e123a740c4131cfb089c2e3430386061c62607c60d181d39e60da80c89cef104c2474e758436171a739c21b0b9139ae29085231449398e29085231459398610d85c29cbb086c1504e578a2a299272ac6050b9107e60fc82c1051d394e29085230a1a283a727c5210a1a211a726c51710bd392e16d82a09c8b148429189088fef03543fb4179855205e254ec1ab1539045e0208116982f12ac60b45d38cba174a6a2c3db1a89160e1598582959312bc5644ad981ce2b6269ec1ad1a7932763288c9c95a306c45684e4381a20232601c2bd180526d606889b491470abc451476b83661daa71dc0310ec938d62ae8e3a9c03124c7004df7838237da5d1c38717451f4e2b487d29a4706dc6914be385922f8a6c5c3951b1530462ae8c1096ab0d245aa475b819a1d7a035c06b0eb538b61768e2c8f670e143d94c1b8d4e307a19ec12306790d5e1ab8c1a984f1a1c6134b319c6a390404f428d88f611e401583eb16620a32720c01d003e38fe14480c708f138ee0c485529c7306242a886491ad938d605c80bb051200ac23c4e3189620b140644e2f8bea19ea5d2c607174938b61bc836c822f13bc08b4e27902a018a3c1c3c70f053886176837906dd09ee255827a9c3b071c2ca4d1f83de347a70ac5ed1561384e2af84f68bdf17bc2f88ab29c2328bc3068a28944328942f68a20977700c45dd413d9b5604f2707c1eb056608ba706c4d90aa1382e32583e31c0f16dc0164e0387ba2502700c3db08d937ee1db83b506ee35b26fcc5d717cd) (ReplayFast.packedGroup 6 0xa3a79bcea1011d3cd61f584769e670ccc19781c3029d047e1c3811e969b12b421949c38cc22d324c2c9c3071a2612787c39107791dee19e82eb0ef60cb223cc55d09ce061c23c8ef39696155223cc55d1de6154423c81871ab5047e10a8a73023d24e633684c90c9511be49c846e823f047c1844f0987ba35024e8cf0f1e11265e2968996934b27441c889a49e630ccc797c1010c953cb62e186470b6216cc1868db3823e00b2539c2ef05e200b2264c2f5099122fe45f88e90a4223424c9c0c50865132617b802c8947128c264497d92fa211429889fc92fb14ac291884a9293017c6d9446f93260e644a442cd88de0b344be8a729e5733c434e8cdc946319bc27182f70c95261e2b38d0d005a048427b43679462261c1b34f298cde3662793c09d0f4d3c960a3832c9c9f048c1874aaf8c920cba497c391072a24ba518ca31150e148455749878a4e148c50f483b871a20ea481c90310ee15dc43641ff9c9e07fa43ec87d10eb15b443a493d930e0e6449e4939872a0e4449c4bdd8ac62f72791c0f901f6192a790c0bb018a079a78ec1bb0b2d3ad60ea8eb49e3315a42464ef38aba153a6bdc4e70aa10c0e1818d7a93070e8c4c14a6994d23bcc294850f10e929a653488690a3a2812779ca110a26214a771cef30a2214ac4384a0394063b8c2948513141d3c2e78585270a56203a785c8b90a66204277ecefd0a4e14ac4274efd940214cc432485f8a4e14cc42f4e9580423a5277dcefb0a2214ac4094efb9196147c4084ef394ca147c4324ef19de2149c2888a0c9de3280428d8a649dd719ac2f44a0394ce219c28e8a029dc72144287887291b7234446d851310393b6e2b1848f880612fc27e8199091d3b0e1ee84349d6309d447c826e9d370e541dd4e95803204bc7824e779ac61a82722c3950f223ada6cdc6650d4e366a71fc37d0ac61a1c5ee4e35898612ec0644dc79b8e2a346c2896f1d85371e28d851f1b8d381e2b384f69b8f28643b1887e9b2f145c5314d2f8cd6192c2dac5b51c0d32b6106821d00592ea63378d2e974714ac288886c873b0e74393857c96ff15dc51e48ad80a622b25bdc3550f792cc62b38a148127024c47649eb86b235c248ec3590d01240e2b7857110d51fe61a3867e8ec7100c7704671803a009c09744c1897213022a0c6070d61104e28583c9895a165217dc04d025d024e049867083ff104c4fd85191089024e0ff809305f6246a049c09303120df417687630e021504778891d0cf238841e486ac8a83150404946dd92062824289884a8a830df45bd82ed03121d8c3808e210aba193c34389eb0a821b720ffcb3103fd15061be82ed0ff218042a04b31918e024c0c4837d05da1d8c38085231de2247433c88f493d715741e48cac92fb14bc50144d581d2079c06284cc812713544638405045a25f4049860512390d2e1a58ba292fb0df43008b311c6a17022e2c21f0b89135626a809305da36a426a8f19118d24761be82ed0a8206141c78efb123a17042e183ff0429135630184d48ff30bb41be87f889ab0bec4be8569045a1ed426a83ff13d6246c5bd88cf12fa08b42b487b509aa0ffc4f5852105f622524f5cf1d06fa0bb46b68185042a2ca24beca4f16f628e429088b69207143c294886c88271454297885e871f04a4114830c85f70bfc0ffc09303fe1aa4771409f813e0be602881a483ff2dec1be8ba9071e15740c481ff1d36104c17d890d0c92155404382f885f706241be82fa8d3f0d1434044d5845a27aa1c7cba911ce024c1c788c70b5e15a411685f70b821ed4481438f92fa231c5bd841302ea233c47b88e10ade13541c7869e92fb231c1be82f31df608b44be840513d724742e0497d8cd22dec46785210a4a1a041a3884e921b35b45bf836e8d3f24343308d8b13d61a7a486cea512f90bee179854085f3243417c82fa9753180c04944138ad20df4598840508261ed45d44d1185720db25a5c4a908f11fe66b6836f058634420ffc1890aba07fc2a942fb8ff22d2c2aa42f98a822cc417c82fb0fa934be1a18d98813f069406d809e9a2338fc1448c11803a00ac20c4541921a1d8c2e140938126231a26ac4d50a8125fe11085c892070ffc481490587fe171a481c5f91dd6170a338cb7b119d11be33882cc8403148c293852b109507d632d865912b9024e1be81f5121a024c2028efc81273c640fa81db0ad208043da80931822137c2c5858d0aaa133c239894f120a0e8c06440938ad23c643da81f516f608b45d485eb0bf2240c04983ff120a0e2c47a85230a4e38446888a1e812715a43da822d03b60df448685c70ec63c1c0498d7512fd024e1d183a5019211bc0494903920623d25d4c37d121a17042e183ff1e0e1d8a4a7c569013239da0fac083031208b471a81f50b8617041ff8eea845b15a400f809908263b120facb7b1c6a07d4116840511ea3ac4481ca710a5a2802338c5250a5228721b3ca750a5a2812116c0830ad2171c302820f1e1606445d4867083eb38d42f58f1916f607d41ff84050b7e17e448183a106ce0da41c5822d1d6223d2116ca8301060dac53886751e1614b43c28203129e1cbc11682e50cb60c520facf19074638d40c181890106171c302820f1e16365c69781f50127365c2b4848d0126371a6cbc5691b2e122423780c89c6b020c48ec5b30b623c2a489c6df1a55))) (q (q (ReplayFast.packedGroup 6 0x20c4528c03185618845e941f5887600cc03486c50de638a4229826104ce2d3c5be8bc501de3e342cc8b6b17ea2eac13e8bae822f2bcc2298ae681af035c019864f0ca2194c487807502122a345f4850702e6194421585cd0876055c06b80690d961c9429b81f5021a19d43c2872f0d8e0ec436286f30ee203bc09d8599022d1dc65ac845704ce2d4c3138b448b3306bc79d411785ca0c5c077811481af01d40848a8d17d2141c0b985cd0876055c0868af3158e114c22b825504c2099c0778ae715da2b4c5678adb01ae39ac0f28d650e4a045c5708f8d027614dc571877115961d9c5d5859915ad39ae0f582a70e2a08bc1898ae3114a188457b4cb38c9e19445374be9951a01d421d8157021a18b4319850b02d232cc5f68adf17d2115c019806917ca1b2c2ce87250a6932ce2778bed08a62f7a546c64f0ca2298c0ec864d151a193c2918a96951b193c546497981aa3df23b3c65b0ecd22fe3268651117d24261a18f68862b286473589fe821b043418a490380961e4a3cec64f0ca21e4a18ac903062a19343278a24862b240c3ce83150c9e193429081d9154d240e48185f1104d240e18a81570a4e148c48143158c9e0c5448485270a562132484c64f0ca2209c2998862904f193c32889fe862b193c3268651100629ec08883149007193c326888a862b193432988270a522422086cfe30c9e1934329810d085613b418a879d8c9e19343288a7a8f370cfc19747818c5a18cc0dd81b70a151a862c38cb289db193c7f4852b0bda221a18ac9230c9e1934088888a821b3f8c215810d0c9e193432881d9156504360848fe30b9a17b40864113853223b2086c64f0c9a19443298a7b124613b408681130c9a193c4bc8abb0c1a0c522e6c3431ed50c5632e864d0c9e200c329892302ae0b947f586a10f361e743c087310b5617342d683149fd7193c326839503ae279a7f4c64f0ca23f9e2f68a769fcb042434a86971e093f8e327864d152e193c7f1852b10de07641464fe38c9e19445314fe18a5621ba481c64f109a076450c487d920621f44424fdf8cda0cda550c65107122a827eec651065e0ccc0e18f31193a053a7b6c28506e5246600e89189b6f034c6db4f3f8aca103c27a44b189623db20e0c1c11e7d3f6e0158023003a0df478d4fd98d9236da7cdc5671f353f5e79b83df011d3f56614855f0d7b015427a4007802a001c103c7110d7a081a4f2c33b13c93dbe04282c51edd3f4e1598234955f18ec5574fd1819a019a7e7c4a1086d3f362b284fc9f97358c3e34ded807637b40454fc9804a106a7e3c0f302713f16079817a8e0f12a43834fc38c2617a27e0c49f09953efe2288e029f7b00c40324fbb80363eea1b1c2e906c516660f685989f7700a420d4fb9805600a417e83e29f6f172c7dac1eb04613ece23f84ca8db71cdc36d4fb18cd20d146b84faf81c206dc0f34fad8b5e17d42e14f03836e3c0a0dec0fd03793eae023812e9f5303840f34ab3954629dc2918ab29d0f129c1f2843896970f7c5a546b98b5e3a1a18cc0d904d90c5618c831500ba1ae27d3c0f502a13e960e1815293070ddc2a8855509520f7c4c18f129f47077c1ad4fa18d4e1ac27cfc6670d0127b61a8821f1f3e0c1c34989ed0b853e7e32385c2975b04b45d64f9d8c8a15442aa83ed16950c5618a8319035e04e277dc6490c7a142a46dcefb11b51da62be817b1bca1da27cdcd0d09e93e5e1bf8f969f330dfc10f8f969b230ce46c84f97867227927cac05713312dd62408b749f271a9c33d4d038932125424e8d029f230a0c0494dd78372375a6e4c05b1b913e3e0d885011e7526c622289b08dd700cc3754f8d835204e21e1c3cd07861a6a173c2e70e8138362ac8e0c9f170e0c3288aa09f13034c0334f878d9601927c2c34306593e0e1be836e85cf1cd417383629f03159427a4f7f8c8e18e41994dc59b8a171a13fc1eb04fe383a78cc09d1e31393e1c38e4e9607159c581438f870e0e3a71ec5571c7935ee2ae8d7a9a4703d469147f98cd21a9c3fc4d2787d6349a717c6651c5d3df6220803700c90b7638a86cb00c6001411842d585ba0b540644f7b87122f727bcc04700ed3dde2fe867a973f0e145cf4f75847e17a27b9c5c11da61f527b8c2f106113dbe0748e368ecf1d9c33a4f6d857e2ffa7b5c0751ed3051c0b94eff85ee0bd42d784250faa3bfc2644f6785420a7c16a828e9d2702447494f658102021c2464f638106021c2aa4f6182922d342854f5f82920cca59ac147166a19245ae4f5d8c7a104a7adc40f0b81394e1be8083010a02f405f899b1ca53bd62d781798cda090477a40cf819e05e26eccdd9011d080e11c820290530e444144f598ace3c140928f0c9eaf16cc10985c283e707cc1474f559bce023a7a9c0b91d213d460da8da49e9f015409749ef830e04640d24985930a27ba7a6c02d030a3c4a114c2f31e51047e114811e97672ecc0b94f4b8372243251bc531146d3c460c98e3d8b0a2e62474cf1111d11b9671e86e49e9310047a3c4db09f53a5e3358e969e8b06e449881e69e87020c0428d6c9e83336c673869d19d1266604389989e7f071c1b74d7b830e35ea64cc4df19313bae77584309e7b15cc2a941bd837a053a721c03d1c8526860de80fd029926661ef802c932f265c4cc85271341265e29189969e7703bc09c4f398586) (ReplayFast.packedGroup 6 0x263c63a49bb848e31d24d1c25518e9263e0d386e102d203f40a98c6b035631dc1e3898d977e1e0a4bec26b18e9160627f850718fe133c24e869d036616024bdcd2d1bb60ac2166c4531bf10806166897d040214cc2968860928b14ac2988a6e926b27341c889a2908325ec4f4838d137520ee41d89450732263a41dc395072224d2418c82910762102308c61104ed20a64148830930b11bc4c2494392860e644c649d389922d724d5c14b14d920ae15a8eae8f3b01443ce4829905220aa499c391072a24ca072c0e51ef1269e4b089a7071a274a383c9ab12d20e344eb45438906150c38347ef803a00ac20e47e9825a1fba3dcc8010fd21ee2402c24104e91fa610d86b90fd217b440247ef870e159c78247e782463c123f2c7e50a22148c3f747e58fca145c3f347cb810202143e54ac78aca103c7b249a58812285248fc55f16ad0dde05f80bd076e0dda487cfcb1b15209e043808109151fa63f4880690071a1406080bd010e020c79e47e98bd6009441380c108721ac43f486a90cce200a413c7e916f617ac33288039e1a19ec34086910d2605b478247eb81020214349829e8fd3030401285eb100e3e842188d9b08710a6e1bc829a8d3f19a434f47d18f6a10147b2478d85e63d0a1b9c08501060bcc1b94771817e02d4170475381020214616472f8d221ac21bbc081010a0ddc35a83810fa10dde042808306ed0dc6042808306f60dc21bbc37706e10de6042808306f22d8a382cb731496122a17ec02b00520bf2359c2171c9d1abe14f8e890541062e1bd818b050a3c6a0c5c02d03163c4a350c4151cf9174e2d98213168116b620787d31d963c622d5c3911cee3c3a1fac0e111f10dbe2f6891e83eb0f1c452410d81aa034c5e5410b9d3a17a200bc65b1b260c02003c10d0d2a193c3478017000e13bc08581111006149c29181f5109a21fc08b85a883eb001c086801702160444401864f0ad607d4437852702223acc327884d0856221a0fac007002e042c088864f1119043e24080df1f81042e327864d0ca6248c329864f0a56208a003c64f0ca2194c48780070c9e1934328810b0a6229ea085c0170215001e659801703ea001c085c6510c9e218a003c017021a042431a86970c9a19440ad815f0216043c2d68a87000e036456f8ac707ea0cfc0c8831f06de269457140078d2a1a5c326865303be069400383110b5516b62998826800f1a5434b81a50b5a174c5798ac7158209541308df500f22b4c5678ae300be09fc0038e0e8ba7099412f826b04a62f4c5c18b190ef22e822d6cbed15be2c24134826304ae2ef45bc8779171d16ae1ad89a116910fd632686531f462b7a0fac0170c9e1944431864f0ca2298c327865103ea29f2143c78103ba02520fac6510c9a193c53d842b021e042c21d810d0d2a193c34786510e321e146878a770fd61fa475281f50ad616b42d585a90d5e045c3a583f483eb1e343a985d281af18b4319858d0296142a04ac6950d1e1a84064401783ae025406b806d0f3a02540b8810d17da193406b809500e201b40fa864f0c12098c12b826916f2005c5ef864f0ca213bc5314017807e172c34a86310c6a2f7c21e8be5171e2ef4217842d0e0a132c02f81eb054e07447b282310e223734704808b161212045f08add00fe0f6c00b80ed01de03c40168b4916ca0a1c6df41f5812a04340fa8c0b04d62f7a0fac0d70c9e194458d409581ae043432786510d661cbc3b8809516d62d3c0ab86b301ae07d43978771012a2dac03486c51bd6193c32686510c12095413082671636172c5cb8b7d0bae2b5c7da4b6b888a112c604409581ae1acc397877102ae0434327864d012a111460586090bba175c13082670b962e5c6068b7d178a352440a8bd0812b035c359872f0ee204343278651012a2d3e6058b1b89de27fa04ac1570d66035c0fa80690d961c9436387090d8a37ac250872f0ee2193c34b864d0ca218242ee85d704c2099c2e58b1b172e13bc29a859b01292c6e56b8231002a07ac5be84ef07e12b5e15a82a717ad2b2e0f58a8d854e08c23b8c62d0c661dc40b487030a16380a3b8c6510c9e105c0fa86950f3a007400c805100ae122c37f8b730686055c086862d0c6605a42858771089601a436286c71bd638245468b830bae099c5c2862116ed2a36565824d0bba2f8c5468bd2959718c43168acb04e212c42f44acb8b96175c1338a8d171635245eb4a8d8116188458d47718b96016c60e8b5317022c4c2ee85d701de01e40668b9b1842018c0f58d49000e2f0a397c6b301ae07d40ab810d0e5e193c3268bed17be18242e5879d0bae1774028805717e22e3c5848b791a920334713472f8d66035c327865109de11144ff46b381ae1cbc3b88adf15ce13bc567864f0c9a043457986090b9607d412a826715a62b6c02f82a703d608c43888e09104e10f457686b301162b02359c4a101be132c2408ae900fe0f6c35980ef02d22b1a04ac8b9099e131c04a82a08ee31cbc56780d70c9e19340868af30c12172c3288adf04aa099c5698adb054e07ac11887111c12022c56080510f811cbe0868af304c22b7a0fac10d0c9e1944017803300822bcc3e08ae6822f114422b8c0a81af2fa40848a8d0b9a01d421d8157021a12b4283817301ae13bc08b803300d21b1437981f518162d6422880ef1f1a166460e8b711802)) (q (ReplayFast.packedGroup 6 0x37343658c6f00ca001411b45e7805215d421880ff027635945fc844b0d9626f22bac0ff087615d46b286cb040e30bc2f38c6f06ea31cc5fc89bd872639ba4bec45708a22fe46408e5b18f10dd60bf805d0576301c1ba45e7840e30bc2ba8d650d961bec6e6843b056a20e42f38c73014e01722f3c43b056a179c03348399f12179e002822e8aeb03fc634802902fe2bf457d85e718ee15d405781a918d6081c0818105185e04ec21c8839158a31f45fb8c8308ae364c640413b81fe31a407684ff17f204ea41cc05d18e600a457e8afb08722b14606457581fe31a407685748bcf03fc63480ed035e15d609b813f840e15d202ec0ff18d2017415a80ed0052179c15f82bb057a0ae46418c6f18ee31c40d7807d027e1adc2c18c7d1072115c64085cf1a3e373422c86fb185e2fe45704839886210cc27f85cb1a2636ac68f45e7804205fc73f439b9b4e31ba1bace05190504fe6fe8e25027e20e468f42c1862608ba07fc2b501da00a407e8c6b00f60e6c2f382c119060afc16582c5059231cc63b8c7118de0e4c1af805f01fe39ac63f8c0918f634f424c8ddc81ff0b04641810101fe2bf457d8ac485830e6c1608c7305720aec6388c6f12fa1c441ba85cb178d0dd61cd82c118e60aec637805f0bce03f4635807b056a25f46df8b3d0b0631f415e8c77057231c41af80ff06ea031c0148439086635e422b8c7f19021a742e789bc92fb03f4635839b058231cc15e8c77057231c41af82bb18de07bc15a8dc310110b064be8c6f040e30bc02d80fd18d60e6c1638c77058231c41c980ed047e36fc54e497d8726179c1cd80c701fa31ac03d802915a231fc24e8e77185e2c242e585cf12fa10ca584c3931aaa2c2273bc5e701fa31ac03d82b50736031c08080ff00522bf457d8bcd1cd310ec6b08d5f889e32025e6ceaf1b922f342e580371902276463c4ad180522b4424b8c7d0a0e25046ed4ad187260b442f380fd18d601ec15a839b018e00a428384390862172c373c43b1d5d179e1cd80c7017203f4635810101fe00a401081ad035631fc63b894b190605fc57e8afb1b26141c6408d5f08710e6e010817f073603245fb85e719062b443108c728bcf184c1cdc5e718de39a4248805f01fa31ac03d82b5095a129c63f8c7b035a14fc373839b1ced39a62c18e689cef12442354c09982e3022735c507181139a62508c7c9b7f03fc07e849d093631fc63d8d791d0d0a261478d4f0511179e5a7810101fe009c57e8afb048617862f085e70c950ad615a8e6919060aac6df4e69895e0ad41518e04856b0a8c63782b51906184c63782b5095e320a4c6c15702fe2fe463a831f078e26340a9498f8366263c18f8c769c6f05fc5dc814e9283115c4a04c07892e126c63e8c0718f50ade24b82b70d6d37d615f8e368f170c4c09e8fd28d7f007c03b458381aa0b42156c6151905069e1898e0e82ff0b4435f82ad1cd605fc63783130f161bec6e6817f18de0c4c2c18c81034e361c70780d318da0974639458382fe31bc0db81b5037231a46358c77062639ac3c585830df635940028dcd0d9639dc2e58fd29a5b207c7374bcd856a20aa4ddcc19051d1afe0dc8c768aeb2fe4617417f9cd239ac6df817f0727034c168c207185d0ab60db8c6882ff31d412982ad18ee0aa461789bb0d9a1afc0dd8c7f1c46016c73e82810de605fc16842ad9cfa1bcc15681a7038606fc6348bcd1bea04e46418d2d17c505fe0d381b7036a06e43c58c6918d62f3463b8393071a04e403d817f0aea1ada73ec6c51cd226ee4dd8c8104a2092c6398db718d926ee6df80d311bd0ab64dd82ac9cef018c03480d5088e31f4713cd2918f10ab663682ad1b7d1e2e0db81b518d21c8c63542ad855a30bc01a831101a631d41908c690f16389a735c1b717f139a61568c2e9c4f06d46354df598ea093412a8c731bb7187c6404dbf98e6369e1268c7496af2d5c7324d938f72032415e8d6f8c3e31ca696c5e509fe00ac604c4af08712d5e01a8bd095a3039c14a497d88b63202103c207055b094c63a4207855a31f422c8206855b2d5c637897d19021ee407084af15a231c415681ef1a5a032414a81bb037206d46348c7f18ee31ac28083131cd23022696cb5712fa320415f8b638c5231ca103cc6f16ae2b4463881ef01c22d8c47c807718da007c0178be70b96081c5e34b57990625f4640861f16ad32ce1338c74985b0f6c1f94ad1895e038404287fd058a31dc0648295056606ec0da8c6918fe0c4c5e68ad10df637346dd8b08981b1884641400f835e0174189800f0d6e387c7128011046d003e006800f1add302611b8dab1a59161664180b9092e127424d8c7d18fe31ec2158d750b0a34ea5fac0ff1e5d25564aa8c8297d305346344799854a3f643cc880897c3141c63f4bd198ea091c6364b09961231b25e1c07d055e1ada5dcc16918e92a2e2498495092e31ec63f8c83010e3a1c2588a8b18e52ebe40a8234970b0f8c5dc4b6581aa019a5b1c17118e92d5e639826518e92d3e1908c7496930c7463a429181760b0c14882e0963701f46d3482b8b9e1e844154b0984be31d2571c1b3035631fc2a58c6a95bb188463e47a18002003c3d04a8b8bae320456e870315152b760dd84ad0856165c2d08a8b8c5231f24f4c0a3035e31a428381bd02ae059c7378c2e93af31a45fc8a8a939b) (ReplayFast.packedGroup 6 0x1bfc01780030726131463782a709fe003c634850507ca12841038c2f15fa2bec6b0823705ba1c9c2c0423780ba05fc0ab814d063631d2053c4a1040e30bc00184c518de05fc5ea8d9318e2320422b8b730b9608dc5e38c791bd600dc36284451f1100be00184c518de0a9c1038c2f072605fc248802f05a22fe463b8bd518e2175463e80a70b0a320c694849b18f231ec01b8b7300c6115c3628c811bd6173c5e345d58baa31fc00184c518de0a9c1c98207185e00bc1688c77092e124c6418c7b010e252a2c2c17f014e320c24d8c7b1bfe124400184c518de0a9c1c98207185e00bc1688c7717aa31c42e58585178e1bfc6f586c512f9029e2ea8c7f0006131463782a70726081c617802f05a231dc053894a8bab000c2628c6f054e0e4c1038c2f005e0b4463b817f092a127424c8c7d190631ec1658dfe805f081c6178003098a31bc02e817f15fa2bec5dc814d029e0c44282850718fe125424e849918fa320c63d82b5014e0f946ff844f058a31c436c8deb0d8a3e24572802f18f213247058d2882670c4402e817f02ae04cc5f44575835e31a418889cc84fb00d403386c51c5209f2262c4c50592320c00189a31bb513162628c7d02fe128406480250f7232042ee845714950f161e28c74898b000c22ec2cf13462d8c64043c5931e06c46344003800631ca11bc45d1f65000e0018236873711041ed8b650d8a1d24234413b8e1a1b32001c39b00061ee40bf85cf0162320a001c3c519061ee41038c2f02fe131463785751d1203246388003057a2f1c63b87151bd61cec39386c50276081c2278c2e898b0f142628c828b07055c0a644c585761ee40bf84c4827739bc0ab813b17f115d63dc817f018e13163e7861d18f90f163dc817f01610ede5f08c68855b369c63984ad0c42320c16482ac873f0a9c1c9805d02fe388c7128e6f1072055c5fc831102990c8e64085d719050b4663481af13ad0ab631082ac859b111463c84a113b10ad6640823718e631d41c984a5056a0b4463886c5059a31bc16485d885a3081c61780e9094a01740bf8afd15f60b44737806702ae2fe40178037006a1b840a78c7918da0c8c18d845d0b7e36d44b542d1888a31e42eb89d8859b01746f58bc70db2172c18886e118d20c4c3e68c76856b05fc7b7429187ba0b3211bccb31901000e617839318e60aec63782bf1906173c15c8c71178e1c54393873b057a31dc0018bb9027701740bf814f029a13fc283831118fe1a7469c876b073e0d7429e8104800731a45fc839318e60aec63782bd18ee0c4c15f8c830b9e0ae46388bc71bd61b1438a8d650b0631f4051878b026e13fc00180690876111c7018c78820b369463540ff81d637d2053c05d0046006401287b91902175c22b8d4080bb04ec02e8c6f0bca17746418c811b4e35ba02ec207185e04ec2e5805d062203fc634802915fa2bec18980a718ee31d405181b1035204cc63f8c6b095a0f1c0818105175631c45e38deb0d8a39a473740a78052008400d80ff18d201741898c77056a04ec2e580a7040e30bc11b831102fe31d41688c73078a0eb478387cf18fa160c58d8c71175631ac083807b09c60ca475781eb087631b4148843085a303fc634805d18ea0c4c63b83c702760b442ef85e3095e0ad41c980a70b96081c6178b1b18e203fc634805d062631dc11b83110052006c010802702fe2bf457d83ad17563a64635843100f61b9a168c2b5014e04ec2e580ff18d201741898c77046e320c30f8c810276176c2ea8c8300ba0c44014801b0042009c0bf8afd15f6188463e89411d320eda11bc2bd058631cc63883931635029e16880ff17f208dc05380af092204ec2e580ff18d20ad407680291cde10ec21884ff0272359416e8c6f0bba357a11bc0af01fe31a407686c50de604e427f8237151631f211bc029092203b405780ff18d21b14379813909fe10c402e817f08ae32042808c7f046e31cc2ba84c50b2d15d63628deb092204ec2ba8c6f0bca187c64145758276172c02e80ff18d205fc1898bc706eb31dc5ea8c70846f03fc634802102fe15d209dc0ff18d203b4014813b087210cc27f837518fa11646178bf9046e02bc0538139103e25f211bc029027610cc1ba8c7d08b230bc2288c79006e03fc5fc843b087213fc63480ed046e31fc0d881391aca1b2c034423786ea31f409d805d01fe31a4010817f046e31cc2bac57b01d631dc74e831318dd08de014813b08660dd463e8459185e115c64080ff18d200840bf8393046e06bc63b8bf71296364c6414375827603fc634802106ea31fc2ba81af18ee300c63985e78c4225522bac029027610e407f8207185e2fe42c18433087613fc63480ed1a5a04e21bac58301fe31a40d8849505a208de014813b086610ec21c84ff01fe31a415a80ed046e04e44df8d6500023e1a11bc0ff17f104ee07f8c69056a03b424884ad094e128463f8c7b18fa06c403f8583027604fc4df413b81fe31a4256850118fd017607f8c69056a03b402e8491095a129c2508c7f18f631f40d8807f0b06140470f405d85a201746398393005215d421985cb086203fc15a8bf90276359436582dd18de177446f8c8080bb08dc63e80290aea10cc218802102fe017407587cf1bea161211bc0290aea10cc2e5843101fe0ad42c18207185e179c09d8bf9089631cc37d8d6506ea))))) (q (q (q (ReplayFast.packedGroup 6 0x2e722fdc5fb0e2d17be1c082d91d9d179e3068abc88e7156c23983ff0919178e3888e090115177e2db828e8bb3176428d885e8bb3176428f852b13f517664228511108d07fe0ff86dd13fa218428e8a608bab244c2d445858b5e3a3a2c1c0e703cd160617e83e88aeb1a146ae454984da0b1c12144c586fe0d34183863d0cfd11ae26b8b4709ea11a602a83dd0835117601e83f10db602321e2c347183d0ede20285c8873f29b40a48c12800b126c002439b87d210c21c9c02700563044594841c86eb01544b54369860a2faa1afc49f08ed0ce607886ea866312645f9432981f63ae2156c66b0482366479281470452192432186350c8e142c49884ad038e10b40648939057a01b4156826c864b24bc49f43238bde288216ec62d0c6e319a168c34f1c9d0b367b98ed3162e1f544bf42cb86021e5c75b42c5870a29cc18642b5882237a2156c053009205ca155cce119aa0d7c65a427f870a085c4f2423786fe0bac7cb83391cb20f5a11acdf1046a14ac2988a60846b37c45488df10a4a299a117cca31922056462641f583ea220c433850d10e5081e1038c8902be30d2103c15d02b630c20fac1f5174621820fac5231c9907c631d8649066107be155877282ff17b4492417789ae3cfa09bc6871c8e0eca099c4031f99041631c8b2e81970e1c58340af87fa13e2054c6470c720cba03ec21b0d71018e24a81b30ea901762428ee6805f20a44188395073220ca007c0ef062609fa006c37f1b2100161ed8468800701444cc40018006039c6398001055231dc1528c710556320c1538c6f16923452000c00f0006032c1038c2f000200345fb8495092e001463f8c8318de0b4463a81f518ed00360008311001a31bc057800f18d2000c0658207185e2fe4471400d80062fdc002c495092e31fc64185e5055900060828001005e0014637800d064a000c5fb800f18d206c463f81a918d62bf457d82ad0a921782006c003000207bc3628e29001e31a40d48c6b005e0014637813318e6032c05c8207185e05fc02e8c71001a2f4202ec1db175500360f68798800300bc0028c6f0002000c065820716ae30ba000c00f18d2000c06580b9040e30bc02e817f15fa2bec03e807f00f602a4000800d18e231ec635806306d21b146d286f30a8a04dc1e1862a800b003c1038c2f17f2000c065813318e600141dc86c903dd00160998c73005e05dc0028003001e31a45fb81b118fe00bc31486210646179a0f7c00317ee032c10388c1185d00160998c73001e31a400180cb0176081c617805b0eaa1adc6f989490d8a389400284ff1cde08c421d8e6c82ef003c63480030196081c617807d00f602a46388c6b1bc2238a099c0e7000500be0998c6f000600bc001845d17ed04fe0f88b848267003c6348c77035e000c0658207185e361c082c13f001f000c0738207185e000c007844b17ed003e007850718fe081c6178c73020a31bc00180cb073e1d740998c7d092a167425b413381d2000a082c05d02fe04145a7814c820b31cc007800301722bf457d81470a0a14240fd824317c617746ed8c82805f039c639400f80ba38da001c105000612b41e28c7e8007000c082802f18d206bc63b81a918d6020c0d88c7f1296320c0078adc805f04cc0078c7d005e000c2628c6f054e081c617805d02fe05540a7831102ae05dc3628deb045e08d400285cb1d0e227c63d839b18f105de099800f18fa081c61780030726029c7378c79087639c2099c00f18fa081c6178003098a31bc1c9817f026631dc5ea8c7102ee172c5e38deb0d8a26344604177826631dc082800f18fa000c0bb8c690362179c63f4177801e31f401784c518de000c1c98207185e141c63f844b0b3a0e7c3ae84b6826704140d781b3076d04160828c71010a003c63e800302fe04cc06482c5181904ce0078c7d000612bc6064105801e31f40178003098a31bc1538207185e0e4c02d807d16361adc2e58e23014e31e41ee810517ce3032082c207185e000c2628c6f08760e7a053c03708822d92007c02f0006131463782a7040e30bc1c9805b02fe128400782b50f7203241628c7100fa029c35b8b1b1c46172c5728e26814f003c250817f056a1ee406482cb18ee0b1463884c518de08dc0d981ab0aea10ec63f8c6b0db220544f4400f8942081c6178003098a31bc1c9817f014e0b3411b8bd518e204142e58d2918f200dc00787591c46389403181330db1003e05384a1020a172c21983d9001e31ec0178468820b003c63d84a102fe029c166823717aa31c42628c6f03de00bc00182a700ba2f1c3888dc31cce20241ae846b0a7a05dc08242cd801e31ec03f84a1005e000c2628c6f054e0e4c0bf82cd16360ca41ba42cd8006131463782a70726003c63d807f040e30bc0178c8309422f3416e8c810b960b32194c02f0006131463782a7040e30bc1c9805b00ba05fc1948729000a0c441898df30b0631a216ecc830c3e000a11bcc7703661c0c63f40a79906000c22b8dda801f320c0178003098a31bc1538207185e0e4c0538c77001e3a1c5b9843b08ae3204168882b0a0e06cc63f400f898a000c64180a718ee12840178c6f054e081c61783930b96003c21d87a1179a2b8c6ba400f898a000c64180a718ee00bc63782a7040e30bc1c986ff09fe003c634850718fe06cc11b8c81089e20aa11bc0a718ee) (q (ReplayFast.packedGroup 6 0x19b43dc8863111a2134437883d0cae109418a88790aee197c41b882507161a8c3cf87471d51197e2bb86250cbd0c56328868509b20c5439d88d58256261a402c52b1009209617988251f052016402851110dd20160ec8141828228642f68aa308560504146880514dd20960de8336900b371c52643158ca21a1426c873b09f2102c20183f908f200b20a0c5ed0282291c2f688d51b0a148c53b4235824208d20a0c5f1142e17c4505824102820c547928aaf0a46145c5818a62862b17c43398805144a0c52402c5eb00ea20944024141828217b41a18a61148d295653b896f14a929862f88141142f0d0c505c673142e14c428b842b10dd05062f681411416291e2988886941717b433985171566361454948d58a2e2a4a0a0c1410cda0bcc12086870f72148c298851710c621bc2b38fdd062e2d1a0a0c2410be208a45058241045219b4179833302821ee42f5842500ea09cc47e851711a9282e28b8a0a8ee71dcc7994a198be22862270c4e11a5d28de6c181308bab135c2af85d5185128262b8856f0aee2822512ca190a2e282c6c28ec08ddf1fa43774a2186921acc160821705b204a413b883900ed287626b8d2e942f28947608a1883a70b4c0e942c981720b2403b8270942706dc0a94a118ace2d9c27b84dd141f3d440d24a07944a213428f8a0a86030c0410283be93e3147c4f843bf877e10820aac17303920552451c3891145280e139826f0096038c03b49fd837a3c0a490c9a11e051bbe2b3812d124213da17ec2fd07350b7e16f86ee93f70bb41a78b9e92370c7c7d248a3813a0a7a428c3bb04f20b3c3fa478999fe33e429f8cb889a3214448d43fd89a22cfc14287ac83db0ff47c0403b807607b40468789114527b60948db293d3009c1428f5093cb03d40a749d997ea053a065c12d0196192427b49d79f2618ec70949d39bd61b147c44421871210824e6c12d070e13e4324830885f3015417c4995896a26524e0c601081219ec3488b8c8dcf199c37349bd8ca23c8c2788660935b07e414c49a3810639e24c7c68f0d2a16a24c6cd890839151e2a384a91e6925fe5538a970a1a29ea11acd0d09f507d611a81f492fb07e414e49558d0a192c3d6c4e709ca00b2083c645020d0e1607383cb05c10b061c287ac827b06bc189813d058125260428e3092831404315456d8ade15b4508493f8ca226b249acb4d1a9524361d78f07121924a61d78cdc8cd72dcc335850a924f03ac267485189fe274450e851910a124962f38abe9243192426d84dd195a032a48ec791181d246e4e88873141e14bc54849178c7a191c2f44915813a3b12038c07104d90b9e0ba82e69227051c1a18b5c92230f745a6490f89ae2d1c08e890b87ba13d2483c0191f9124062d785c685cf0b9c1de46998d321a4c2d4856b121d16262c489aa91ff30cc0ae8c8a87670ecc59a48e3817e1324471439d80ae16fc3e0407b80f614fc24c839c91fb082c10c802c91c719bc6d089d291bf02fc1d948c189ae2e72083c1070b690d8e1c68362912f14ac51b4861868a307a42fc93514f921063018e60855f0acc1578cc28e3b0a9438e483b90762102093c4b5148d047608e812700590b0615982c0908f06ec4e04479804e11e241cc3831d2515862b18f10819f06ac06742dd8ac20b72419c3591dd91ace1a786b2906303347de482b80623f42414c1671f5d209615e8dd68d77127c5ba44ab89561aea40fc15b1f1d1d76012875c902b135c7ea48098c0627b23ecc4af0d0a35d470b808e8f43157c27e47998cde349a3cbc3871e591e2e1be8f4c8ee70bdc798438187023d9a3b5c6651d1911e600d84788ebb006472947598d0a32622ecc5d914051cee17a8edc8e530f747a34571940e285c2b88a128e4f36f479d47158dfe380c24546118c2209d2386c451126d19860298d8c8c5706a47e3416f82de0392262c49f1f650d5e2af86a70b510c5e09581210b690b8e2b084bf080a12220bfc6a9098904c60bf891b0262249c171852312210b8e18b8915121605dc490413185c604c441242e3862e24540bf891b0a5e14941ab890682630c5c48a82e30cce04c46b842e3862e2454333817f1236241c2978825026218ac340413185c624041a38130862f05fc48d8519104a14344888515120e1c5477042e382fe246c17189150a2e249c17189150e1a2e9448342e3862e241c1718357922225bc48542e382fe246c291852505c50c5e0bf891b0a5a14bc171c357124d04c647e8ead02623ab449488fd1b161e7c49087470776225c48582cf0712027472e4131925219840bf891b0ad615c42b78915122e1a1426f83bd0e861cfc49087311a1e193c6dc89250cd616bc32582e3062e04c42854717913e118a38ac40912411c360bf851512351bee20584f88dcf180c48e435786ae209236ec6a70cfd197e32f83910fb2358c35142cd8c0a0b320bfc17f12151b6e20285ad8c0a39ca0bfc17f1242225c10d85ad0db318141db45ad8d4e249c48385ad0a4e24422d6c8970b5a2482364cb410c8a3cfa2d5c4bf1d7505fe0bf81df120105fe49485ab0bd605fc493867b0cd2199447e89250d6f1834722417f82fe248403e88968b5724a42d589270cae19d43c787471e1e1ada2d5c5ab0cca3dda2d5c929124a183432e85ab0d6f23fc49088971216193c2b08b108c57180c49045d58baa) (ReplayFast.packedGroup 6 0xf7c2aa42078842228c15c89ba8247081c0ec812312e6081c11189671b0a148c4af42238246145c4b942119a4a256a091c82f02461bbc1114123858a048c098820f1166084445542c58246024a111c12311d9084632d86750f1e1d1c3c38735002e0b946ca803f071a342c38e83ba8247196c103820f07120c3433a87870f1e1cb439a87470246211c2b4809d060206940988175058a0d8c1df87670422088c1c589b903b207542b48389013a069478281851256128418c4847840e076410388471b0a293c2918a38824704240918a36908f0c3432d820f0cea1e146878a4f14be3b7c521430d840e0764103830d1b0a273c29189de861b081c4ea851703b2277a162c225061a0b143238904858b08943d9830d058a191c74046b38d6623b22e9c78b108e00b208ecac70ba6047479f483f94aa1ae2417c1d9040d1bbe168820688c313647798e0c840f081c417851f0a6614ac4b3895112be25bc4ac42078cb6083c103883f0cea1e3c3a387851a1e224c75b861b1d35081e295820f040e273c54283950ecd081e103865b041e135c2b386ef09ee04c40848d9c840f14c429585330a3e196c1078673151e299450681510cea1e1c39686ef06b604c46c1810902b63c541038461194d235642b851b10852156204891f173a04ac3228f9b0426171a423c1850372243218cc7d313323c9a137c07d04360a6468483190c0a09ba360c6590d81108e2118a72871f1ecc1c743b78c0a087c1db47e98ace171c6e28f1f0b62235218cc2990542342418c47ab886a0f9e1f384f48dd7033437542ef8c0a0bba08dc60502350a5e30282968be31fa42f846018b5e281a1fec7ab07f90e4e011839281971fa406540fb89e203ea082c60102090e1615e838488f303a4423429f805211e2059c5b1141502be26d80ae80bf1a3415080b3053d003e02f800e8f333d8c4c1476980521e62375c03d13611b0e0d68768872700741c9433982be0ce21b8c15f0dd5062e1b8818a823f047c094434f8a66146c43842c1869e0b044fd821705b21b0c0fc816b04d9123e150848f053d1d8e4518421091f0b4c147441f80aa107a10ac5270a6621a2107c855041e0854247876314ad123e2478855041e27346e38531111127361078a569387159c57f448f842a2154107848e90ab083c53c820f042a144470a842b15291716444852b14f1083e2f682150bd6083c2fb8d890436231a107c20f14b50c2e42a851f14650bc6349829885df12fc4e6411b843e0a5c1a7830b02360b3214bc64705de0bc43ea85c4826b04d44e140dd852e0372247c55f091e295a0a8c1511f4e137470949ed85d20d924e6c405163926b620485ac905b223441683951079269664f815d188d24ae7108e2d03063e4406448f38a46145c53248e388c6109420f479f935a09c2146c28d0f3d17c61a485f090f329f4295888c8fb32a042918aaa8f2f25144ff45f1825a0e1c4e6830908160fe4539421d9b0a049458184dd02a90836094821d041a17c2094c38715120c3c0948a728be30e1c4f68a7306110e3e3cb85c30c8e0e3a10ac5f10bda28a443c807d0fb1032e2b3812d1e92032c27b84dd042921e646385eb10f223b42d78f5a85a3087c168488f8ca2287243cc7d900fa233c29388bc8fb317c451147598a66149c43145b58b6a17a2355c38916290c7615f826e847b09dc18e827082f3138c512414182f205042f686ab047a1aac2f885ed02f205042f587d9028217c42f68759145108f620485ad047a23ca3ecc40f08023bd44fa47598bd63702355c5f10bda05e40a08a310d5628a237bc4dd14a91aae2b389a48cdb09e42f7417982f217b452d88790bda0504107c6db11e505e6107814102f208f677c85eb0cda09042578e170fb21ee477f86f7125505e60a085eb0b5e083c50c81788443158c3558d7c841f050451885ed041e14ac53f420f828228c42f6888f028e0d0c33781410c9e1ee42f5823d0442083c526831500ea1734194850b084e108c0dd84c911c616543ac870f0b7a118a526c141146221e62f685f1145108f61a185eb149a01d4139823d10f129360a381410bd6170c5038a318c9e16bc77c842d0fb228c45264a558442083c0164a4d8f7217ac35c8ed3044200b2171cd7505c524ae2d7866d0c9e17a4214892a81f703ec7a749d98172031c266492b8cda378c70b89d91fbd0f061e0892a948f135c2c44a3d8a46144451e4a3f88123b82512c66f1ec128661ee85c0942f103c5c48f3e94170ffc2e045c98b920ffc5944a078b6224d232bc6571fc2298a4ffc87f0a46218a49cc3f9130d21e63dc84271d6921366948a14906f3d3c7d58462904b1944325868b09ed201602384fa8f3f365c53743a987520eac064411d8aca136c686811d082213f232fc5670cbd1af635e84f68e77205420d88c08d4712841cd42ad86860ab232fc645062e13da18ac5eb028e0d0c03a81e303c2074418a823d065a08a44058274862b1ee421380c88283197c2f68141062a19cc19181d9110e14ac52a465f82820c542f881d90cbe213412086a30a5627fa351c5eb085a19bc3dc865109ae30a440a831712721f642f4465f88560c5232bc51f0a22218a18ac315028217b454985ed03b2147c44343158282077c0a085f103b219cc5038141100a076418a86570a3e3b6c51f46578a3e298a18ac2410be2))) (q (q (ReplayFast.packedGroup 6 0x88c05488c70712080c18587e904de100420a84d7148e2dcc51282ea8617008c040848e84070bcc3ae87e9082a10044c385b3050a080a175c40105d60b12111ca3f1b0a04941bf843483f3158c001800d03f2231c1c481d91d2a088c77185ad081a18142e18f570c8a0e7c2c4858708aa074c3cf4223801a231c0ec81f90006088c2b183891d2a16b4327856316221034166802709c6168c1cf43079486144451c41f983b23bf20bac38d0a4e3842054c1f9043e07e40018605067e231c16c85ad0bde1d4c7ab8175031602a2136ca3d147107e60fc826c85d3135c2008a25082a10041624279949e14b445b41f985b2231a054c1f90b863d5c79c80a884db000c1c188c705320a8419f81d701b206441368ed503f105d61d383a102e909be46a853313e1088e18583070a22215a0f9c38905b2075c1374003800625620c5c40d07f61e2a0bac1f3051e18146088f1e80070ff446380030cb6083c33a87851a1e01f45278a4914b63b9452f4003918e0a7c091838906021fac1fe818b0746171c2ae8003044605d4107865b0cea1e1c39a85ef04f227b44cf4003918e0a7c091838906021fac1fe818b0746170c30288c7053e048c1c483010fd60ff40c583a30b8e083c32d86750f0e1cd42ae8c110702000c04b87ad0aaa05d44cb82e90cda0d920c5c55d10720e240c4818b1f3a171c17c822308320f843cc45f185b202821fec1df02450e8e2d98b17012e0e020c5c55d053e200c0c48f9d0b8e10341fd87d507fa062c7838285038e0e8c6fd45e393ee14b45274557896a294a10ac215140a14ac429451d8aae1542287c1b10e4d13661f180dc8847239429188cc876f008c01285b8871f159409987b51a190c3657a830c86d70dac47440dd9ab22b0a027c04f01b90e1e5288a3b0a4a2172083c647020d0dfe2af8f4886f33b34538436b86d614c428b881286d7205c28f88d286bf2a3c28f888086a312fc1af434b8ad224521a4c051091d0c3671a8d4c849309241868076867712b438b427f816a01da10fc4091ca9003610f827f00190ca6016832901ea142a14dc4d91085087e476821f001a0cec14d430d92620cba175c137011d0a6e1758a8880e301c406440cb869224cc4a1400d801a0c3410f80cb06a2048c14d838f04ce108452e430d801a032c1a88123156d06fe1b683b506da06fc6b64243818e090a176c0eb153e3444170420d872a2aea065c387019505fe764848c8197032c380821f05da0832065c17f1012032c106cb9f11d9032e065817f0c862f720bfc20d0c1e003409183af02fd083606581d901960c34006820d0696032c186856306d6109439485d886d70d2c065830d025a10942ec430d8d4e0c321a5c00d0196306c216820d841a048c4034217818e3afa065c0cb05da2e7c04940cb801a032c106836b0ad20de2065c02b06fe085c06580b311d9032e1bf802b042e032c1db88ec81970dfc015821706961b94065438d9d3e2a1210bc2170ec50d2e212842d06fe15a41a583dd0ece1222168ca770c1a29f2065c60901960b44100437f86fe202452b437f801a048c52e43798f961eba1b5c7e71e190d2e04383e504190d264db89e1071a25d2192c3250e0d0d0600f802b010e255423d4325864a0e6449789888613269c49e8391072a24b2160cd0713f108961128aba8537048c47a417f930a249467140e381c60a8208dc0c3016e0b82006c00d1f3209fc476400d82fe0b04006817f0536046c47642258bda2ad2110c7e50fda1fec28687f282ff08940bf86531ae6190c11043078a560c2a14bc60f0142097412d86e284ef181c1a04237833212320bfc17f044b085c10f88ec82ff00342f883490f5218f43d881f5001a0d243d48f97053605fc037842282ff00341a487a91f2e0a6c14b837f02fe09dc13685ff1a12044a0bfc00d06921ea47cb829b052e397a094c1c70a15047e1b58674801b0d2400682d10d650036006837f061100360ef817f023e0d2419e8f97001a211c1a0825d0d120dfc287400d823e05fc3378349175a194c006833d04021aa411b819d0785047e0ef817f0692047c321834b06fe211c3dd83070d120974287411f8692047c1bc82251aae1ecc1ee812886f30a6c08f834906fe083410b82d9144200ac28e411f86f20d24476811f06fe05fc0e581d710e6087c6d48b550bc63bec0ce818f095a3b442b9451d8a3a09b42ee86088f77199c3dd4179805205e21a6cb4d08660d3428548738dbe3dc40a6484793860802417c53f18bd207640e844f0886112462b44e19d2e1384016481d903a111421e8c62903b316c2258cfc87af3c2c468852910390d360628dca861f00a420e430987ea0c3a0bfc82f0d520d3433f86370e2605fc12e837f0c7a0c240ce865307860f5a417c1d703be13423b3c4c70dfe128478046b58ace15a420b44d9896a21621bcc3790d69134626889d109b1049e09384b516fd1c760ae8c9a8a3b1aa45bd851c861f359c18746ef80aa1072372c80911d9178e1ff8b68827704ec10445718942249a2a4ca090ae215b450f451d8a920f5a287c6e507ad136626c852f0a2a21ca26cc8830a3a2a421dfc1eb0bc62a321ddc0e909990e2e1c58a0d1402143450d438b87163a142878a8e8717395c53843638c0e1a0a186c66506a23bba180c6850aba2c52162cb1709923272111c4d908c2) (ReplayFast.packedGroup 6 0x344620803112ee2d9219ac157030e10ec7588def03bb112c620401582ae061c00a843b088210fc6208cd100ee09a400f8334802b00546208c8503ba1b543ad4015990a00540238c8d007a0ffc3a784ef07ed0cd666286211bf2334a00ac157030e01dc22d8cd1002a082630e8cd2802b33443dc8157030e01dc19a8c8504b632f41f0800d007a12cc5c78b9109620ffc385874f07e630b41fb83d9002a332c27582090222305c6468ac9106d0ffe01e80d10daa02321f5c497092a334c2588cce87c3334401e8e430daa1c2c3a7818f07e60fdc64680150222082219accd1057318a4662426d801a04ba116c15f031e32320e4c62119a5061e0c381c883bb388c41541c981ce33120c3c0e9199a18843148cd319a2175c30b413796722cdc34d40f9843602aa059c6650cf502a622587f680bb132419a40098c7e1a14346807d0436398430785c70012023c02e82a104d2028613380ac8013190c31b86870be2028409b83af0012099c7194027804e07240ea80a9129e02cc10d83890ad202740d287a711461084744847113d2123c0c283188167009c0ea809d01521e9c3e983ff0ad2209c08c82131146072421084a71d1102a605480b3004e07642b487d1013a0e247ab83e1023206940c2821b091d02ce01381d90ad21f4405481c90166228c21082b90f9d02ce04e8569071216fc10989ef069502a61ff85b11ce9009e04e85690712193c054800d004e00ac014801f07fe11cc18c8f191a620fac34380f8804f0034054809d0712193c01384bb1a62379c79b4027843602cc013809d0152253c2b488270fa6103c2d583891d4e017c247807d1ef63c1c0c2837f02f21762059c09d0f4e02a44a78569104e02cc23887d3081e0e241098d5b04da228c4f481a4816707740e683890c9e2bbc2ba85a31af6084c35740a99d4e3c840c38569013a0e2432780b3001a1ab468c8d1b015234747a28ea1045a3f5c01480f99a8e283a059cea71e42061c30180b301f1061e79380e9080903e62b487d1030e3a9c790847d1d4203e20c3c60307c103e67538f21013a15a41c4864f030e139c6bd81a51e3a11e40dd80f90cce1f4c2c1864b0b7a1082202cf271e321014267436185e6244a048c3890122392a173c2e702120914395872d1c361d04428836085cf15a404e838905ce069204cc4c101320c621cdc53d0b1d01c616f8070871f03c429f86c2869b198c398874307790a2e2fe8b4c84ff1aa43018d3e827f135c3338b311c0e0306200834c816b0a2c3fa4019906617f400c84db09ba135c32486450c8218ec3288f931e42159c33d835f0d2628440d2818303ce160c05c861301261dac09f82a08033135c32486410c7619440608019020a0e6a00cc63b04fe02f405a80190046079c7ac8ee10d261c841c7890684ff17f47c94227803209fa109c227042600b2081c64b1ab2040c7ca44d1854e36ea1a4c057069112266258c4f0a7e30e2230c6ff1f9e3b0c24442fd85fa10c2209c5d713c51046249876c881b057c4d743d1895a2d346b48ef6879f3c8430b8e910c290f3647f815f02b630da1d5c3ab03490dfe7a58d4e861f006c187435f89f213f431d86910cf509de7908eaa847310dc21a80bb0d7d049e0938eed09a1049e268812706be07fc334867f0d223b0c27a41278472134434f810106fe095c128824b024e0e240cc82a0824f07fc1c4856713fa2d9c263858f04ee08bc6498549024e155a1bfc4d10d3e0944125842085d71a4c34881a5036a3ea211cc23903fd09de2c784c7053621f46764239918a08e42b282ea80071b64001410183be103413b81f50202159c1e7430b8c760c2a080c40d04ee07d408083cd1f1504062068277067e0f440808aaf065a348c27b81f48203103413b81f5081a0cfc1e8810103e208e41bf410184ee07d419f83d1036e053c0808d2309ed10360ef8d8f09a1102e03b8def10090ff6301869e87f7077c0fa43e19eae00b411385c887671aa438d43ab836a160a1bcc66f06f10e9e2b1812516850e8e33486a70cf90e8633486dc873f07b436486f71e7d0e361ee8a548707183455c43818ff2030405f80bd010e020c1e286890d221a4c2b9878d07650dfe35e82cc82ff05fc263437985ee3d7a14ec19105390d961b282cc85f3159c09582f909f10dce16c88ee86cb04ac37d435f8cd21934185c6450c921dca180c6071f3d0bae0f68987082204ac27e42ad8dfe1c542464285850a3f6a114c241028e3c941148d170b12237c15640258032009420e8f6480b3025c10c806f081604ac02c42cd92723e6a04cc56901323a0a11ac20b043208d447e42c991e60de2137c9a10a1509b675e8f4f1d89088e3638068843f156423041ed89b607b2082c1051381080e3428d751bb1002609b80c50d0e0ebc12087cd0012093c58080ac83f30afc164407b801a20d201fc1ad00f5003e01f800e831710ac426418186be145c29888708157000c03e88c681530e241804003815207e410188c70712000c2048f590fd1000e46382030b5a062c4638389040607e405480030ce60fec206830b0992181416685c31eae0a7c322863f091e02ac0fa821f073e1ab40c08d7903461aaa0c5c8c7040616b4463800306e607e410182cd004e0a7c0c583ab04da087e337814909c6104a055c119032202aa101c5e303f307e410f800303f2)) (q (ReplayFast.packedGroup 6 0x2c0c384ff1a7633346b38c4112f21b143798507032a326a054c673199e02a460f869101f6359c62040fb999e02040c380fb0b3a33340cc817e81f7002c27f808119921114425853902c21d8464d86f3032902a60408cc91ace348c6208c9b088a14045064081807601541ee84190f2615a43e8803b00aa1e4c1ee800b030e2e3c5c8808102323de462080a9073a16f46688f231ad21284666844d109d02a60c381191ef200ec02a8793015216ec13940a980aa1e4c1ee8b8f17223c8c2e185db052210d4669866702ea2492040c03b00aa1e4c1ee8419005a359c1c683930522334c65e81e907ba310401a8081107e0f442b88b73199e3334681859d0151020665e8cc51bda32142438621199900ee005803b199a03ec0e280810345067627f8501086212b4667408181020f7401d8ccd03de310407d819d19360714005859d199e12b421884ff031e32bc3158d650d9620c4067408183de310401d8ccd01f6067464d81c509d6002c6648ee912f21b143798081033613fc0ca4081801625e436787390d961c9429a841109fe02020f7c0fb1acd07160c3843d0892112c6648cd1188213c427981250815067607d803b199a061c0ce843d0892112c6648cd1188213c427981630815067601d8ccd01f60674667859d0016068e092884a833b251c77481c4832b18ac080c18f195d03ee01d8ccd01f604040ca8cc91dd2002c22d8c4112f21b3c39c819b0822332c74385d719a6125c3b6419b8b3a163c667419588a603ea080c10101f5062e3158c9a8203114c59840fb824a00ec666800b01f60404204818b08aa0654214887f0b3a3c74667419580161c5c19d886f018a333c4f285011935062e01d818b0856109c6688ccd04ea34d4104418b807603ec22a8101999a002c77488590b3a333c0dd84ad1662164207dc03b1b3e25bc201863b0d021f4c1b540a58bda222a040c6ff199500ee01d84c7024a03ec0808ccb014a3ba404040a5887633241ed84eb001628540d18c85007a0fc439b86cf10620292080c03b030e0402040c00b0b1e0202080c49f099903ee01d81870e19033e0cc8c848077049401d40a588b2310201dc03b12de002c5c3857f010321f4667403b8aca002c01d847f19961c0c278854f199e063c657853f10ee2124296851510f621ac1d9827680773aac24f82368017002c666803b0102128475540819722002c66680a51882057c646819b171e34c201dc0a51882057c646818f007633140528c410e3a06dc0058ccd019e12f40c380fb17aa330c15285a1199e166c0af8c8d1a4613fc36f8081190a033402d8157171e2e446578e3d007e332c3b4835081f7002c66680cf0b42333c25f859b007633140528c410e3a057c6468d2309fe1b7c0408c85019a016c6638aaf055203ea067c18702ae002c6668081190a0294620871d036e057c646803b198a348c36f80f503ce063c1dc8caf0202331c3bd80cf0942330c1dd8f6f12de334c5f581ef197904060528c4102be32340c381570e3a06dc0ce81e7171e2e441e1403b814a310438e815f191a348c0db800b199a055c0c3803b0b4a12fc25e818b1d1204046018385001a0e2474a4101801633342d08ccf0b360294620871d02be323469184ff0dbe020464280cd00b6331c55782af01f708b428e8d77195e00fc665403b814a310438e815f191a348c36f80f5036e020464280cd001633340ab818715b2063c663877b195e128474483bb198625bc01d8beb197903960808152814b002c66681570526332405280e5191a1e8407d818702b6326c0e680770036053c60d84a109de169c5c78b9108ce346c1eb88b881f7002c22c8ccc81cb002c666815701c902960058ccd02ae029464680e588b20392052c00b199a055c1498cc9030e04240ad84ef193606dc78a80a50d2215a42ae8195195e03ec66589d91bfd03ee0ab8a35112e14fc1c38ccf1aa219fa052c00b199a055c149810902b6326c78a8187036e32944148081034a26846c78459040102060cc8c8d010203ea027c04f04e502060058ccd02ae0292005c00b0102055c5c78b9107c20364022845508b633246688199191a056c2778c9b036e06440d08f15033e32bc07883f310521a0c168815306160504533877f199e14745358577150d0b462cd8caf0966061c5c78b9109fe10ac28484270a0a141c5cc8295199e1254361853f199635dc3e982e305a201ec18e8cd287e7002c0ab83e101b2116c0cc8c8d02b6326c22a8f15036e334404081df0e2607d421382df05710f8600580fb0332323200acc0304e9002e0058c9b002a332438e815b1882323419ac4551acd002e00a8cc90016348c64680fb02ae06dc0a78021171e2e440a9830b037a348c0c38def0d3e040441485631c2606941c488da801706dc00a8cc902ae061c005814d1b96006c646815f1c323102005c33507c233443dc800b18063344257820880170f8466887b9002a33240058c8d07ba017402580fa87c30054664800b191a055c0c38def01f7057c620400b866a00546648c8502ae061c5c78b9107c237bc1ee80fb010602140438caf1986332c620803100160a4466943e1802a332419a8157171e2e4466887b907ba03ee02a83790cde06dc016805d057a0f2c006818f01f630644cd4335802a332419a818702ae37bc22a8eb0866b00546648335190a) (ReplayFast.packedGroup 6 0xfc666804119a211240224041808200fc0274045808211541ee8187009601dc0b38c9b033a00fc01d8a0d008a30a4067804f852209a407d4045808211541ee8187009601dc0b38c9b033a283401f80130076013c6678503008a2d9c20c8af10ab60644245404f808211541ee8187009601dc0b38c9b033a004c665803f199a124c01d8c8d0016167440f850f0dfa14fc39c8caf096e034403c404583760f22020c03f199a004c665803b191a002c664804107b610f427783f11a8a1d4429e8725008a116c668820f0a7614dc2cd84ff0335011601d8c8d199201040098ccb07b600fc66684ef087a0fc43a881e5001601144228167193603bc45340459992004c665803f199a10f401d8c8d008213bc6a2853d16b63f343d0819b13e500fe22c84a100762e3c5c8803f1f7e34a4025829302ce01143c986010bf2334476987b909c21c0c77d40459b0230a43be403f802611642508187171e2e4401f81d9126e15a4246819f0ee900fe01d8f15191a332427784590016061c03b88f9003e292c4808862807b399c1cd8e008073030c6668c4101aa016c0c38015198e06bc13a83eb1d122f0c66140138076004c6428039008a00f4664848508aa03ca01ec3e5094e03f465780a3199e06b401d8c8d01e2004c642800b07de13bc4538f150dd21bc437982810e9a207c0bd8c9b0a7a11dc2408ccd087a167429a84ff0aee00fc53a40398146333c0098c8508ca00e401e804f1999028e01d8c8d002632140518485199213bc0208481199a10f407e8caf01e2002c45386f10e6e0fda051cb4b1992151c254803b191a03f465780f1002632140058b8f1722229c3748281034211ec14f8f9d0a7a05ec05181a903560dc464d8cc718820cac36940fd802601e60c88c84807b310406a80388027119408080fd199e310401e8caf002616846fb403d819a00ec646833900f200f46644101802611640808d7482331c0c667410197222e3c0c384a70dfe133c2b08d3081fb31040668038809f1204087845708b23104069804f198900e6665803b191a3104019800b00723334225859d092a022603286cf0e7212da01ccc4100163b44240847f190a1bac66440138112004c666826301f9004e08080890076323401c80ef1936004c22a816714050406044803b191a00e40778c9b0026061c0b38dee811331040058bba8073004c01d8c8d0072002c044803d02021d946204101999a004c044803b0096115437f8b7301e636043c985f90d7203f6668825b057103ce1ef8dd31aed022666680d10076323401c800b011a1b5437681150026002c01d8c8d007233340798c41009613ac04483dd08aa1e9c20c40f388961d92009cccd199210f46668cc9001600ec6468e430daa1bb406884ef114e004c22e40798076323401c800b0ec900f621d83df00761bfc5b9803d0a8604645a38c410096040420e8ccd0bf21124668403d88761bfc27f8b7307be021c01d8c8d0016061c667803d195e053c0a8847f090612140258ccd190a01dc01c80d1168e023420e86d5107e37f40a1818a807b10ec1ef86ff030e00f46bb854500f213146664079896610ec01d80f3168e012c20c403d88761bfc27f8b73094e0f7c043803b08fe120c2428ccd190a034424a8079193603cc07e8b47009600f203cc07900763234005818701de06c44df82a31345054662081190876053c23f80f2829f2dcc1ef86ff030e35dc71e8e0d0e1a106420b8ccd00ae3eb405582c0823310ec37f818708963334690847f0a9638f4251410187be012c22f8dd481f733140e48ccc819f012c6688ccd0c3a18a46698cc504b62634307408188a6019466886c50de60204058c7b9030e18a430e8cc50162334a040c03b191a06ec667881f036e326a023c9791316104201fc1b7087a00ec64684ef001607640a78153108a03b41d088a710ce07940a086cb19a225e422d8c40807700ec067403d907e1e4a01dc047188200c401e8cc90076002c0c781cd03be32bc0408c9b1a4613fc71e803f0eca03ce0ee8ccc807f0764066805b0b36002c2d08d21199e332c01f853f05461e8c2508b0c8103002c0d480810b42333c4a086f51bca3f1429e853f1a42332a040c0f303523104066805b00f2002c666808119a2040437980fb0272124c27f8ccb08a61bfa080cccd1882002c362844b106103ee0d4800b0de60a043aa872305620a8c1cb831106ba0eb466340818062002c2268764808f00f419a8cc8807b00f406880cd199a2c2c620403d87de00ec2b18b8f1722020464d803d1882011c0b188c102a20c2c27a403d807a002c22287648103020427f8501199e063c65780f3035212b401e808d0da20a040bd853d0af1020601e80810dae0232040c00b1aca065201dc03b0102116462080fb1992002c37580ce81f700ec22880808077020401d8cc90876002c22a8c411c76033a054c4ad1e3900ee08080fb199e333401d8c9b0a0212542ce800b035a250437e873d0afa14f429f8d75199500ee01d8047015103ee66680810076002c0c381bb01f6326c08c816b03ce2e940cc818f07f6321465784ff1c862bac3154119999a02a60548c4081f7141c691404781ea011c0b1826c8153002c0cc89b51909020604080a91ace33246208445006e002c03486c70e120fdc7318a1a815302a407d8eed176103ee05480811992)))) (q (q (q (ReplayFast.packedGroup 6 0x2d3420d80850d0a080c79b806b05320b0c70e81c70619021618b8c9c808f0e243f1800900a619bc26b865102922cc402a80e3008e0f8c20d802d1832228a023c6851aea011a027c68b09e9011e0568e2b011d00264d6800900ba0e2426b821b008e105440a8085162a13ec026804e810b01742b2804114b9011e1c4821b0fc6014c0048c9d0b62135c0238179058901760a9805d081e100420480850d121a1438d8e2f1dce023c18f8da2810b01740a980530712135c64e80470b7a1f8c07c405d8232014c33784d70ca2159c02e8147078a03fc1a383330d1207ec487405d8ace054c337805d0d121a1433d8085013a35d47aa408588a611aa02ec567068a014c337865102a60f8c64e8b4709ae1af41c481210232306c0b08f0d03ee30640fe805d053226447bf82bd032e052c4cd405385e60bd404281630712135c04d82b500a6123a0b1c0850c8e1a8452b40858c862a8417b82f505e60e2426b8163185223042d385a314da0f74193831b0332132418c848f1846097404241638712058c2648c2307aa3d620b1c69109ae242a071c0d901c601da0b0cf0d0059054e50a869110c102163dc808501060aac3e24151919e14ac40d414d850a024a099cab714ba009c47a411986aa046200dc1331f76246400d4051883a0144150401b80363c22099c4d716b62444285401b8036007c4c9814c823b3b0c40e4119801a04c408c86a91a7e1ef460f86071d8504663548d3f0c06363c3548c1f0cfe04645d280d112ca14544b8895705ba228208cc6a91a7e180c5d28119183e288c28a8a9482332e943de86a9183e04cc08c811d13c631442228ce8823b09fc51141198266363c35487bd0cfe047417282ff0232195431d8c1f0c1a054400585d102a6283450f8b9d140a134c6c1415382321aa433f863b0f7a307c21a8fcf0052007c5da8d4703c62ab20a8c435086e00ac12141338232054c0a881db0265054e3548d3f183e104a0a8c27f023a18340ef8aa8826732540eb8f78823b1aa469f86030d52307c3de8d3f03be181c5518a930a2a288a08cc1090d52307c3de867f0c7634fc30381df03ae07fc76184f8815704cc0558119023a2a541d38a42823b146c05581330232054451189f7023a22f20a8cedb14ae1f8442a88c682670544288813314f1054654a81339de202ac08c82ef060d02ae1648119024a02ac552852d0a2e28340998a42815704645818f150ace28fc207827907123c1426e84db042602aa08cc18102a23b8c1a7811902a6147c3d288551035054e3f8885511b1054654a851f1111046608c851f1419053e1228088807b0294084800d007a04440a7815114b1053e052800d007a04440a781090ace2d1c0a985ed1525054e28f80a482a30c8c099814f9fce29ea052c0a5110d050e18f87831235049e3348fb10d3e0d1430181270d1219fa09fc00d06b504e60a086748233288c4218027101d02ae36480aa82172d1c348871a8203041459880f9027d03fe1a3838080071ae400140fd958e0e7a07dc3e5094e3a843b740498092092207cc40905d103ce21d83d681ab1cbc5a340d1944602e405840cf806a274c26840b987fa28b402088bc8163288c4a680271131028e1c882e68133135c1b240899366267401388a88103050401e8081157a04440524081828229ea03fc605142d013e74586ac802f005c02740799f723b5a027c8211046009c40640478c9e1612022c2830131010601380f8807f00ac00f822a807b0dbc491403b81a609f201cc3951ad500562298ec2802702e415f810a8017002c01f8c41002a10ec01d8c8d0066004c6648451199a03540404013802a10ec01d8c8d007e3104019800b044600ec64684ef007e31040098ccb07b60054019843b0e120fc200ac03f188200546648445001600ec00a8c8d199213bc01f8013199600e466783db188200cc1f8874b0e6e1d243678331106201e4657403980720054664803f188200ec646800b0a0e140c0b984f909de1114422403980723334020803d0231010600a8cc9007e1114620403d8076323401f8c410066002c0348a0d0026332c24c801519920f6c00586c50e9211b429e85770a92076442940398026332c00a8cc9007e3104005844112f2011c36286c70b361d2401e8e010ada333a00ac03b191a00fc620803300160f7400a84ff1f7e10c46668491095a0354667844b0b3a022200ac041007e310401c8ccd01aa004c66580150522334c24d803b191a00cc005844b00ca1b3c39c84b70b3a333c2838173109d010601c8ccd007e31042258a0c80732e445c781870942004c66580150522334c24d803b191a00e464d8947199e133c2cd8d31071e064c6574039830e01046428119007e3104066803b191a00cc00581b11e761ddc37a4015807e31040c38cd10072333400a8c9b00823214227803b191a03bc66887b9007e310400588310d8a1bcc09c85990362331c667857b04e9010624389c8802b34a42508cd10f720f7401d8c8d007e31040198013199601fc0058187036e251c2278295199e0a8c24c8015198e06cc02080ff198a034c7324041998e333c6698eeb0d3a16bc5134015894233443dc803f002900e66688039193606dc0584039801600fc6208cd1089a00ec646803301aa019436286f31c4612cc3dc81871e7618ac0d88caf199e12b401c89a2807f) (ReplayFast.packedGroup 6 0x2d6328843b0bd6193c5bc800b15be02d401a81eb0f0e1cb40038945042201a46c1813a80e318b431a82bd01f101ae030864d0c9e182434a86970ca2194c16b806b00e2025474a8286812b193c328879680e31934327806105ae0944133825d0c1218d45d481cf012a109c03840958c6a1a5c046cf4306ed01ae16c813880c3193c326811f06e6047c030864d0c1e0232030c0610c9a047c55e81010c9e18b431a86970c660c8c112809500d609343ed84271a6a04e40e981450a1607042c68e1d08de2e4c2e78c0480d7193455e86350d2e038c5e48bdb130a01ac00585cf17e212bc69a40e38c9a031469a80d7924a2fc204ac09505a60b6c03081010c5a18d431980e30192052c06b89ab1c3a05f419b40e38c9e19342138322812b193c326811f11dd018608f81010c9e193431980610646089407180ff0b1204e416d82d3012904e6327864d11dd03fe08f864d027e109c69a85e717e1038e326811f157a193c03082250cba0c8c08082cf0c6a1a5c0e8831503c2109c5e48e8903a60db42f3846f1ad622d2030c4ff0d2a1a5c3478bed01fe09345d081eb00c2055c1a181d11792001c6008137027a05945ac4061823e1934030842701c501863268bed04ca093407f811f00c20314071cd35011b249461540618c9a2244579803900c2038c1888035174213fc34a862d0c6a1a5c347813918020cdc70781490e2238240468147800e04da046c6510ca60bec0468b188273193407183110d2a1a5c347831f10162d641ae8159026e063c4bd8b708243149c01c411f841e183c615864f1562193c1c141018c9e200207fcb8304b22fb2068cc1d15e6034401c40f9865e048a068c7dd0882302a05cc6970fc61dc2058c83b17b500e651180b901f200e45bd8a23016222bc01389c4816328bc058803901f2034445d8fad040a03fc006889481ff0b2c30d893a81a300e403e8a22807328a401c831101a100e6517865d117a172c4a8800d026203e470880390232271a01cc2cb00720814167842113ed03ee1ca834c81f322f451180411459014e293805281c704fc5f640dd91ce148c46740519c72014205ac003023d02b654988d7004e2902001c0ab000600240a0871911e2000c0bb80030012050438c88c880a714b45384003816a04e432c81410e32014c54085271456000c55a405380a6050438c80dd085602b410a40dd82821c64339842b06cd02d60a0871911ed02b61a1822880a7077c0a081390cb21c64339836708561f62007c053001d018e02980628143014c15b409b80a63722044c9950111000e10d8002813305343c5408f800e2caa042c5d70c1101e61b48305115901ae15d8d09037d017e32b8a9680bb044453840538f6e1f7c01387fe809f2ccc5938621167501360a78130805b135c703805d004636146b3804d001200b409f812311220ebc4c286df134900b626b8b2107ba002402e8377009e135c5908053025a04841c482f900461944016805f0cc2306410385ef00f1017e02985670046017c6ef82dd0e75017e284802300be03146b4405f89ae0e2402782f90242002402e8377005a017c10f858b013a0b54024405f89ae0e2402782f90242002402e8377005a2c84011805300d634ac335805e80d7135c1c4804f05f20484004805d06ee00b40ed8b210046014c6a98d3b00bf3c9c48c8aa107a607ca02ec4d7164204841c4804f05f236142b3800900ba076c3cc805f1e26007c3e183a503be3d747a1405f89ae0f74590405d8eba0f7400f40539b0a008c00484d7184e1a1431b8d75011e36b43e18f790a16080c4a58dae809b008c00484d70ca2046402686870d12190c1d786b101f6023a026cb311b0a159c5a3800909ae199c1ee812102321c7c1c4804f05f2008c328804d0d4e3c340b0801f0cc2306445180791f5a0402027c18f1b9d01361c4893f00462c54235404996da0a82011c04916610086011802102c101264b7840914ad007e0168f071ed9002600f804912de2cc41fc80090d0a34cc047842b041602643dc8296801301240298009003e2cc433784d70ca210ac26c40499b0a007c00480530cde135c328804d0092013c1f480dc809f0cfc1fa80ac8093007c0248261009a007c004805d00a619bc26b865100be1364191804e80bf01242b38d85003e014c337838909ae194446084f91eb23d4c7908199046a096402f8db107d1017e23a83ed016a0d02024c01f0012135c2b38e410ca219bc0298d850092356402684d9193a0edc7cd40498d0e0124056404f97de097c371404d803e0864029804f00be00840428053009e1944337804d071224fc02f824102920cdc2b283790782017461486ac80bf013c1c4804d127e1594029888f104e169c3da404f8d16135c216842f09ea36141c4804f0f72089c61180a10dc5013e26b801f0d163904004841b1e6e1a146ba804f1c3a135c00f868b1c8218fc029866f104a082c194404f89ae162418682bd05861fd200fcd85003e25bc026c00914ad007e2b384d7003e13da023c267065d007e00480530cde0e2426b86510fc6011c027801d003e0134150848f00be3b642dc85e1085e0cdc16d83a8809f01ac02783890fc63b1a027c04700a6013c64e806b0b6e24d2035c053009e19bc32883e8809f011c1c480e300d6135c027406b87121f8c004805309ae29b41ee856b095a)) (q (ReplayFast.packedGroup 6 0x9600886c71c12004c012815f164d009600981990ebe2c12008c0130c9e194432980a7178a112c566882b00ce39bc5bb8b050066055c5938bbd00f23af404e841e800b004c00080110c9e19340128035183a00ec12386970ca2194c00282a1053234241a1808103322cca01dc001004a2f9201ac25517c9009601f82550076004c01280110c9e1a5c32686510ca6010c684823d06860c8401a800501020a843148013011900d60098001021a2f4c5c18c0116b200d415481af0c4230ac13d80d1182a10ec249809a808700fc12a801300221a5c01d8299000a004c5e986210c1e30aa01fc01300222ef4310806080770044123824b17da083c3268070804b01a4579801315b600043148aec8023009400880010bba179460e86211855009600880130bba2f4a008c013002200043118bca8023000430f86290bca3082000c013002200042f5802515b609c401d85e50c3e2bda01dc011002600042f5802515b609c430f80ff15ed009600085eb004a00ec008803f0026010c03286cd0e6609c4023864d041e2af4009864f044a25b43068bd6808f10ec2e5820f0be5010e312800080771144012c001002200e401d84430086121c0124043889e2b9a01dc0010022128426580df004b004c34b82a1000b193c326820f11dd000600280010c9e12e452b4005800a000421d80430022004c22b845117a62e0c01f80d300ce1b1c704802500762eda012cb8300262f4c3fe80df0169001657984570003010c00880130c9e193402b86090b96000456d8acf004a2b9c2eb85dd15ee2b4c56583bf0e222b04733810f00090096567801315b600e434a864f0d2e19343288417090e00941508ac10172022c25d84c301e61b540e88e2501922b2c1638ad28003004401c84a1000211145be8e7101f213fc02a80468003193c3268057002618242e585dd0942033473880f90f3a13fc02a800700022c9a066c0390c9e193402b86090b96177422280f5172e2b2c6f586c50199015e02b8af280d3095456f40658876004c033806900ca057c046c199164d010e02180110c9e1944250808d08ae00e40718acf088a2df473883dd0dde13fc02340e380860044046864f08ae00e42ee85d70942172c32880e30996105c06f80ed01eb004c56d84451789038e01c80430b96004c327865101c62b6c5eb8b8b088a35245e28deb090e0f7437786c5160a103459340e3808600e42e586950c9e194407182ad09fe10b400380010dde03b6076844515a60efc5604001964a0efc00040ed972e0efc58740e38072043c3ce80e3172e111456940e38b9607ac54687111bd6399c36280cd15ce2bdc002c00515d1033632686511b6e14cc2948a82817300e43288053117d0236009864d0ca22bcc02b843b022e10ac05c822104e208fc2f2870f011902e65c1803500262f4c069843b00ce1b1c70486950d2e1a3c05c80cd026e022c19c8b1903222dc2066c5a11a4630942808b5881731a5434b868f000e04dc0cc8b8300262f4c05ac08b1631015e25086950d2e1a3c01c80b91ce203e427f8055028d010e02b801100862bcc69480b90c1e02360098af317a62e0c6008c251856034c01a82a90366127404d40658026034c0668b0480af00440098d29007e010c6058af317a62e0c06987030b4210ec03386c71c121c240458b190d7630541ed83f10d2a1a5c34784ef033204da021c64f0c9a115c304403f816a2b9c0218ace8023015c008403789fe001a008c011041e023200bc42b0cad0046080843b01c6081400986950d2e1a3c32686510ca6115c08b8af317a600dc00881371f121b14379816d06d203d407b8b5916e20574391801711210046080845715e6004c5e980d3022e00dc21d80e30c9e194c0af800700ca13fc3628deb01da00fc12387c91742172c153823100220dc2076c1010876115c5798117006e004c5e980d302be01943638709000e13fc27780ed0f920f641f840ed8026115c08b8af317a6034c21283710d2e004c61180ed11f9040607182610072040405c8af28203040408dc443007104060718261007202e457340e381c62f7c02bc05701f103fe2528b5e81f3193c32884510f2503ae1538baf1f11038e0718013177a2fc4075861f17d903ae56f845701cf111401c40e38026035c3ca827481af193c3268457010902fe22780388173113c2228c0a816b00dc01a8b7c81630a344bf40138c9a004c3278ab68027004c055408d8c9e193455b406b9ba22cb2030c60f17e1004e009862d0c6a01ac030879b0796004a030c06b04820182035c061085e004c31a86970f02023416f4047800e2c8a009c0470c9e18d434b806b0026099c05a80eb05da2a7c05840b580c2004c2ff803904d2099c5f2844b15bd004e03580610ee2046c69b86310c5a031c009406b80d6011c05a81c7038618b4319850a816b0b4c1da406b80d60b4c02380610c5a18cc12c87db017210bc0e981450a1601842178bfe80d7011c0358bdb0246193c326820d13cd01ae091864d1301011e023814b00c218b431a8633048204a47ef404780c218c4316863500d602fc06382bd0576011c009406b80c21a5431a86970ca2194c073824117523a5421780c880c301ac030864d04ce01c630780d680d71934327806104ba01ac05c826904a2099c3048071050e1934327860909fe18d405a8f290129) (ReplayFast.packedGroup 6 0x21d444240238aee15bc43640218bfa010200ec39b19d9006e00e8036802732ec682853f1a010026651815d1ace3132001c0410006042c1ac8003168e1a4406a85410bfa006a001c02100462cc423484d70aca1af40f68f810006199c6c2802300420464004850b0f86372c05e80c3016e0314016898705c201dc2c98f37002608ec2fe8270801307b403284d70aca1af43338d85004600842568b4d001217f433d8689005a261c18b801304763bac0fc861280cb000c33380230d4e3e4c14585d480b7317429f8c608013020c0438008803736045ad80210cce000c00d402180421b9c08286670006135c02d80c11641016e30180d480431b9c33381191c5e17d42d7842d0d121a9c06a8cdf0b82170c01089bc800701941fe8002801302f402d40038012000a032c00911d900ae038802a803f015c0038065003d01a604a8cea80cf019c031806881430184025409b98ca20bc61f409599da14fc6584039888200e2047c44d007102362248038811710fc01c4085888e00e2040c529007101fe25a803880f7112c01c40798a4200e2038c53d09d101ae29e8da4800f154400340698aa6001a033c189000d0196272800680c71574003406189be001a022c0830089007600e834880bf0f2c5ec405b8b2e1efc2ca405986fa174a027c37b06fd013608e80388007000c47a40418266000e020804d0006159c027802d013a0ab2027c04f11d9015e6bd800680a70e0c558404f808203f4001404194ae0104463404d8006009402689ad14ad01360018049804a231a001c00300820122001c5c50092010400180aa809303744678049118e0544177812080932334295881903b2108a022c183030a02741c487f500920112025c54f000d005e70680068007075c09181d703b236140ea80030f1e1d1c0258523139e005c42f83bc802f36140298039084e005a025cd8503b229c402584270241012e0ec8d85067a000c3c3872d03ae075400b804d0212014c2e68038802f1d7400b4047987614fc62a400180021602021c001020500fe00086a2807b000417e403b80020dd201bc00112d500d60008f228067000468c403180020f8a015c0010c95009603f8025170e001a012c56508063d9429e88ed0696016401582cc802f0ea41b040138002390403d40118a5e00e2003ca9b11c2009c52440018002001c22c8007000201d434a86970c9a19443298e95002e0044215842900662c340fa4011802e0044009802517ae30843148c2a804b001c000801700ea004c326892509da009200bc00108b6001e01a80110002193c318862d0c9a005c00380370645001e01a8001006205bc00886950c6218b434b868f026e001c27f80371f9d00c601a8011000218c43168017006200de12985e8802f005c01ac0350c9a194401b81d91afd00de00084ff02d6023a01ac0010c9a19442ec84ff1ace023a019c0110c6218b47ba40318022004c327864d064630ac012cbd30c42307200bc26b000100463268025002e2244008864f0ca229ec289805f0856183a00bc01700230094008800102e2097c06c80130d2e0a8409c40258062004400081710d2a1a5c3478033006e263c01a816f007209ac0128136806f00440008171012900d60008459131d00ce00086950c9e19440a087db0f2e1d645a88459007100c6305856b0062083c1814031802200040b886510c9e21e2012c51b000d005e03a800080230004327865100222f9400b8039004a10fc4818bde804b005c327864d010a2fb200bc001002e116c5f6401780262ef4008862917c90046000845901ae00040088bdf009603e2008c11b17d9001621e80388003193c316864d0ca218cc01a801102d200c4000850b016100060008005004a004401a835302da05a4018834302ae005c01b80a880630764008401780260434592804f163e22940354011804a005c000803b002200c45994011807e0044000800500762e6c01a8013004a043400b864f0c5e19340198fe5007a019c60e86c504c237ac5c080cf062204fc1e381cb17f6069c5a9803701c900fe000800500762e6c01a8025002e00e4008864d0ca2172c2158031166600fc0fa4031802604340cc8031162500fe326803301d60c440ef813e8077189c0084035800200443138be4806300c44bb882a804b0044000862715d9005e00880050026193c326843b002e2b4c0128ae7006a09c456786090b960efc3ce8ac0806b10ec3278651002e009457383dd1c7100960008017087a2bb200bc00116d6112c21d864f0ca2105c00080051736004434a83dd0f3a38e43828b131702172c1df4011800a0004009864f0c9a19445e58adb1716043400886c51bd6005c21d8441089a2f145e9839d052218245bb8ad71f6d005e000801317962b6c08680110d8a37ac0028b8b0c9e193401c8025006a2ef40b68891002e2ddc13881eb0bd602540ef87db062208cc70786c11079005e328864d1122004c5de864f04c22f4c00b80a4806b00040098bcb15b60434012803500262eec582403580262c9c0008bcb15b600145c5810d006a193c326865103b2001c27f80b0806b0094326889100262c9c01980110d8e0ec43628e2300b600d45a280ef022a1444003403580262c9c01a8037037900d60098bbd164e0a045b080f101b606dc0a18bc1056606ac03189a901422f3c5d3894917ad))) (q (q (ReplayFast.packedGroup 6 0xc3c06886930d1202d40048703093e045c00d804b05e600c401d85b9121200aa025c0eb002e016c007806d016a032434486910d26002c08080c700be01fc00280090e06127c08b801b090e0c3c06880c501ea01ac59a81a51a463e14128897c8037012c033864900350016002807480ff005c00580c700da040402f800f00b603ac263841700120016002807b1891017e05a825701ba017a036c00b0942002400b805b000a01fc00580ff00da01d425784ad19ce3d042ce808280db005c02d800f00fe002c06880eb00461ad4042800900f61e4c0368014810b12840054015802a129c25680a1010e122203fc00b01fe076403f800b0ac6033405c800f002e016c0758a69010a12b42d440858e06129425d84171e8101fe005801700b6001403ac4a1001100b609280d0801f005c02d802300ed002e016801700b6002c0ec8eaa8017005c011805b0012002c06684368017005c02d8005004601d412b800b04c609a4016816b02ce01b4070807f01d6021403b87c10866323c66d8ca1197e0f640074085814a1ff41be8299012501fe016801700b603ac01180c901ae1a4c755800900ea038406e826904c6095c19687fd022501d6002807b0b26312202fc333065a0bcc07a402d802e016c01680cd1d56002400180eb00bd018e36f80f680bf023c03f887e80a7034c031402d802e016c0118436802f008c061810d0182021400b80d11e3a038c509810b01b61a4c31e811700be03ac0298ce3005a03f200bc0e30046030c086811700ea047c00b8e871f7e128478c83ba823f3f3c026407580ea043401180c10d2203ac2308a5681b7030c07180c10d26021431e811700be1a4408680eb0046353c1b681b51a123a8c06d807503220ab452b405f814a034c07f87fd00be0a74027411791da03ae01180eb01e201da075c047010a18e408b80c3010a18e4086838b172a231a073c07f0105007630985b4802f005c00e40cb814a039c67a80e500f2032a073c0a501d6039c629411d895a046e2b380030872227c1f340419c7e010201bc0371ea5046601b83aa822f21040204019808200dc00c4115806e1352087c03704ed04367cf8040821700dc1e7404f806e013a084c03705d5041601b882c82070d7c02041018742010207fc037042d032e01b80ca81fb00dc1924059806e016207cc0371a6d03de01b892081eb00dc72440f393ae0102078c105008103be2a0804081db0d5c02040eb806e20ea072c0370611038e34f804081bf00dc78640dd806e20a206dc0371f51035e3fc804081ab3e8402040d3806e2efa068c0371e41033e6cd8040819b306c02040c996de0102061c6830081030669f8040817b19ec02040bb8cf2010205cc6a7008102de33b8040816b19a402040b38cce0102058c665008102ae01b89d4815300dc4e740a7806e272a052c037075d026e01b89dc812b00dc0f3408b806e20f2042c681008101ce01b88b080af009c42d4011806e01040088a71139e00241a280571f42180c135895b0df2021202bc04100120d1402b895b06b201ca02bc04100120d1402b80370082273c1ca8009068a00445388e3f075e2ff4042c69917b901ce4318a63006e273c01782e501f501a61ac804080230024008804106b22192008c03700d2273c008839500df256c02bc953004e226a008c03700d200bc17f8011139e0ef43a287571a86167c2b5806f008200240ab860700ae1b8441b8cab02b6325a037c0370b36055c57c806980820d140044063806e2b52017c00d026100760208301006e01042fd89eb00ea181c31c84630e2e3a1c1ee80c70176184417088411e4e063420f8154802f01d410e4009808200dc042800d06020d8c034801d011601bc0398f211ea63ea441489a31e3a06e402b8063002e04bc003864903e23c5c01b8069001200bc494408b808202141b1830100d20074020860706023bb43408d3f067618ec7438691009501a602080850c0e0c044f580750bf63ec469f863b06763a1c348804b00d2063c5d9408580823bb404240878082307c348819109161b9c20b40858082021c73d8cf1010a3b0c672811b19de180c02940858082021c73d8cf1010a1b9c02940878082021406384370dce183c0298cf0810b010401b8023010a313406c82391836307c6b382ea810b010401b802301ce33942c98ec30176031460d81e680473bb4020401d8012008c00e4009810a021c0458009045d022e02080870116000c60d808f81020044538408b810a3134691815f1921021e0208085189a055c180860706c633bc3dc808702ba328a043c041024e284a042c041006e02140ab80871f5220a40dc832d04ae1a7a043c041010a0c440ab836307460fd406c825704d23304643800b0ef2335a042c04101c2055c0428c1b06c6284c7bc8ca302b63242042c03702ae02140058257049e33bc66b861f19e217941e74085806e01040ab8fa9037233740dd8ced1052328c1898eed02b614041e78c911e560024180896881072aa4475802714a501de2b380031d861eaa038c0410d4e02ca032c6a50c32167a02ec3450081016e3038040808f180c020403980ba04c2009c0130072011c032808500b630f2032ccf70a7e32da023c08f0116011a01cc039011e022c62c403998c2021467d401381361e2401c8012806f0464020402d9952140467940238046) (ReplayFast.packedGroup 5 0x115c2b38005017a18ec22884f48007003c0018005017a02c403b4003800600442b3801309ea1904324803e8027000c7df400f801e00042af8005023a16a2007c0010026003c03b40138ace000427e802d02350016002802501e2295a002c0050172000c0008015021e005c026400f802a003c1fc8003000210e422980f301a1003e1fc80030002003c21c8d2913b603b4068400581760012008c0b70009003e0b68004800300840028069016202f405c80df01a200dc00786910022197c00084f70032136c04b801d130d000605880bd01720044095818f033203440018f1d01be197c0068037001e1a4c34486130002004a008c005001e003405880bd0172037c005805301a200dc3498689002206640c786711d7a184c0098647009e0a243eb848e8027001405880350bd223f412682a0802302c405e80b901be002c011803701a2003c029802b0022006c04889a30d261a440d28097020e004c00ec23b1f85004e05880bd017200dc068800f0016014c011802b0022006c04889a30d2202540dd8693034a025c06f81070026026400280b10c260a3c2f4824d05e1004e0078097001a00061ee802b016202f405c80df0016003c3488689084a00041f280170026007a00dc00500fa02c405e80b901be097c12382190416238c00d80590052007200dc41701960a6c04480e7079a0e644ab401180fa02e401b86930d221a24058809d0fa63c9c1ef80110232069421087f500a206d4022854d0bbe010a008c00d0172037c344805500360044451402b800a02c405e80b901be002c02980d1006e003c34986910d12043c08a80e9004a02744d181a5001a19c475e801b0542228c1268011080e3c6425589170511004675e80b901be1a240588011025d006e00280b104b2086447e87f5002302642ef8034801f001402e8011001e04b400d400f816202f405c8011002a000c06886930d22003c05780250861006e05880bd0172004400a800301a21a2400d80930079006e02480118022005400d842b0056204428c88ca8057004400a842b003614942868812804702e4349869100c5006e05880bd0172004446185f711c9005603480048023001405880bd01720044034810e8023001405880bd017201a401b80f9002e004400a4017817203646b381088023189c00280b1017a02e4034808f002201e440b4011802221a200ac01519b202fc621401580f60234622400f820613dc04f81910031002e02e80048013257408888fa800b008c00b805b0016031c007806d0192040434880d100be001400484b300f60052004c0eb002e016c007800b00da040401180c90d22031c02f80050fde)) (q (ReplayFast.packedGroup 4 0x54446400b80b60034040800700160054045810512390036001800714fa000c054800700161adc4ad400980b60012003c047000b0054002881b000e001402b400791120016006800b000a04c4088800f0006001409881110152004c003801101aa24741de87430e6201c400181110152002409a80ac800f000c00981570262001408880a9003200e41de873f0e8a247468787571ca201942b5856f000e005c056807d1195006600180130262001408880a901aa033c00c82e50f2236e407d80ac8033000c054891d0011004e0018131000a044405480e5072a0104001801300710016002802e802f000c28c8a628023000c0474005800a006406a80ab0006144c0544005800a006c00b801d0022002c28989628023004400e801b000a002c289889c802302e4008801f0066028c01389b8803f0074289801b14850076002800b0006257a00dc0d50033005c002800b12e5005e00280138006002c292806e8023000c002801101aa002c4b0852512e9004600180050022002c4b040118a2600140058968800f01840778691000d001600180050152144c04085250156035404d80a70db601ca002cd830e5a1d043e380110a26149404180d5000900466c1872d0e821f1c007c0031509001e059826f000d00165228a99004e2372001c00f0006) (ReplayFast.packedGroup 1 0x48007000200140018015000a02044434003800629da002c00500b60034040800b000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27809 : (runProg 6 (evenMask 217) (s27809,get4 s27809 0) p27809).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h56 h64 h78 h80 h84 h99 h108 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u35 := (R u99 Z1765 99)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u53 := (R u62 (R u56 (R u54 Z2774 54) 56) 62)
  have u50 := (R u62 (R u56 (R u54 Z2783 54) 56) 62)
  have u38 := (R u62 (R u56 (R u54 Z2786 54) 56) 62)
  have u22 := (R u62 (R u56 (R u54 Z2787 54) 56) 62)
  have good : Claims4 f s27809 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4680 u50 50) u53 53) u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z856 65),(R (R Z5668 u53 53) u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1746,Z6594,Z1746,Z1746⟩,Z2706⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4885 u53 53) u117 117),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1049 u53 53),(R Z5782 u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1954,Z6899,Z1954,Z1954⟩,(R Z3121 u108 108)⟩,⟨⟨(R u65 Z428 65),(R (R Z5348 u53 53) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6040,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2196 44),Z7835,(R u44 Z2196 44),(R u44 Z2196 44)⟩,Z3443⟩,⟨⟨(R u78 Z626 78),(R (R Z5504 u53 53) u117 117),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u126 Z1541 126),Z6382,(R u126 Z1541 126),(R u126 Z1541 126)⟩,Z2426,Z3835⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4788 u38 38),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z906 84),(R Z5693 u50 50),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1764,Z6686,Z1764,Z1764⟩,(R u56 Z2888 56)⟩,⟨⟨(R u7 Z302 7),(R (R Z5216 u22 22) u50 50),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R Z1128 u118 118),(R (R (R Z5834 u53 53) u117 117) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z7249 u28 28),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u78 Z473 78),(R (R (R Z5404 u50 50) u53 53) u117 117),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1375,Z6108,Z1375,Z1375⟩,(R u44 Z2253 44),Z3524⟩,⟨⟨(R u80 (R u78 Z693 78) 80),Z5544,(R u80 (R u78 Z693 78) 80),(R u80 (R u78 Z693 78) 80)⟩,⟨Z1580,Z6442,Z1580,Z1580⟩,(R u80 Z2489 80),(R Z3984 u22 22)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4837 u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z952 84),(R Z5720 u38 38),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1831,(R Z6808 u28 28),Z1831,Z1831⟩,(R u121 Z2959 121)⟩,⟨⟨(R u71 Z326 71),(R (R Z5260 u22 22) u38 38),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1167 71),Z5954,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2069,(R Z7526 u28 28),Z2069,Z2069⟩,Z3333⟩,⟨⟨Z522,Z5435,Z522,Z522⟩,⟨Z1427,Z6184,Z1427,Z1427⟩,(R (R Z2318 u46 46) u61 61),Z3615⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5583 u53 53) u117 117) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1633,Z6498,Z1633,Z1633⟩,(R Z2607 u118 118),(R (R Z4355 u53 53) u117 117)⟩⟩,⟨⟨⟨Z159,Z4861,Z159,Z159⟩,⟨(R u84 Z1011 84),Z5754,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨Z1860,Z6875,Z1860,Z1860⟩,(R u57 Z3031 57)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),(R (R (R Z5288 u22 22) u53 53) u117 117),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨(R Z1232 u120 120),(R Z5992 u28 28),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u121 Z2123 121),(R Z7739 u28 28),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385⟩,⟨⟨(R u80 Z573 80),(R Z5472 u127 127),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6250,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,(R u126 Z2388 126),Z3725⟩,⟨⟨(R u80 Z802 80),(R Z5637 u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨(R u65 Z1694 65),(R Z6546 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u99 Z2655 99),(R (R (R Z4540 u38 38) u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R (R Z4719 u53 53) u117 117) u127 127),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R (R Z888 u20 20) u50 50),Z5673,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨Z1752,Z6610,Z1752,Z1752⟩,(R Z2713 u120 120)⟩,⟨⟨Z247,(R (R (R Z4890 u50 50) u53 53) u117 117),Z247,Z247⟩,⟨(R Z1072 u117 117),(R (R Z5792 u53 53) u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R Z1971 u118 118),(R Z7043 u28 28),(R Z1971 u118 118),(R Z1971 u118 118)⟩,(R u126 Z3195 126)⟩,⟨⟨Z440,Z5361,Z440,Z440⟩,⟨Z1337,(R Z6062 u28 28),Z1337,Z1337⟩,(R u99 Z2235 99),Z3489⟩,⟨⟨(R u78 Z635 78),Z5512,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6404,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,Z2434,Z3860⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4799,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z910,(R (R Z5698 u53 53) u117 117),Z910,Z910⟩,⟨(R u99 Z1797 99),Z6708,(R u99 Z1797 99),(R u99 Z1797 99)⟩,(R u56 Z2897 56)⟩,⟨⟨(R u7 Z308 7),(R Z5228 u22 22),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1137 7),(R (R Z5842 u50 50) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z7256 u28 28),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3303 126)⟩,⟨⟨(R u78 Z483 78),(R (R (R Z5414 u53 53) u117 117) u127 127),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨Z1384,Z6128,Z1384,Z1384⟩,(R u44 Z2257 44),Z3550⟩,⟨⟨(R u7 Z716 7),(R (R Z5555 u53 53) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1590,Z6452,Z1590,Z1590⟩,(R Z2501 u108 108),(R Z4048 u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z999 84),(R (R (R Z5728 u38 38) u53 53) u117 117),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u44 Z1835 44),(R Z6840 u28 28),(R u44 Z1835 44),(R u44 Z1835 44)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R (R (R Z5267 u22 22) u38 38) u127 127),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u71 Z1174 71),Z5964,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2078,(R Z7589 u28 28),Z2078,Z2078⟩,Z3353⟩,⟨⟨Z535,Z5441,Z535,Z535⟩,⟨(R u84 Z1431 84),(R Z6194 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,Z2334,Z3620⟩,⟨⟨(R u80 (R u78 Z785 78) 80),Z5596,(R u80 (R u78 Z785 78) 80),(R u80 (R u78 Z785 78) 80)⟩,⟨Z1639,Z6512,Z1639,Z1639⟩,(R Z2612 u118 118),Z4392⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4867 u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1015 84),(R Z5760 u127 127),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R (R Z1894 u38 38) u53 53),Z6884,(R (R Z1894 u38 38) u53 53),(R (R Z1894 u38 38) u53 53)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z5296 u22 22),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u57 Z1248 57),Z6006,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2131,(R Z7747 u28 28),Z2131,Z2131⟩,Z3412⟩,⟨⟨(R u80 Z578 80),(R Z5480 u127 127),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1487,Z6260,Z1487,Z1487⟩,(R u126 (R u78 Z2394 78) 126),Z3752⟩,⟨⟨Z811,(R (R Z5642 u50 50) u127 127),Z811,Z811⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z6558 u28 28),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,Z2661,(R Z4565 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4774 u22 22),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z895,(R Z5679 u127 127),Z895,Z895⟩,⟨Z1756,Z6656,Z1756,Z1756⟩,(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨⟨(R u78 Z287 78),(R (R Z4899 u53 53) u117 117),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1103,Z5800,Z1103,Z1103⟩,⟨Z1977,(R Z7132 u28 28),Z1977,Z1977⟩,(R u126 Z3202 126)⟩,⟨⟨Z456,(R (R Z5378 u53 53) u117 117),Z456,Z456⟩,⟨Z1341,Z6080,Z1341,Z1341⟩,(R u44 Z2245 44),Z3500⟩,⟨⟨(R u80 (R u78 Z680 78) 80),(R (R Z5517 u53 53) u117 117),(R u80 (R u78 Z680 78) 80),(R u80 (R u78 Z680 78) 80)⟩,⟨Z1557,(R Z6412 u28 28),Z1557,Z1557⟩,Z2449,Z3866⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4812 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z940 u20 20),(R Z5707 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u99 (R Z1813 u67 67) 99),(R Z6738 u28 28),(R u99 (R Z1813 u67 67) 99),(R u99 (R Z1813 u67 67) 99)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u7 Z316 7),(R Z5240 u22 22),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5853 u50 50) u53 53) u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z7357 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3318⟩,⟨⟨Z493,Z5423,Z493,Z493⟩,⟨Z1390,Z6148,Z1390,Z1390⟩,(R u44 Z2261 44),Z3575⟩,⟨⟨(R u7 Z723 7),(R Z5565 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1602 u127 127),Z6472,(R Z1602 u127 127),(R Z1602 u127 127)⟩,(R u121 Z2541 121),(R Z4216 u22 22)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4847,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1003 84),(R Z5736 u38 38),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u99 Z1845 99),(R Z6847 u28 28),(R u99 Z1845 99),(R u99 Z1845 99)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z338 7),(R Z5275 u22 22),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1203 u20 20) u22 22),Z5976,(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2082 u120 120),(R Z7595 u28 28),(R Z2082 u120 120),(R Z2082 u120 120)⟩,Z3372⟩,⟨⟨(R Z543 u67 67),(R (R Z5450 u53 53) u117 117),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u84 Z1435 84),Z6212,(R u84 Z1435 84),(R u84 Z1435 84)⟩,Z2344,Z3637⟩,⟨⟨(R u80 Z791 80),Z5615,(R u80 Z791 80),(R u80 Z791 80)⟩,⟨(R u80 Z1649 80),Z6524,(R u80 Z1649 80),(R u80 Z1649 80)⟩,Z2626,Z4416⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z4872 u53 53) u117 117),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u84 Z1019 84),(R (R Z5770 u53 53) u117 117),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1899,Z6889,Z1899,Z1899⟩,(R Z3069 u127 127)⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5302 u22 22) u50 50) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1271 121),Z6020,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2171,(R Z7762 u28 28),Z2171,Z2171⟩,Z3420⟩,⟨⟨(R u80 Z589 80),(R Z5488 u50 50),(R u80 Z589 80),(R u80 Z589 80)⟩,⟨Z1497,Z6286,Z1497,Z1497⟩,Z2407,Z3757⟩,⟨⟨(R u65 Z840 65),(R Z5654 u38 38),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1734 u38 38),(R Z6566 u28 28),(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u56 Z2683 56),(R (R Z4608 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4778 u22 22) u50 50),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z902 84),(R Z5687 u50 50),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1760,Z6672,Z1760,Z1760⟩,(R u56 (R u54 Z2881 54) 56)⟩,⟨⟨(R u78 Z291 78),(R Z5210 u22 22),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R Z1124 u118 118),(R (R Z5806 u50 50) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1992 7),Z7172,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u78 Z467 78),(R Z5396 u127 127),(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1365 u28 28),Z6094,(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u44 Z2249 44),Z3517⟩,⟨⟨(R u80 (R u78 Z689 78) 80),Z5525,(R u80 (R u78 Z689 78) 80),(R u80 (R u78 Z689 78) 80)⟩,⟨Z1566,Z6428,Z1566,Z1566⟩,(R Z2453 u127 127),Z3881⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4822 u53 53) u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z945 84),(R (R (R Z5713 u38 38) u53 53) u117 117),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),(R Z6769 u28 28),(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u71 Z321 71),(R Z5248 u22 22),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1158 71),(R (R (R (R Z5859 u50 50) u53 53) u117 117) u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2057,Z7375,Z2057,Z2057⟩,Z3323⟩,⟨⟨Z515,Z5429,Z515,Z515⟩,⟨Z1421,Z6164,Z1421,Z1421⟩,(R u44 Z2267 44),Z3609⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5573 u50 50) u53 53) u117 117),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1606,Z6488,Z1606,Z1606⟩,(R Z2556 u117 117),(R (R (R Z4240 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨Z87,(R Z4852 u38 38),Z87,Z87⟩,⟨(R u84 Z1007 84),(R (R Z5741 u38 38) u50 50),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 Z1851 99),Z6860,(R u99 Z1851 99),(R u99 Z1851 99)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z361 71),(R (R (R Z5281 u22 22) u53 53) u117 117),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1219 84),Z5984,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u121 Z2115 121),Z7725,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3378⟩,⟨⟨Z548,(R (R (R Z5460 u38 38) u53 53) u117 117),Z548,Z548⟩,⟨(R u84 Z1440 84),Z6226,(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R u126 Z2380 126),Z3665⟩,⟨⟨(R u80 (R u78 Z797 78) 80),(R (R Z5628 u53 53) u117 117),(R u80 (R u78 Z797 78) 80),(R u80 (R u78 Z797 78) 80)⟩,⟨Z1659,Z6532,Z1659,Z1659⟩,Z2646,(R (R Z4456 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4877 u50 50),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1023,(R (R (R Z5775 u50 50) u53 53) u117 117),Z1023,Z1023⟩,⟨(R Z1920 u117 117),Z6893,(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3115⟩,⟨⟨(R u65 Z421 65),(R (R Z5312 u22 22) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1279 121),Z6028,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2186 u108 108),Z7806,(R Z2186 u108 108),(R Z2186 u108 108)⟩,Z3427⟩,⟨⟨(R Z620 u14 14),(R Z5497 u50 50),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨(R u126 Z1533 126),(R Z6362 u28 28),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2415,Z3799⟩,⟨⟨(R u65 Z849 65),(R Z5661 u38 38),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1740,Z6580,Z1740,Z1740⟩,(R u84 Z2696 84),(R Z4648 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4687 u50 50),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z859,Z5670,Z859,Z859⟩,⟨Z1749,Z6596,Z1749,Z1749⟩,(R u84 Z2707 84)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4887,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1051,(R (R Z5784 u53 53) u117 117),Z1051,Z1051⟩,⟨Z1955,Z6900,Z1955,Z1955⟩,(R Z3123 u108 108)⟩,⟨⟨(R u65 Z430 65),Z5353,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6056,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u99 Z2226 99),Z7836,(R u99 Z2226 99),(R u99 Z2226 99)⟩,Z3445⟩,⟨⟨(R u78 Z628 78),(R (R (R Z5505 u53 53) u117 117) u127 127),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6394,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,Z2427,Z3854⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4793 u50 50),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z907,(R (R (R Z5694 u50 50) u53 53) u117 117),Z907,Z907⟩,⟨(R u99 Z1793 99),Z6688,(R u99 Z1793 99),(R u99 Z1793 99)⟩,(R u56 (R u54 Z2890 54) 56)⟩,⟨⟨(R u7 Z304 7),(R (R (R Z5218 u22 22) u53 53) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1129,(R Z5838 u50 50),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z7252 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u78 Z478 78),(R Z5406 u50 50),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1377,Z6114,Z1377,Z1377⟩,(R u44 Z2254 44),Z3545⟩,⟨⟨(R u78 Z696 78),(R Z5545 u50 50),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1581,Z6444,Z1581,Z1581⟩,(R u80 Z2490 80),Z4020⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4838 u38 38),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z969 u67 67),(R (R (R Z5721 u38 38) u53 53) u117 117),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u44 Z1832 44),Z6834,(R u44 Z1832 44),(R u44 Z1832 44)⟩,(R u121 Z2960 121)⟩,⟨⟨(R u71 Z330 71),(R (R Z5261 u22 22) u38 38),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1169 71),Z5956,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2071,(R Z7568 u28 28),Z2071,Z2071⟩,Z3341⟩,⟨⟨Z523,Z5436,Z523,Z523⟩,⟨(R u84 Z1428 84),Z6188,(R u84 Z1428 84),(R u84 Z1428 84)⟩,Z2323,Z3616⟩,⟨⟨(R u71 Z748 71),(R Z5586 u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u80 Z1635 80),Z6500,(R u80 Z1635 80),(R u80 Z1635 80)⟩,(R Z2608 u118 118),(R (R Z4356 u53 53) u117 117)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4862 u50 50),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1012 84),(R Z5755 u50 50),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1870 u108 108),Z6876,(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z366 71),(R Z5290 u22 22),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,Z5994,Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z7740 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3386⟩,⟨⟨Z574,Z5474,Z574,Z574⟩,⟨(R (R Z1470 u30 30) u61 61),Z6252,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,(R u126 (R u78 Z2390 78) 126),Z3729⟩,⟨⟨(R u80 Z803 80),(R Z5638 u50 50),(R u80 Z803 80),(R u80 Z803 80)⟩,⟨(R u65 Z1695 65),(R Z6548 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u99 Z2656 99),(R Z4548 u38 38)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R (R (R Z4720 u53 53) u117 117) u127 127),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u84 Z891 84),(R Z5674 u50 50),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1753,Z6622,Z1753,Z1753⟩,Z2825⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R Z4892 u50 50),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1073 u117 117),(R Z5795 u127 127),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R Z1974 u118 118),Z7044,(R Z1974 u118 118),(R Z1974 u118 118)⟩,(R u126 Z3198 126)⟩,⟨⟨Z443,(R (R (R Z5369 u38 38) u53 53) u117 117),Z443,Z443⟩,⟨Z1338,(R Z6064 u28 28),Z1338,Z1338⟩,(R Z2238 u108 108),Z3491⟩,⟨⟨Z644,Z5513,Z644,Z644⟩,⟨Z1553,Z6406,Z1553,Z1553⟩,Z2438,Z3861⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4800,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z915,(R Z5701 u127 127),Z915,Z915⟩,⟨(R u99 Z1799 99),Z6710,(R u99 Z1799 99),(R u99 Z1799 99)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u7 Z311 7),(R (R (R Z5231 u22 22) u53 53) u117 117),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u7 Z1139 7),(R Z5846 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2019 71),Z7260,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3306 126)⟩,⟨⟨(R u78 Z484 78),Z5418,(R u78 Z484 78),(R u78 Z484 78)⟩,⟨Z1386,(R Z6130 u28 28),Z1386,Z1386⟩,(R u44 Z2258 44),Z3563⟩,⟨⟨(R u7 Z719 7),(R Z5558 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1591,(R Z6456 u28 28),Z1591,Z1591⟩,(R u57 Z2521 57),(R Z4196 u22 22)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4842,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1000 84),(R (R Z5731 u38 38) u127 127),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u44 Z1836 44),(R Z6842 u28 28),(R u44 Z1836 44),(R u44 Z1836 44)⟩,(R u121 Z2964 121)⟩,⟨⟨Z334,(R Z5268 u22 22),Z334,Z334⟩,⟨(R u71 Z1175 71),Z5966,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u120 120),(R Z7591 u28 28),(R Z2079 u120 120),(R Z2079 u120 120)⟩,Z3355⟩,⟨⟨Z538,(R Z5442 u127 127),Z538,Z538⟩,⟨Z1432,(R Z6196 u28 28),Z1432,Z1432⟩,Z2336,Z3632⟩,⟨⟨(R u80 (R u78 Z787 78) 80),(R Z5601 u38 38),(R u80 (R u78 Z787 78) 80),(R u80 (R u78 Z787 78) 80)⟩,⟨(R u80 Z1640 80),Z6514,(R u80 Z1640 80),(R u80 Z1640 80)⟩,Z2613,Z4396⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4868,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u84 Z1016 84),Z5766,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R (R Z1895 u38 38) u53 53),Z6885,(R (R Z1895 u38 38) u53 53),(R (R Z1895 u38 38) u53 53)⟩,(R u121 Z3058 121)⟩,⟨⟨(R u71 Z370 71),(R (R Z5297 u22 22) u127 127),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1265 121),Z6008,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2136,(R Z7754 u28 28),Z2136,Z2136⟩,Z3413⟩,⟨⟨(R u80 Z583 80),Z5481,(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1490,Z6262,Z1490,Z1490⟩,Z2401,Z3754⟩,⟨⟨(R u1 Z814 1),(R (R Z5643 u53 53) u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1703 65),(R Z6560 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,Z2666,(R Z4567 u50 50)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4775 u22 22),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,Z5680,Z897,Z897⟩,⟨Z1757,Z6664,Z1757,Z1757⟩,(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨⟨(R u78 Z288 78),(R (R (R Z4900 u53 53) u117 117) u127 127),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1105,(R Z5802 u50 50),Z1105,Z1105⟩,⟨(R u7 Z1981 7),(R Z7134 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3203 126)⟩,⟨⟨Z460,Z5380,Z460,Z460⟩,⟨Z1358,Z6082,Z1358,Z1358⟩,(R u44 Z2246 44),Z3501⟩,⟨⟨(R u80 (R u78 Z681 78) 80),Z5519,(R u80 (R u78 Z681 78) 80),(R u80 (R u78 Z681 78) 80)⟩,⟨Z1558,Z6414,Z1558,Z1558⟩,(R Z2450 u127 127),Z3868⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4813,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z941 u20 20),(R Z5708 u38 38),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u99 (R Z1814 u67 67) 99),Z6739,(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u7 Z317 7),(R (R (R Z5243 u22 22) u53 53) u117 117),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),(R Z5855 u50 50),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z7359 u28 28),Z2030,Z2030⟩,Z3319⟩,⟨⟨Z499,Z5424,Z499,Z499⟩,⟨Z1391,Z6150,Z1391,Z1391⟩,(R u44 Z2262 44),Z3589⟩,⟨⟨(R u7 Z725 7),(R Z5566 u50 50),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1603 u127 127),Z6476,(R Z1603 u127 127),(R Z1603 u127 127)⟩,(R u121 Z2542 121),(R Z4220 u22 22)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4848 u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1004 84),(R (R Z5737 u38 38) u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u99 Z1847 99),Z6851,(R u99 Z1847 99),(R u99 Z1847 99)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u7 Z340 7),(R Z5278 u22 22),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1209 84),Z5978,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u57 Z2086 57),(R Z7596 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3373⟩,⟨⟨(R Z544 u67 67),(R Z5454 u38 38),(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u84 Z1437 84),Z6214,(R u84 Z1437 84),(R u84 Z1437 84)⟩,Z2345,Z3641⟩,⟨⟨(R u80 Z794 80),(R Z5616 u127 127),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u80 Z1651 80),Z6526,(R u80 Z1651 80),(R u80 Z1651 80)⟩,(R Z2634 u35 35),(R Z4420 u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4874,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z1020 84),Z5772,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1902,Z6890,Z1902,Z1902⟩,Z3071⟩,⟨⟨(R u1 Z398 1),(R (R (R Z5303 u22 22) u53 53) u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1274 121),Z6022,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2180,(R Z7767 u28 28),Z2180,Z2180⟩,Z3422⟩,⟨⟨(R Z596 u108 108),(R (R Z5490 u53 53) u117 117),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1498,Z6292,Z1498,Z1498⟩,Z2409,Z3762⟩,⟨⟨(R u65 Z843 65),(R Z5656 u38 38),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1735 u38 38) u50 50),(R Z6568 u28 28),(R (R Z1735 u38 38) u50 50),(R (R Z1735 u38 38) u50 50)⟩,(R (R Z2690 u20 20) u50 50),Z4616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4780 u22 22) u53 53) u117 117),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z903 84),(R (R Z5689 u53 53) u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1761,Z6680,Z1761,Z1761⟩,(R u56 (R u54 Z2882 54) 56)⟩,⟨⟨Z292,(R Z5212 u22 22),Z292,Z292⟩,⟨(R Z1125 u118 118),(R (R (R Z5824 u50 50) u53 53) u117 117),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1993 7),(R Z7217 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u126 (R Z3210 u118 118) 126)⟩,⟨⟨Z469,(R (R Z5399 u53 53) u117 117),Z469,Z469⟩,⟨Z1370,Z6098,Z1370,Z1370⟩,(R u44 Z2250 44),Z3519⟩,⟨⟨(R u80 (R u78 Z690 78) 80),(R Z5534 u38 38),(R u80 (R u78 Z690 78) 80),(R u80 (R u78 Z690 78) 80)⟩,⟨Z1574,Z6430,Z1574,Z1574⟩,Z2454,Z3882⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4825 u127 127),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z947 84),(R Z5715 u38 38),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1818,Z6771,Z1818,Z1818⟩,(R u121 Z2956 121)⟩,⟨⟨(R u71 Z322 71),(R (R Z5252 u22 22) u50 50),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1161 71),(R (R Z5862 u50 50) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2058,Z7390,Z2058,Z2058⟩,Z3324⟩,⟨⟨Z517,(R Z5430 u127 127),Z517,Z517⟩,⟨(R u84 Z1422 84),Z6166,(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u44 Z2268 44),Z3610⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5576 u50 50) u127 127),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6492,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2589,(R Z4248 u22 22)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z4855 u38 38) u53 53) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1008 84),(R (R (R Z5743 u38 38) u53 53) u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u99 Z1854 99),Z6861,(R u99 Z1854 99),(R u99 Z1854 99)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z5283 u22 22),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u84 Z1220 84),Z5986,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u121 Z2117 121),(R Z7733 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3380⟩,⟨⟨(R u44 Z550 44),(R Z5467 u50 50),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨Z1443,Z6232,Z1443,Z1443⟩,(R u126 Z2382 126),Z3670⟩,⟨⟨(R u80 (R u78 Z798 78) 80),(R Z5631 u127 127),(R u80 (R u78 Z798 78) 80),(R u80 (R u78 Z798 78) 80)⟩,⟨(R u1 Z1666 1),(R Z6534 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u99 Z2647 99),(R Z4472 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4881,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1044 u22 22),(R Z5777 u50 50),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1921 u117 117),Z6895,(R Z1921 u117 117),(R Z1921 u117 117)⟩,(R Z3118 u108 108)⟩,⟨⟨(R u65 Z422 65),Z5322,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1280 121),Z6030,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2187,Z7809,Z2187,Z2187⟩,Z3428⟩,⟨⟨(R Z621 u14 14),(R (R Z5498 u50 50) u127 127),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u126 Z1535 126),Z6368,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2417,Z3823⟩,⟨⟨(R u65 Z851 65),Z5663,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1741,Z6582,Z1741,Z1741⟩,Z2700,Z4668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4696 u53 53) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z864,(R Z5671 u127 127),Z864,Z864⟩,⟨Z1750,Z6598,Z1750,Z1750⟩,(R u84 Z2708 84)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4888 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1054,(R (R (R Z5785 u53 53) u117 117) u127 127),Z1054,Z1054⟩,⟨Z1957,(R Z6961 u28 28),Z1957,Z1957⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u65 Z431 65),Z5356,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z6058,Z1328,Z1328⟩,⟨(R u99 Z2230 99),Z7846,(R u99 Z2230 99),(R u99 Z2230 99)⟩,Z3446⟩,⟨⟨(R u78 Z631 78),(R Z5508 u127 127),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u126 Z1544 126),Z6398,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2428,Z3858⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4795 u53 53) u117 117),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z5696 u50 50),Z908,Z908⟩,⟨(R u99 Z1794 99),Z6702,(R u99 Z1794 99),(R u99 Z1794 99)⟩,(R u56 (R u54 Z2891 54) 56)⟩,⟨⟨(R u7 Z305 7),(R (R Z5224 u22 22) u38 38),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u7 Z1132 7),(R (R (R Z5839 u50 50) u53 53) u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z7254 u28 28),(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u78 Z479 78),(R (R Z5408 u53 53) u117 117),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1378,Z6118,Z1378,Z1378⟩,(R u44 Z2255 44),Z3546⟩,⟨⟨(R u78 Z703 78),Z5549,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1582,Z6448,Z1582,Z1582⟩,(R u80 Z2495 80),(R (R Z4036 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4839,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z997 84),(R (R Z5724 u38 38) u127 127),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u44 Z1833 44),Z6837,(R u44 Z1833 44),(R u44 Z1833 44)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z331 71),(R (R (R Z5262 u22 22) u38 38) u50 50),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1171 71),Z5960,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2074,(R Z7578 u28 28),Z2074,Z2074⟩,Z3351⟩,⟨⟨Z526,(R Z5437 u50 50),Z526,Z526⟩,⟨(R u84 Z1429 84),Z6190,(R u84 Z1429 84),(R u84 Z1429 84)⟩,Z2330,Z3618⟩,⟨⟨(R u71 Z749 71),(R Z5587 u38 38),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1637,Z6502,Z1637,Z1637⟩,Z2610,(R Z4380 u38 38)⟩⟩,⟨⟨⟨Z163,(R (R Z4864 u53 53) u117 117),Z163,Z163⟩,⟨(R u84 Z1013 84),(R (R Z5757 u53 53) u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,Z6881,Z1871,Z1871⟩,(R u121 Z3046 121)⟩,⟨⟨(R u71 Z367 71),(R (R Z5292 u22 22) u50 50),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1239 57),Z5996,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2126 121),(R Z7743 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3388⟩,⟨⟨Z575,(R Z5475 u50 50),Z575,Z575⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6254 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u126 Z2391 126),Z3732⟩,⟨⟨(R u80 Z804 80),(R (R (R Z5639 u50 50) u53 53) u117 117),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z6550 u28 28),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,(R u99 Z2658 99),Z4556⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4768 u22 22),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z892 84),(R (R Z5676 u53 53) u117 117),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,Z6626,Z1754,Z1754⟩,(R u56 Z2830 56)⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4893 u50 50) u127 127),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1074 u117 117),(R Z5796 u50 50),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z1975 u118 118),(R Z7097 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,(R u126 Z3199 126)⟩,⟨⟨Z450,Z5375,Z450,Z450⟩,⟨Z1339,Z6068,Z1339,Z1339⟩,(R u44 Z2243 44),Z3495⟩,⟨⟨Z651,Z5514,Z651,Z651⟩,⟨Z1554,Z6408,Z1554,Z1554⟩,Z2440,Z3862⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4807 u50 50),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨Z917,(R (R Z5703 u53 53) u117 117),Z917,Z917⟩,⟨(R u99 Z1805 99),Z6712,(R u99 Z1805 99),(R u99 Z1805 99)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u7 Z314 7),(R (R Z5234 u22 22) u127 127),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),(R (R (R Z5849 u53 53) u117 117) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z7292,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨(R u78 Z485 78),Z5421,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1388,Z6134,Z1388,Z1388⟩,(R u44 Z2259 44),Z3564⟩,⟨⟨(R u7 Z720 7),Z5559,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1600,Z6460,Z1600,Z1600⟩,(R u57 Z2522 57),(R Z4200 u22 22)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4843 u50 50),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1001 84),(R (R Z5732 u38 38) u50 50),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1837,(R Z6843 u28 28),Z1837,Z1837⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R u7 Z335 7),(R (R Z5271 u22 22) u50 50),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1177,Z5968,Z1177,Z1177⟩,⟨(R Z2080 u120 120),(R Z7592 u28 28),(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3357⟩,⟨⟨(R Z540 u67 67),(R Z5443 u38 38),(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1433,Z6200,Z1433,Z1433⟩,Z2339,Z3633⟩,⟨⟨(R u80 (R u78 Z788 78) 80),(R Z5611 u50 50),(R u80 (R u78 Z788 78) 80),(R u80 (R u78 Z788 78) 80)⟩,⟨(R u80 Z1642 80),Z6516,(R u80 Z1642 80),(R u80 Z1642 80)⟩,Z2617,(R (R Z4407 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4869,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z1017 84),(R Z5767 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1897 u53 53),Z6887,(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u121 Z3059 121)⟩,⟨⟨Z387,(R (R (R (R Z5299 u22 22) u50 50) u53 53) u117 117),Z387,Z387⟩,⟨(R u121 Z1268 121),Z6010,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2140 44),(R Z7760 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,Z3415⟩,⟨⟨(R u80 Z584 80),(R (R Z5484 u53 53) u117 117),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1495,Z6276,Z1495,Z1495⟩,Z2402,Z3755⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5649 u53 53) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1704 65),(R Z6562 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u56 Z2671 56),Z4584⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4776 u22 22),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z899,(R (R Z5683 u53 53) u117 117),Z899,Z899⟩,⟨Z1758,Z6666,Z1758,Z1758⟩,(R (R Z2876 u120 120) u127 127)⟩,⟨⟨Z289,(R Z5196 u22 22),Z289,Z289⟩,⟨Z1108,(R (R (R Z5803 u50 50) u53 53) u117 117),Z1108,Z1108⟩,⟨(R u7 Z1986 7),(R Z7136 u28 28),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 Z3205 126)⟩,⟨⟨(R Z462 u14 14),(R (R Z5386 u53 53) u117 117),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R Z1363 u28 28),Z6084,(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u44 Z2247 44),Z3503⟩,⟨⟨(R u80 (R u78 Z682 78) 80),(R Z5521 u38 38),(R u80 (R u78 Z682 78) 80),(R u80 (R u78 Z682 78) 80)⟩,⟨Z1560,Z6416,Z1560,Z1560⟩,(R Z2451 u127 127),Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4818,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),(R Z5709 u38 38),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u99 (R Z1815 u67 67) 99),(R Z6754 u28 28),(R u99 (R Z1815 u67 67) 99),(R u99 (R Z1815 u67 67) 99)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u71 Z318 71),(R Z5245 u22 22),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1148 7),(R (R Z5856 u50 50) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u56 Z2047 56),(R Z7360 u28 28),(R u56 Z2047 56),(R u56 Z2047 56)⟩,Z3320⟩,⟨⟨Z503,(R Z5425 u50 50),Z503,Z503⟩,⟨Z1392,Z6160,Z1392,Z1392⟩,(R u44 Z2264 44),Z3591⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R Z5568 u53 53) u117 117),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R Z1604 u127 127),Z6484,(R Z1604 u127 127),(R Z1604 u127 127)⟩,(R u121 Z2547 121),(R Z4228 u22 22)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4849 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z1005 84),(R (R Z5738 u38 38) u50 50),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u99 Z1848 99),Z6857,(R u99 Z1848 99),(R u99 Z1848 99)⟩,Z3018⟩,⟨⟨(R u7 Z341 7),(R (R Z5279 u22 22) u50 50),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1210,Z5980,Z1210,Z1210⟩,⟨(R u57 Z2089 57),(R Z7650 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3375⟩,⟨⟨(R Z545 u67 67),(R Z5456 u38 38),(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R u84 Z1438 84),Z6216,(R u84 Z1438 84),(R u84 Z1438 84)⟩,Z2346,Z3661⟩,⟨⟨(R u80 (R u78 Z795 78) 80),(R (R Z5621 u53 53) u117 117),(R u80 (R u78 Z795 78) 80),(R u80 (R u78 Z795 78) 80)⟩,⟨(R u80 Z1652 80),Z6528,(R u80 Z1652 80),(R u80 Z1652 80)⟩,(R u99 Z2642 99),Z4432⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4875 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z1021 84),(R Z5773 u127 127),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1908,(R Z6891 u28 28),Z1908,Z1908⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R (R Z5308 u22 22) u53 53) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1276 121),Z6024,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2183 u108 108),Z7771,(R Z2183 u108 108),(R Z2183 u108 108)⟩,Z3424⟩,⟨⟨Z599,(R Z5493 u127 127),Z599,Z599⟩,⟨Z1499,Z6356,Z1499,Z1499⟩,Z2412,Z3763⟩,⟨⟨(R u65 Z845 65),(R Z5658 u38 38),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1736 u50 50),Z6570,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2694,Z4624⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4782 u22 22),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z904 84),Z5691,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1762,Z6682,Z1762,Z1762⟩,(R u56 Z2884 56)⟩,⟨⟨(R u78 Z293 78),(R Z5213 u22 22),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R Z1126 u118 118),(R (R Z5828 u53 53) u117 117),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),Z7235,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3231⟩,⟨⟨Z470,Z5401,Z470,Z470⟩,⟨Z1372,Z6100,Z1372,Z1372⟩,(R u44 Z2251 44),Z3521⟩,⟨⟨(R u80 (R u78 Z691 78) 80),(R Z5535 u38 38),(R u80 (R u78 Z691 78) 80),(R u80 (R u78 Z691 78) 80)⟩,⟨Z1578,Z6432,Z1578,Z1578⟩,(R u44 Z2459 44),Z3883⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4832 u50 50),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z948 84),(R Z5718 u38 38),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u44 Z1829 44),Z6774,(R u44 Z1829 44),(R u44 Z1829 44)⟩,(R u121 Z2957 121)⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5254 u22 22) u53 53) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1163 71),(R (R Z5864 u53 53) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2061,(R Z7491 u28 28),Z2061,Z2061⟩,Z3325⟩,⟨⟨Z518,Z5433,Z518,Z518⟩,⟨Z1423,Z6168,Z1423,Z1423⟩,Z2295,Z3613⟩,⟨⟨(R u71 Z742 71),(R Z5580 u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z6494 u28 28),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,Z2596,Z4332⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4857 u38 38),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1009 84),(R (R (R Z5748 u38 38) u53 53) u117 117),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1856,Z6869,Z1856,Z1856⟩,(R u57 Z3029 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z5284 u22 22) u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1222,Z5988,Z1222,Z1222⟩,⟨(R u121 Z2119 121),(R Z7736 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3382⟩,⟨⟨(R u44 Z555 44),Z5468,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨Z1447,Z6244,Z1447,Z1447⟩,(R u126 (R u78 Z2384 78) 126),Z3691⟩,⟨⟨(R u80 (R u78 Z799 78) 80),(R Z5632 u50 50),(R u80 (R u78 Z799 78) 80),(R u80 (R u78 Z799 78) 80)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6536 u28 28),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,(R u99 Z2649 99),(R Z4524 u38 38)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4882 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z1046 u22 22) u53 53),(R (R Z5778 u50 50) u127 127),(R (R Z1046 u22 22) u53 53),(R (R Z1046 u22 22) u53 53)⟩,⟨(R Z1923 u117 117),Z6896,(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3119⟩,⟨⟨(R u65 Z424 65),(R (R Z5323 u53 53) u117 117),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1282,Z6032,Z1282,Z1282⟩,⟨(R Z2188 u108 108),Z7810,(R Z2188 u108 108),(R Z2188 u108 108)⟩,Z3430⟩,⟨⟨(R Z623 u14 14),(R (R Z5499 u53 53) u117 117),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6370,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,Z2423,Z3830⟩,⟨⟨(R u65 Z853 65),Z5665,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1743,Z6584,Z1743,Z1743⟩,(R u84 Z2701 84),(R Z4672 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4716 u53 53) u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R (R Z887 u20 20) u22 22) u50 50),Z5672,(R (R (R Z887 u20 20) u22 22) u50 50),(R (R (R Z887 u20 20) u22 22) u50 50)⟩,⟨Z1751,Z6600,Z1751,Z1751⟩,(R u84 Z2712 84)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4889 u50 50),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1060,(R Z5788 u127 127),Z1060,Z1060⟩,⟨Z1963,(R Z6996 u28 28),Z1963,Z1963⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z436,(R (R Z5359 u53 53) u117 117),Z436,Z436⟩,⟨Z1336,Z6060,Z1336,Z1336⟩,(R u99 Z2233 99),Z3447⟩,⟨⟨(R u78 Z632 78),Z5511,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6400,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,Z2432,Z3859⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4797,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R (R Z5697 u50 50) u127 127),Z909,Z909⟩,⟨(R u99 Z1796 99),Z6704,(R u99 Z1796 99),(R u99 Z1796 99)⟩,(R u56 (R u54 Z2894 54) 56)⟩,⟨⟨(R u7 Z306 7),(R Z5227 u22 22),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1135 7),(R Z5841 u50 50),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z7255 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 Z3302 126)⟩,⟨⟨Z481,(R (R Z5413 u53 53) u117 117),Z481,Z481⟩,⟨Z1379,Z6126,Z1379,Z1379⟩,(R u44 Z2256 44),Z3547⟩,⟨⟨Z705,(R Z5550 u127 127),Z705,Z705⟩,⟨Z1584,Z6450,Z1584,Z1584⟩,(R u80 Z2500 80),Z4044⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z998 84),(R Z5725 u38 38),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1834,(R Z6839 u28 28),Z1834,Z1834⟩,(R u121 Z2962 121)⟩,⟨⟨(R u71 Z332 71),(R (R (R (R Z5264 u22 22) u38 38) u53 53) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1172 71),Z5962,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u120 120),(R Z7588 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,Z3352⟩,⟨⟨Z529,(R (R Z5439 u53 53) u117 117),Z529,Z529⟩,⟨Z1430,Z6192,Z1430,Z1430⟩,Z2332,Z3619⟩,⟨⟨(R u71 Z751 71),(R (R Z5594 u53 53) u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u80 Z1638 80),Z6504,(R u80 Z1638 80),(R u80 Z1638 80)⟩,(R Z2611 u118 118),Z4384⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4866,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1014 84),Z5759,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R Z1893 u38 38),Z6883,(R Z1893 u38 38),(R Z1893 u38 38)⟩,(R u121 Z3047 121)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R (R (R Z5294 u22 22) u53 53) u117 117),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 Z1242 57),Z5998,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2128 121),(R Z7745 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3390⟩,⟨⟨(R u80 Z577 80),(R (R Z5477 u53 53) u117 117),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨Z1485,(R Z6256 u28 28),Z1485,Z1485⟩,(R u126 (R u78 Z2393 78) 126),Z3735⟩,⟨⟨(R u80 Z809 80),(R Z5641 u50 50),(R u80 Z809 80),(R u80 Z809 80)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6552 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,(R u99 Z2659 99),Z4564⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4772 u22 22),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z894 84),Z5678,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1755,Z6628,Z1755,Z1755⟩,(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4894 u53 53) u117 117),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R Z1075 u117 117),(R (R Z5798 u53 53) u117 117),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1976 u118 118),(R Z7129 u28 28),(R Z1976 u118 118),(R Z1976 u118 118)⟩,(R u126 Z3200 126)⟩,⟨⟨Z454,(R Z5376 u50 50),Z454,Z454⟩,⟨Z1340,Z6070,Z1340,Z1340⟩,(R u44 Z2244 44),Z3498⟩,⟨⟨(R u80 (R u78 Z679 78) 80),(R Z5515 u50 50),(R u80 (R u78 Z679 78) 80),(R u80 (R u78 Z679 78) 80)⟩,⟨Z1556,(R Z6410 u28 28),Z1556,Z1556⟩,(R Z2448 u127 127),Z3864⟩⟩,⟨⟨⟨Z35,(R (R Z4809 u53 53) u117 117),Z35,Z35⟩,⟨(R Z938 u20 20),(R (R (R Z5704 u53 53) u117 117) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u99 Z1808 99),Z6713,(R u99 Z1808 99),(R u99 Z1808 99)⟩,(R u121 Z2950 121)⟩,⟨⟨(R u7 Z315 7),(R Z5235 u22 22),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),(R Z5852 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z7322 u28 28),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,Z3317⟩,⟨⟨Z490,Z5422,Z490,Z490⟩,⟨Z1389,Z6136,Z1389,Z1389⟩,(R u44 Z2260 44),Z3572⟩,⟨⟨(R u7 Z722 7),(R (R Z5562 u53 53) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1601 u127 127),Z6462,(R Z1601 u127 127),(R Z1601 u127 127)⟩,(R u121 Z2535 121),(R (R Z4212 u22 22) u38 38)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4845 u53 53) u117 117),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1002 84),(R (R (R Z5734 u38 38) u53 53) u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u44 Z1838 44),(R Z6845 u28 28),(R u44 Z1838 44),(R u44 Z1838 44)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5273 u22 22) u53 53) u117 117),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1182,Z5974,Z1182,Z1182⟩,⟨(R Z2081 u120 120),(R Z7594 u28 28),(R Z2081 u120 120),(R Z2081 u120 120)⟩,Z3359⟩,⟨⟨(R Z541 u67 67),Z5444,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u84 Z1434 84),Z6202,(R u84 Z1434 84),(R u84 Z1434 84)⟩,Z2342,Z3635⟩,⟨⟨(R u80 Z790 80),(R (R Z5613 u53 53) u117 117),(R u80 Z790 80),(R u80 Z790 80)⟩,⟨(R u80 Z1646 80),Z6522,(R u80 Z1646 80),(R u80 Z1646 80)⟩,Z2620,(R (R Z4408 u53 53) u117 117)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4870 u50 50),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1018 84),(R Z5768 u50 50),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1898,Z6888,Z1898,Z1898⟩,(R u121 Z3060 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z5301 u22 22) u50 50),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1270 121),Z6012,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2151 44),(R Z7761 u28 28),(R u44 Z2151 44),(R u44 Z2151 44)⟩,Z3417⟩,⟨⟨Z586,(R Z5487 u127 127),Z586,Z586⟩,⟨Z1496,Z6284,Z1496,Z1496⟩,Z2404,Z3756⟩,⟨⟨(R u1 Z823 1),(R Z5652 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z6564 u28 28),Z1712,Z1712⟩,(R u56 Z2672 56),Z4596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4777 u22 22),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z901 84),(R Z5686 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1759,Z6668,Z1759,Z1759⟩,(R (R Z2877 u117 117) u127 127)⟩,⟨⟨(R u78 Z290 78),(R (R (R Z5204 u22 22) u53 53) u117 117),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1114,(R Z5805 u50 50),Z1114,Z1114⟩,⟨(R u7 Z1987 7),Z7140,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u126 Z3206 126)⟩,⟨⟨Z464,(R (R Z5393 u53 53) u117 117),Z464,Z464⟩,⟨(R Z1364 u28 28),Z6092,(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u44 Z2248 44),Z3505⟩,⟨⟨(R u78 Z683 78),Z5522,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1564,Z6418,Z1564,Z1564⟩,(R Z2452 u127 127),Z3880⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4820 u50 50),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z943,(R Z5710 u38 38),Z943,Z943⟩,⟨(R u99 (R Z1816 u67 67) 99),Z6755,(R u99 (R Z1816 u67 67) 99),(R u99 (R Z1816 u67 67) 99)⟩,(R u121 Z2954 121)⟩,⟨⟨(R u71 Z320 71),(R (R Z5247 u22 22) u38 38),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z5858 u50 50) u53 53) u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2052 u38 38),Z7372,(R Z2052 u38 38),(R Z2052 u38 38)⟩,Z3322⟩,⟨⟨Z514,(R (R Z5427 u53 53) u117 117),Z514,Z514⟩,⟨Z1393,Z6162,Z1393,Z1393⟩,(R u44 Z2266 44),Z3608⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5571 u127 127),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R Z1605 u127 127),Z6486,(R Z1605 u127 127),(R Z1605 u127 127)⟩,(R u121 Z2548 121),(R (R (R Z4239 u22 22) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4850 u38 38),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1006 84),(R (R (R (R Z5739 u38 38) u50 50) u53 53) u117 117),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u99 Z1850 99),Z6858,(R u99 Z1850 99),(R u99 Z1850 99)⟩,(R u57 Z3019 57)⟩,⟨⟨(R u7 Z344 7),(R Z5280 u22 22),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1213 84),Z5982,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u121 Z2112 121),(R Z7692 u28 28),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3376⟩,⟨⟨Z546,(R (R Z5458 u38 38) u50 50),Z546,Z546⟩,⟨Z1439,Z6224,Z1439,Z1439⟩,(R u126 Z2377 126),Z3663⟩,⟨⟨(R u80 (R u78 Z796 78) 80),(R Z5624 u127 127),(R u80 (R u78 Z796 78) 80),(R u80 (R u78 Z796 78) 80)⟩,⟨Z1654,Z6530,Z1654,Z1654⟩,(R u99 Z2645 99),Z4444⟩⟩,⟨⟨⟨(R Z189 u67 67),Z4876,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u84 Z1022 84),(R Z5774 u50 50),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1919,Z6892,Z1919,Z1919⟩,Z3106⟩,⟨⟨(R u65 Z418 65),(R (R (R (R Z5309 u22 22) u53 53) u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1277 121),Z6026,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2185 u108 108),Z7803,(R Z2185 u108 108),(R Z2185 u108 108)⟩,Z3425⟩,⟨⟨Z615,(R (R (R Z5495 u50 50) u53 53) u117 117),Z615,Z615⟩,⟨(R u126 Z1530 126),Z6358,(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2413,Z3789⟩,⟨⟨(R u65 Z847 65),(R (R (R Z5659 u38 38) u53 53) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1738 u38 38) u50 50),Z6572,(R (R Z1738 u38 38) u50 50),(R (R Z1738 u38 38) u50 50)⟩,Z2695,(R (R Z4636 u53 53) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4783 u22 22) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z905 84),(R Z5692 u127 127),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1763,Z6684,Z1763,Z1763⟩,(R u56 Z2885 56)⟩,⟨⟨Z296,(R Z5214 u22 22),Z296,Z296⟩,⟨(R Z1127 u118 118),(R Z5831 u127 127),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),(R Z7248 u28 28),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u78 Z472 78),(R Z5403 u50 50),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1373,Z6102,Z1373,Z1373⟩,(R u44 Z2252 44),Z3522⟩,⟨⟨(R u80 (R u78 Z692 78) 80),(R (R (R Z5538 u38 38) u53 53) u117 117),(R u80 (R u78 Z692 78) 80),(R u80 (R u78 Z692 78) 80)⟩,⟨Z1579,Z6440,Z1579,Z1579⟩,(R (R (R Z2478 u16 16) u46 46) u64 64),Z3886⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4834 u53 53) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z950 84),(R (R Z5719 u38 38) u50 50),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1830,Z6777,Z1830,Z1830⟩,(R u121 Z2958 121)⟩,⟨⟨(R u71 Z325 71),(R Z5256 u22 22),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5871 u53 53) u117 117) u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2067,(R Z7523 u28 28),Z2067,Z2067⟩,Z3326⟩,⟨⟨Z519,Z5434,Z519,Z519⟩,⟨(R u84 Z1425 84),Z6172,(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2310,Z3614⟩,⟨⟨(R u71 Z745 71),(R (R Z5582 u53 53) u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6496 u28 28),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,Z2602,Z4344⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4859,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1010 84),(R (R (R (R Z5749 u38 38) u53 53) u117 117) u127 127),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1857,Z6872,Z1857,Z1857⟩,(R u57 Z3030 57)⟩,⟨⟨(R u71 Z364 71),(R (R Z5286 u22 22) u50 50),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u84 Z1225 84),(R Z5990 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u121 Z2121 121),(R Z7738 u28 28),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3384⟩,⟨⟨(R u44 Z561 44),(R (R Z5469 u53 53) u117 117),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1461,Z6248,Z1461,Z1461⟩,(R u126 Z2386 126),Z3696⟩,⟨⟨(R u80 (R u78 Z800 78) 80),(R (R Z5634 u53 53) u117 117),(R u80 (R u78 Z800 78) 80),(R u80 (R u78 Z800 78) 80)⟩,⟨(R u65 Z1692 65),(R Z6538 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u99 Z2651 99),(R (R (R Z4539 u38 38) u53 53) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4883 u50 50),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1047 u22 22) u53 53),(R (R Z5779 u53 53) u117 117),(R (R Z1047 u22 22) u53 53),(R (R Z1047 u22 22) u53 53)⟩,⟨Z1951,Z6898,Z1951,Z1951⟩,(R Z3120 u108 108)⟩,⟨⟨(R u65 Z427 65),(R (R Z5336 u53 53) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1288,Z6036,Z1288,Z1288⟩,⟨Z2189,Z7815,Z2189,Z2189⟩,Z3441⟩,⟨⟨Z625,(R Z5502 u127 127),Z625,Z625⟩,⟨(R u126 Z1539 126),Z6380,(R u126 Z1539 126),(R u126 Z1539 126)⟩,Z2425,Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5666 u50 50),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1744,Z6592,Z1744,Z1744⟩,(R u84 Z2702 84),(R (R (R Z4679 u50 50) u53 53) u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27809 ok27809)
