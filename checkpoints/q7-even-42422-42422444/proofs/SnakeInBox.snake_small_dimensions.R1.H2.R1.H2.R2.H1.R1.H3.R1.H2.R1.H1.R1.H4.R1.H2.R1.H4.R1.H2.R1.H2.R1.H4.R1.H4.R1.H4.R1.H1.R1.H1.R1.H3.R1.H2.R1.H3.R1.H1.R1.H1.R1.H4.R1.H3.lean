import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s37226 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3252619) (lf 1130514570298343492) (lf 90117)) (node (lf 11611185315) (lf 1117009265149542484) (lf 765702103586127908) (lf 11611185315)) (node (lf 106115691421873) (lf 8043618180232095678508) (lf 106115691421873) (lf 106115691421873)) (node (lf 69826438324303) (lf 117654187327560) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10268778629) (lf 9060286492) (lf 6493992579054663139336) (lf 10268778629)) (node (lf 26941055131685) (lf 1117019160754192486) (lf 7453376426261984362564) (lf 26941055131685)) (node (lf 4899512329) (lf 8412553066105004310580) (lf 4899512329) (lf 4899512329)) (node (lf 8121147497) (lf 1117010363385987158) (lf 8121147497) (lf 8121147497))) (node (node (lf 99516071190675) (lf 954862086377865268) (lf 7010456379322219577356) (lf 99516071190675)) (node (lf 3959873587) (lf 8412580072309605793816) (lf 3959873587) (lf 3959873587)) (node (lf 1108003719927611542) (lf 8412580088802280210486) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3244303) (lf 1103464381473275916) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 1116994971229945914) (lf 7010456384819777716246) (lf 85232590957989897477251082)) (node (lf 136901614280857) (lf 102259413696540) (lf 136901614280857) (lf 136901614280857)) (node (lf 139652943790294) (lf 8486484160886587736122) (lf 139652943790294) (lf 139652943790294)) (node (lf 3211583) (lf 1130514567882424352) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1597573) (lf 3539327) (lf 134706147213416) (lf 1597573)) (node (lf 1368103) (lf 1117010364392734806) (lf 909828290939273254) (lf 1368103)) (node (lf 9445602264933327044768) (lf 981879282807144492) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 974931) (lf 1035953265466703944) (lf 974931) (lf 974931))) (node (node (lf 9887652990688889487364) (lf 9060565020) (lf 7010528434717234380808) (lf 9887652990688889487364)) (node (lf 103915460010125) (lf 981868287690506264) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832722061) (lf 98962489540660) (lf 14832722061) (lf 14832722061)) (node (lf 2007261) (lf 1035953265466703968) (lf 2007261) (lf 2007261))) (node (node (lf 84022336846697872777953286) (lf 1116991672695062580) (lf 765688909446594572) (lf 84022336846697872777953286)) (node (lf 1387137825643986964) (lf 954846691000483864) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 8120868937) (lf 9371900852629469298742) (lf 8120868937) (lf 8120868937)) (node (lf 3244315) (lf 1130488178797658132) (lf 3244315) (lf 3244315))) (node (node (lf 1279039888305586188) (lf 1026926274868150283) (lf 7305766419586253045782) (lf 1279039888305586188)) (node (lf 105015911276699) (lf 116553870278684) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 954868679756546112) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227975) (lf 134702523793446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 4630585349) (lf 864774700667502616) (lf 5903624711100845686792) (lf 4630585349)) (node (lf 11208532105) (lf 119856096428122) (lf 891813892698193962) (lf 11208532105)) (node (lf 1613893) (lf 963864885371519020) (lf 1613893) (lf 1613893)) (node (lf 2056403) (lf 8412697198885266473044) (lf 2056403) (lf 2056403))) (node (node (lf 1433735) (lf 864785695783780396) (lf 7453340364479616499720) (lf 1433735)) (node (lf 7449600047) (lf 7084360455804573614104) (lf 7449600047) (lf 7449600047)) (node (lf 14698586323) (lf 963869283418030132) (lf 14698586323) (lf 14698586323)) (node (lf 17249067257) (lf 1144050653250650218) (lf 17249067257) (lf 17249067257))) (node (node (lf 1677910037) (lf 100062001020939) (lf 5682272796012252938260) (lf 1677910037)) (node (lf 11437512784544503578662) (lf 1143997876692320280) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 12765570287405265141786) (lf 9371972910223507357750) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3162407) (lf 1130488178931875862) (lf 3162407) (lf 3162407))) (node (node (lf 53330676293661) (lf 119856096297032) (lf 7010510430214329516058) (lf 53330676293661)) (node (lf 35738356244535) (lf 117654858416156) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526599) (lf 963875879816708160) (lf 131407143526599) (lf 131407143526599)) (node (lf 3359067) (lf 1130512369530224682) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221798021) (lf 1116976278524854283) (lf 5903651732698609958920) (lf 13221798021)) (node (lf 58827831877675) (lf 136348770959456) (lf 999903583229689918) (lf 58827831877675)) (node (lf 98531217785703672605851654) (lf 9150611975841031946284) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8523800663) (lf 1144030862041235540) (lf 8523800663) (lf 8523800663))) (node (node (lf 14161191059) (lf 1116987273641295883) (lf 6124985642184786214924) (lf 14161191059)) (node (lf 11215908654132681342992) (lf 819738701508034584) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098995421161226388) (lf 9371972909123995729972) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3449251) (lf 134702523547656) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 954865384644313146) (lf 7010483405318030360596) (lf 101715094446217)) (node (lf 9076653868811560468630) (lf 819754091852234780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332690034767) (lf 1035930175722291258) (lf 53332690034767) (lf 53332690034767)) (node (lf 3375413) (lf 1130494776270176282) (lf 3375413) (lf 3375413))) (node (node (lf 11476967587) (lf 963886877550231636) (lf 891813892027105312) (lf 11476967587)) (node (lf 140200686117039) (lf 136347495776284) (lf 140200686117039) (lf 140200686117039)) (node (lf 66527500738633) (lf 1026926275271098432) (lf 66527500738633) (lf 66527500738633)) (node (lf 3424615) (lf 134703463465030) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 155655) (lf 3449251) (lf 1130534361507938372) (lf 155655)) (node (lf 125906229436579) (lf 981902375571374166) (lf 101166076461092) (lf 125906229436579)) (node (lf 141300197744825) (lf 864785691287486508) (lf 141300197744825) (lf 141300197744825)) (node (lf 13503584176538449985582) (lf 1117010363385823304) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 221195) (lf 116557561364508) (lf 7453223270889304653832) (lf 221195)) (node (lf 3020251173) (lf 136347495776267) (lf 909835983359918150) (lf 3020251173)) (node (lf 58829979639883) (lf 7822284277342989189172) (lf 58829979639883) (lf 58829979639883)) (node (lf 1153058410315284664) (lf 119853881753690) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 117108257235077) (lf 981883680853491723) (lf 828750301761896460) (lf 117108257235077)) (node (lf 12148170915) (lf 954846689523990552) (lf 12148170915) (lf 12148170915)) (node (lf 5839167561) (lf 963870381587365942) (lf 5839167561) (lf 5839167561)) (node (lf 3178773) (lf 1103473177566429196) (lf 3178773) (lf 3178773))) (node (node (lf 119857170497674) (lf 1144016568389681163) (lf 6272613643467817746454) (lf 119857170497674)) (node (lf 16711622809) (lf 102261695397916) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 1026922976333529146) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 1130494776941264932) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1597575) (lf 83571943637016) (lf 5682227753418909384712) (lf 1597575)) (node (lf 10847144912193109417990) (lf 1144031961552699403) (lf 7305766428382346068006) (lf 10847144912193109417990)) (node (lf 5033730115) (lf 94565114118188) (lf 5033730115) (lf 5033730115)) (node (lf 679987) (lf 126450951569480) (lf 679987) (lf 679987))) (node (node (lf 139275) (lf 136347495137291) (lf 828759097586614280) (lf 139275)) (node (lf 846771849111306380) (lf 83569997479960) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 120959836651660) (lf 1116991671688036404) (lf 120959836651660) (lf 120959836651660)) (node (lf 2089087) (lf 126450951569504) (lf 2089087) (lf 2089087))) (node (node (lf 84023517546408279781031942) (lf 1144013269854748683) (lf 792710507210866700) (lf 84023517546408279781031942)) (node (lf 103916265447573) (lf 8412679151501408124952) (lf 103916265447573) (lf 103916265447573)) (node (lf 6510157849) (lf 981884780768084022) (lf 6510157849) (lf 6510157849)) (node (lf 3391773) (lf 1130500273425743892) (lf 3391773) (lf 3391773))) (node (node (lf 6375612447) (lf 105560230330379) (lf 891795196571336726) (lf 6375612447)) (node (lf 9224227824150620029082) (lf 126450682888220) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134155788370084) (lf 1035933474257174592) (lf 134155788370084) (lf 134155788370084)) (node (lf 3162443) (lf 1103490771497566246) (lf 3162443) (lf 3162443)))) (node (node (node (lf 2483200005) (lf 954846693215076376) (lf 8191020976244990836744) (lf 2483200005)) (node (lf 12416589989) (lf 1144034160575987723) (lf 7453340383171314171946) (lf 12416589989)) (node (lf 97926681115941660810297348) (lf 8412697176895033917484) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1728691) (lf 1026937269984690260) (lf 1728691) (lf 1728691))) (node (node (lf 3288473613) (lf 981879282806915079) (lf 7453367386077380771848) (lf 3288473613)) (node (lf 16040468655) (lf 8043591147639215128600) (lf 16040468655) (lf 16040468655)) (node (lf 14430134467) (lf 8412697181293080428596) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 1103464381204840456) (lf 17249018049) (lf 17249018049))) (node (node (lf 18143619751945) (lf 1035927978913873974) (lf 7010438369321756573716) (lf 18143619751945)) (node (lf 105015777091735) (lf 9371972893730832941080) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 9372062982216054931510) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 1130500273559961622) (lf 3309863) (lf 3309863))) (node (node (lf 87046201075363972919787536) (lf 125353654517832) (lf 828759098794573850) (lf 87046201075363972919787536)) (node (lf 69823350956087) (lf 119853881704476) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805726941351) (lf 9150548936441364922432) (lf 135805726941351) (lf 135805726941351)) (node (lf 3490139) (lf 138000118644778) (lf 3490139) (lf 3490139)))) (node (node (node (lf 319495) (lf 1143997877564981272) (lf 828747002958528520) (lf 319495)) (node (lf 90067113590792198824411146) (lf 1035953265466703883) (lf 107764488405060) (lf 90067113590792198824411146)) (node (lf 127008023044291) (lf 1116987273641803820) (lf 127008023044291) (lf 127008023044291)) (node (lf 7986667575) (lf 9371927891819419615318) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 1144008871808172043) (lf 7010429357724455305228) (lf 12013756563)) (node (lf 11879702701) (lf 9371765728147973521432) (lf 11879702701) (lf 11879702701)) (node (lf 6376054855) (lf 1144013269855191092) (lf 6376054855) (lf 6376054855)) (node (lf 3211529) (lf 1103489669972656136) (lf 3211529) (lf 3211529))) (node (node (lf 828746454143238280) (lf 981886979388424203) (lf 6272631656766815633428) (lf 828746454143238280)) (node (lf 136901614297269) (lf 981883680853491740) (lf 136901614297269) (lf 136901614297269)) (node (lf 69825364451415) (lf 8043735281518988918842) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506485) (lf 1130507970409906202) (lf 3506485) (lf 3506485))) (node (node (lf 12013854883) (lf 116554675683335) (lf 7305766425083811184672) (lf 12013854883)) (node (lf 140200551833775) (lf 810742497369554988) (lf 140200551833775) (lf 140200551833775)) (node (lf 7449960523) (lf 1116998268758081600) (lf 7449960523) (lf 7449960523)) (node (lf 3342697) (lf 16845832296) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 286739) (lf 3187075) (lf 138001997692998) (lf 286739)) (node (lf 12148056197) (lf 117657073090646) (lf 7010528451209908797478) (lf 12148056197)) (node (lf 106115557105825) (lf 864785692898099244) (lf 106115557105825) (lf 106115557105825)) (node (lf 17114718383) (lf 1035947767908483144) (lf 17114718383) (lf 17114718383))) (node (node (lf 1269899) (lf 119856096296988) (lf 828753600028393480) (lf 1269899)) (node (lf 3288702989) (lf 139647305891946) (lf 1071967769371410506) (lf 3288702989)) (node (lf 12175328519692063694858) (lf 8412580087702768582708) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 2056411) (lf 1026940568922259546) (lf 2056411) (lf 2056411))) (node (node (lf 954846693886673028) (lf 98965375418420) (lf 828752500785184780) (lf 954846693886673028)) (node (lf 12282388627) (lf 1026904284635660312) (lf 12282388627) (lf 12282388627)) (node (lf 8120967255) (lf 100062672257078) (lf 8120967255) (lf 8120967255)) (node (lf 3162391) (lf 1103486371706159116) (lf 3162391) (lf 3162391))) (node (node (lf 18143888236565) (lf 954868683447631936) (lf 720658410730946582) (lf 18143888236565)) (node (lf 1414164371814629418) (lf 963875879145439260) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 15369789603) (lf 1026922976736215098) (lf 15369789603) (lf 15369789603)) (node (lf 3522881) (lf 138001058660388) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 774702708119928856) (lf 6272523563778688778248) (lf 1335443)) (node (lf 12282355879) (lf 119856096346202) (lf 7453376409769309945894) (lf 12282355879)) (node (lf 13624713411) (lf 954857685445673004) (lf 13624713411) (lf 13624713411)) (node (lf 2007267) (lf 139646433312840) (lf 2007267) (lf 2007267))) (node (node (lf 253963) (lf 810742494416699403) (lf 855785093397463048) (lf 253963)) (node (lf 3288719399) (lf 7822194189957278826520) (lf 3288719399) (lf 3288719399)) (node (lf 6375989319) (lf 8412670159695316156468) (lf 6375989319) (lf 6375989319)) (node (lf 1720444884563509310) (lf 139646433312864) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 118209782145171) (lf 837769595577647158) (lf 101164465848332) (lf 118209782145171)) (node (lf 9002857885867424759956) (lf 9371909843336049639448) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 12691900401952093700120) (lf 9371927874227233570870) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3522845) (lf 1103489670777962516) (lf 3522845) (lf 3522845))) (node (node (lf 4228112407) (lf 1116998270033264704) (lf 6493974574551758274586) (lf 4228112407)) (node (lf 12953559227) (lf 116554675683356) (lf 12953559227) (lf 12953559227)) (node (lf 57731273482279) (lf 7896161332227578953792) (lf 57731273482279) (lf 57731273482279)) (node (lf 3293515) (lf 134701315325990) (lf 3293515) (lf 3293515)))) (node (node (node (lf 10000343173) (lf 83569326358539) (lf 6272568599774962565128) (lf 10000343173)) (node (lf 828759099600830600) (lf 125353654517856) (lf 909820590197129258) (lf 828759099600830600)) (node (lf 15369674949) (lf 9371927868729675431980) (lf 15369674949) (lf 15369674949)) (node (lf 2007253) (lf 1144030862041153620) (lf 2007253) (lf 2007253))) (node (node (lf 1204243) (lf 94567328907308) (lf 891787499989942280) (lf 1204243)) (node (lf 12819226791) (lf 9150395792063801491480) (lf 12819226791) (lf 12819226791)) (node (lf 1744981) (lf 1026919677798645812) (lf 1744981) (lf 1744981)) (node (lf 3195139) (lf 1103472077786349576) (lf 3195139) (lf 3195139))) (node (node (lf 88520954929301) (lf 1116992772206690358) (lf 6493947549655459119124) (lf 88520954929301)) (node (lf 105015642841239) (lf 1116976278525526040) (lf 105015642841239) (lf 105015642841239)) (node (lf 9224371956933029609626) (lf 8412580091001303466042) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3244331) (lf 1103490770423824406) (lf 3244331) (lf 3244331))) (node (node (lf 1573025) (lf 7114129415) (lf 999900282681540634) (lf 1573025)) (node (lf 96111964126363120197550110) (lf 7114326044) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846502) (lf 9150566950839874437184) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277151) (lf 1130512369932877872) (lf 3277151) (lf 3277151)))) (node (node (node (lf 1368199) (lf 98959536390155) (lf 8191047997842755108872) (lf 1368199)) (node (lf 102815948431523) (lf 125353654567012) (lf 111063023288394) (lf 102815948431523)) (node (lf 1035945575395639430) (lf 7822239241346715402292) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712130743) (lf 1117010363385905238) (lf 16712130743) (lf 16712130743))) (node (node (lf 29139004465171) (lf 837768490630152203) (lf 8191020978444014092300) (lf 29139004465171)) (node (lf 12953460909) (lf 837753100017549336) (lf 12953460909) (lf 12953460909)) (node (lf 52232641372183) (lf 837769592691966006) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326217) (lf 1130514566271811592) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 1026922978950807610) (lf 6494019607249497178132) (lf 32437673631771)) (node (lf 12416639129) (lf 1116991671687872540) (lf 12416639129) (lf 12416639129)) (node (lf 105785658228184424664121374) (lf 9150539925943575281722) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424567) (lf 1130525562596212762) (lf 3424567) (lf 3424567))) (node (node (lf 8338730055520019054755) (lf 1026937272333533268) (lf 8191246169420499304480) (lf 8338730055520019054755)) (node (lf 1144019871287656622) (lf 7084369473998944649260) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 61030076604459) (lf 981901273039798344) (lf 61030076604459) (lf 61030076604459)) (node (lf 3285391) (lf 1130512370872401982) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 138002266128458) (lf 1106053)) (node (lf 125906229502117) (lf 1035945568885194763) (lf 8781442903887011250214) (lf 125906229502117)) (node (lf 7121298999747529801888) (lf 9150449846254446313516) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1958065) (lf 126450683084872) (lf 1958065) (lf 1958065))) (node (node (lf 24740152582149) (lf 125351036682251) (lf 8191102041038283653128) (lf 24740152582149)) (node (lf 97318390292621) (lf 810731499300290584) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663173) (lf 9371810779537410097204) (lf 1663173) (lf 1663173)) (node (lf 2056381) (lf 9371981937213971415130) (lf 2056381) (lf 2056381))) (node (node (lf 954862087250813060) (lf 1035926877187244043) (lf 7010510422517748121612) (lf 954862087250813060)) (node (lf 1482805) (lf 7896161310237346398232) (lf 1482805) (lf 1482805)) (node (lf 8120885273) (lf 8412670160794827784246) (lf 8120885273) (lf 8120885273)) (node (lf 3293463) (lf 1130514566540247052) (lf 3293463) (lf 3293463))) (node (node (lf 10477894764999764770828) (lf 981890277923356683) (lf 8191102048734865047574) (lf 10477894764999764770828)) (node (lf 105016045559987) (lf 1035933474257109020) (lf 105016045559987) (lf 105016045559987)) (node (lf 1876069) (lf 9371981919621785370682) (lf 1876069) (lf 1876069)) (node (lf 3227973) (lf 134701181108260) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 837753097467133963) (lf 7305541231908302716936) (lf 1089541)) (node (lf 127005875298467) (lf 1035947767908483083) (lf 828759099868315690) (lf 127005875298467)) (node (lf 14161600707) (lf 9150539918246993887276) (lf 14161600707) (lf 14161600707)) (node (lf 2023651) (lf 8486466160781729382484) (lf 2023651) (lf 2023651))) (node (node (lf 647199) (lf 837764092583575559) (lf 999900281473581064) (lf 647199)) (node (lf 4228243499) (lf 8486276976612030644248) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 8043744285419708792884) (lf 6107603027) (lf 6107603027)) (node (lf 9445881521099734106302) (lf 1117018059967381604) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 963870385950048390) (lf 954863185889493046) (lf 7453376395475658784780) (lf 963870385950048390)) (node (lf 1499191) (lf 1026904284635856920) (lf 1499191) (lf 1499191)) (node (lf 1558297154224275530) (lf 1116992771199860790) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3277089) (lf 1130525562193559572) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732825) (lf 116557292929096) (lf 720660609754202138) (lf 35736342732825)) (node (lf 12953559213) (lf 1144030862041055260) (lf 12953559213) (lf 12953559213)) (node (lf 61029808136231) (lf 954868681233039424) (lf 61029808136231) (lf 61029808136231)) (node (lf 3178841) (lf 138001058709546) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11074117765) (lf 1035911486507892760) (lf 7453160220494521352200) (lf 11074117765)) (node (lf 101166882275464) (lf 7114326027) (lf 1071957878195994672) (lf 101166882275464)) (node (lf 1026937276495052932) (lf 1116987273641721900) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121147495) (lf 9371972926716181774420) (lf 8121147495) (lf 8121147495))) (node (node (lf 1812127763) (lf 1035922481624170540) (lf 5534689831825006821388) (lf 1812127763)) (node (lf 1450033) (lf 819738699897421848) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1144013269855109172) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260675) (lf 1103475376321282056) (lf 3260675) (lf 3260675))) (node (node (lf 101715631349911) (lf 1144014370239397942) (lf 7453178241490100633620) (lf 101715631349911)) (node (lf 9076653869361651925158) (lf 981879282806915100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810651) (lf 963872580610621498) (lf 1810651) (lf 1810651)) (node (lf 3211569) (lf 134700241584150) (lf 3211569) (lf 3211569))) (node (node (lf 2885984291) (lf 136348770959432) (lf 7305793443383040573466) (lf 2885984291)) (node (lf 106115691405487) (lf 125351439925276) (lf 106115691405487) (lf 106115691405487)) (node (lf 9076870067985174806694) (lf 105560230592576) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490145) (lf 138000521297968) (lf 3490145) (lf 3490145)))) (node (node (node (lf 79791760533807327459983364) (lf 102258473926667) (lf 8191075019440519381000) (lf 79791760533807327459983364)) (node (lf 837765199746654346) (lf 126450951569419) (lf 882809987549134910) (lf 837765199746654346)) (node (lf 7047028807) (lf 819754095341912116) (lf 7047028807) (lf 7047028807)) (node (lf 16577781975) (lf 9150611998930776129622) (lf 16577781975) (lf 16577781975))) (node (node (lf 29139004465157) (lf 864790093830291508) (lf 7305586270103599759372) (lf 29139004465157)) (node (lf 1466419) (lf 7822284261949826400280) (lf 1466419) (lf 1466419)) (node (lf 122609976533143) (lf 9371783759039157452854) (lf 122609976533143) (lf 122609976533143)) (node (lf 3260685) (lf 1103512759717183496) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 102261695397895) (lf 855765300040679444) (lf 50031738740763)) (node (lf 106115288703129) (lf 100062001020956) (lf 106115288703129) (lf 106115288703129)) (node (lf 14967062742) (lf 963872581952913466) (lf 14967062742) (lf 14967062742)) (node (lf 3473723) (lf 1130496975696117792) (lf 3473723) (lf 3473723))) (node (node (lf 55528894341157) (lf 116555346771979) (lf 828753601907441700) (lf 55528894341157)) (node (lf 175926223028272) (lf 819749697295401004) (lf 175926223028272) (lf 175926223028272)) (node (lf 876589) (lf 116555346772040) (lf 876589) (lf 876589)) (node (lf 3359091) (lf 138001460822078) (lf 3359091) (lf 3359091)))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 1130525565414785092) (lf 155653)) (node (lf 12148056227) (lf 1144030862645379156) (lf 828759099465662500) (lf 12148056227)) (node (lf 106115691421857) (lf 8412553061706957799468) (lf 106115691421857) (lf 106115691421857)) (node (lf 69826438324271) (lf 1026938369496236104) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 83572078723204) (lf 9328721948) (lf 828752500516749320) (lf 83572078723204)) (node (lf 26941055131661) (lf 1144040758250029158) (lf 891820485338775620) (lf 26941055131661)) (node (lf 57729259970569) (lf 837768493851426868) (lf 57729259970569) (lf 57729259970569)) (node (lf 206716307161192) (lf 1144031961552863318) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 117108257235091) (lf 963869285364187188) (lf 7305604284502109274124) (lf 117108257235091)) (node (lf 3959840803) (lf 8486367048604578218008) (lf 3959840803) (lf 3959840803)) (node (lf 1108007568553853078) (lf 864791191127326774) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260687) (lf 1130488178260787212) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 1116994970222805003) (lf 7453178242589612261398) (lf 85232590957989897410068490)) (node (lf 12953526425) (lf 981886979388424220) (lf 12953526425) (lf 12953526425)) (node (lf 6510338081) (lf 981886980462428218) (lf 6510338081) (lf 6510338081)) (node (lf 3244351) (lf 1130525562998865952) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1138823) (lf 9328361479) (lf 138004682096744) (lf 1138823)) (node (lf 10846928735012479320070) (lf 1117010363385823243) (lf 999900283486847014) (lf 10846928735012479320070)) (node (lf 9445602263833815416992) (lf 94564443029548) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 974899) (lf 125351439925320) (lf 974899) (lf 974899))) (node (node (lf 9887652997286160605194) (lf 7113768971) (lf 7305676339897124077576) (lf 9887652997286160605194)) (node (lf 846773498580123812) (lf 83569326391320) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1810629) (lf 1026919677798449204) (lf 1810629) (lf 1810629)) (node (lf 2007229) (lf 125351439925344) (lf 2007229) (lf 2007229))) (node (node (lf 84023517438318590189256710) (lf 1116991671687872523) (lf 828759097855049740) (lf 84023517438318590189256710)) (node (lf 169328347742228) (lf 9150539907251877609496) (lf 169328347742228) (lf 169328347742228)) (node (lf 5704851481) (lf 8043744286519220420662) (lf 5704851481) (lf 5704851481)) (node (lf 3277083) (lf 1103472078591655956) (lf 3277083) (lf 3277083))) (node (node (lf 2214846491) (lf 1026926277485690944) (lf 8191210135125922136086) (lf 2214846491)) (node (lf 105015911211163) (lf 117653516124188) (lf 105015911211163) (lf 105015911211163)) (node (lf 6778560549) (lf 963875879145504832) (lf 6778560549) (lf 6778560549)) (node (lf 3260743) (lf 138001058676774) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1409392645) (lf 83571943997464) (lf 6124985639985762959368) (lf 1409392645)) (node (lf 12416589991) (lf 1117012562409111563) (lf 101166479114282) (lf 12416589991)) (node (lf 55531042054213) (lf 9150548925446248644652) (lf 55531042054213) (lf 55531042054213)) (node (lf 2056371) (lf 981901274113589332) (lf 2056371) (lf 2056371))) (node (node (lf 11678072966) (lf 94567060275244) (lf 8191210127429340741640) (lf 11678072966)) (node (lf 11879702699) (lf 810731500642664472) (lf 11879702699) (lf 11879702699)) (node (lf 14295916739) (lf 9150548929844295155764) (lf 14295916739) (lf 14295916739)) (node (lf 2105599) (lf 1103458883646619656) (lf 2105599) (lf 2105599))) (node (node (lf 18143619768329) (lf 100064887046198) (lf 5903633724897170210836) (lf 18143619768329)) (node (lf 11437512784544503578646) (lf 8486529178191163850776) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610379350171) (lf 1035927976967716918) (lf 122610379350171) (lf 122610379350171)) (node (lf 3211559) (lf 1130491477466808342) (lf 3211559) (lf 3211559))) (node (node (lf 53330676293657) (lf 9060483144) (lf 7453232287984164061210) (lf 53330676293657)) (node (lf 35738356244527) (lf 1117010363385823260) (lf 35738356244527) (lf 35738356244527)) (node (lf 131407143526567) (lf 8412679173491640680512) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 1130514568553513002) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1105927) (lf 1116976279800709144) (lf 6125012661583527231496) (lf 1105927)) (node (lf 32438747488291) (lf 139647037456480) (lf 104465953521726) (lf 32438747488291)) (node (lf 98531217821732469624815622) (lf 9371972904725949218860) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8523800631) (lf 9372062998708729348180) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403111059) (lf 1116987274916986924) (lf 6272559594774731063308) (lf 10403111059)) (node (lf 1369129474381430800) (lf 8412535036313332006936) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 9003002017000365523092) (lf 1035926877456089140) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3514795) (lf 138001058430984) (lf 3514795) (lf 3514795))) (node (node (lf 101715631349897) (lf 954865381221548043) (lf 7305631310497920057364) (lf 101715631349897)) (node (lf 106115288719541) (lf 837768490630152220) (lf 106115288719541) (lf 106115288719541)) (node (lf 69825498701915) (lf 102261695512634) (lf 69825498701915) (lf 69825498701915)) (node (lf 3391797) (lf 1130496975293464602) (lf 3391797) (lf 3391797))) (node (node (lf 12013838499) (lf 963886877818667092) (lf 909828290536620064) (lf 12013838499)) (node (lf 105015911309487) (lf 1144050653250650140) (lf 105015911309487) (lf 105015911309487)) (node (lf 1621353597059760200) (lf 9150611986836148224064) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3457383) (lf 138002266783818) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 155659) (lf 3473785) (lf 1130514570432561222) (lf 155659)) (node (lf 12148121765) (lf 981902375839809622) (lf 855774096133701668) (lf 12148121765)) (node (lf 106115691323553) (lf 7822284272944942678060) (lf 106115691323553) (lf 106115691323553)) (node (lf 13503584176538181550126) (lf 1144031961552699464) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 352267) (lf 117656804573212) (lf 8191093033839028895752) (lf 352267)) (node (lf 3020251149) (lf 136348770959466) (lf 8781560015069509140550) (lf 3020251149)) (node (lf 58829979607107) (lf 7896071253637961613364) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905708437688) (lf 1117012562409160794) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 117110136316053) (lf 981883684142137396) (lf 7010483400919983849484) (lf 117110136316053)) (node (lf 12148170899) (lf 963853888912949272) (lf 12148170899) (lf 12148170899)) (node (lf 8120885333) (lf 981884780365283382) (lf 8120885333) (lf 8120885333)) (node (lf 3195157) (lf 1130494775330652172) (lf 3195157) (lf 3195157))) (node (node (lf 119859250946186) (lf 1144016569262653498) (lf 828750302432985110) (lf 119859250946186)) (node (lf 9150449853405433594008) (lf 1116994970222805020) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 7181492323) (lf 102261695709242) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 1130496975964553252) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1204363) (lf 83564762955787) (lf 5903588682303826657288) (lf 1204363)) (node (lf 88859811120685952352403462) (lf 1144031962425442390) (lf 7453340380972290916390) (lf 88859811120685952352403462)) (node (lf 5033746499) (lf 1116987273641525292) (lf 5033746499) (lf 5033746499)) (node (lf 1666396739890462770) (lf 1117019159478976584) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 253969) (lf 136348770959388) (lf 7010555456314998652936) (lf 253969)) (node (lf 846773498580074636) (lf 1116976278524887064) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5302214727) (lf 7896161325630509187124) (lf 5302214727) (lf 5302214727)) (node (lf 69826438225983) (lf 1117019159478976608) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 100615582834835) (lf 1144013270727770164) (lf 855785093665898508) (lf 100615582834835)) (node (lf 101716973625493) (lf 8486466127796380549144) (lf 101716973625493) (lf 101716973625493)) (node (lf 8120967193) (lf 8412697182392592056374) (lf 8120967193) (lf 8120967193)) (node (lf 3440925) (lf 134702523645972) (lf 3440925) (lf 3440925))) (node (node (lf 2080595991) (lf 105562445267008) (lf 999881587628425238) (lf 2080595991)) (node (lf 9224227824150619963546) (lf 7114129436) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1099004218327990436) (lf 105560230395968) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3195211) (lf 1130512369261789222) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630683653) (lf 963853892201398296) (lf 666607518621007880) (lf 4630683653)) (node (lf 11879620745) (lf 1144034161448697946) (lf 855777394668585002) (lf 11879620745)) (node (lf 14295802051) (lf 8486484153190006341676) (lf 14295802051) (lf 14295802051)) (node (lf 9224480056518695862450) (lf 1035944469373648980) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 2214731785) (lf 981879285827190828) (lf 882780300735184904) (lf 2214731785)) (node (lf 11745452199) (lf 810731502253277208) (lf 11745452199) (lf 11745452199)) (node (lf 14430134419) (lf 981883681927544884) (lf 14430134419) (lf 14430134419)) (node (lf 2105537) (lf 1130485978969063432) (lf 2105537) (lf 2105537))) (node (node (lf 2214797333) (lf 1035927979182309430) (lf 5903651739295679725588) (lf 2214797333)) (node (lf 101717107859607) (lf 1035911484293300248) (lf 101717107859607) (lf 101717107859607)) (node (lf 120410684874907) (lf 864793387868880954) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326247) (lf 138001058545686) (lf 3326247) (lf 3326247))) (node (node (lf 12886220952) (lf 126452897726536) (lf 855785094605422618) (lf 12886220952)) (node (lf 34638576148527) (lf 1117012562409111580) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143297191) (lf 981890278326222912) (lf 131407143297191) (lf 131407143297191)) (node (lf 3539291) (lf 1130534359763107882) (lf 3539291) (lf 3539291)))) (node (node (node (lf 581639) (lf 94560953008139) (lf 7010456377123196321800) (lf 581639)) (node (lf 90068884478223274941366282) (lf 1035953267949748324) (lf 999907981276201030) (lf 90068884478223274941366282)) (node (lf 117661100425350) (lf 1144008871808679980) (lf 117661100425350) (lf 117661100425350)) (node (lf 17114800375) (lf 1026938369496318038) (lf 17114800375) (lf 17114800375))) (node (node (lf 14161240211) (lf 1144008872681259052) (lf 7231790286609372577804) (lf 14161240211)) (node (lf 12953460911) (lf 7084387477402337886232) (lf 12953460911) (lf 12953460911)) (node (lf 6376054807) (lf 9372062981116543303732) (lf 6376054807) (lf 6376054807)) (node (lf 3227913) (lf 1103490769484300296) (lf 3227913) (lf 3227913))) (node (node (lf 828750302635278472) (lf 981886982677020730) (lf 6493992585651732906004) (lf 828750302635278472)) (node (lf 12953526455) (lf 98962489376796) (lf 12953526455) (lf 12953526455)) (node (lf 69825364451407) (lf 954865382027067450) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522869) (lf 1130511268944838682) (lf 3522869) (lf 3522869))) (node (node (lf 15235080355) (lf 116557293027412) (lf 8191210140623480274976) (lf 15235080355)) (node (lf 864796144299327662) (lf 8412526040109193527340) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 7449960491) (lf 1144019866924957760) (lf 7449960491) (lf 7449960491)) (node (lf 3391851) (lf 138004682702958) (lf 3391851) (lf 3391851))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 1103512763877933126) (lf 548883)) (node (lf 15369412773) (lf 1026938369496236043) (lf 7305676356389798494246) (lf 15369412773)) (node (lf 106115288670369) (lf 8412580083304722071596) (lf 106115288670369) (lf 106115288670369)) (node (lf 140203773452463) (lf 1117012562409111624) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 1400971) (lf 6442680331) (lf 7010510420318724866056) (lf 1400971)) (node (lf 3020201997) (lf 1144050653854679160) (lf 3020201997) (lf 3020201997)) (node (lf 99740291233317385788735498) (lf 8486367063997741006900) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056379) (lf 9150612001129799385178) (lf 2056379) (lf 2056379))) (node (node (lf 954862087250813074) (lf 1026919680147488820) (lf 7010501415318493364236) (lf 954862087250813074)) (node (lf 12550824099) (lf 1035911484024619032) (lf 12550824099) (lf 12550824099)) (node (lf 6510272537) (lf 1116992771199664182) (lf 6510272537) (lf 6510272537)) (node (lf 3211543) (lf 1130507969470382092) (lf 3211543) (lf 3211543))) (node (node (lf 18143888236557) (lf 963875882433953856) (lf 828753600967917590) (lf 18143888236557)) (node (lf 1414164371814629402) (lf 981890277923356700) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15504007363) (lf 9150611983537613340730) (lf 15504007363) (lf 15504007363)) (node (lf 3547567) (lf 1130507971080994852) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 810731504870522904) (lf 6493884492663606050824) (lf 1597587)) (node (lf 15503581351) (lf 1026940568519524363) (lf 891803992664358950) (lf 15503581351)) (node (lf 14161584323) (lf 8412670155297269645356) (lf 14161584323) (lf 14161584323)) (node (lf 2007251) (lf 1144050653250650184) (lf 2007251) (lf 2007251))) (node (node (lf 385035) (lf 810742500255236140) (lf 882806691161735176) (lf 385035)) (node (lf 4228259887) (lf 7895981166252251250712) (lf 4228259887) (lf 4228259887)) (node (lf 7449731143) (lf 954862084163272756) (lf 7449731143) (lf 7449731143)) (node (lf 140204310257855) (lf 1144050653250650208) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 819738705199775878) (lf 864791188308672523) (lf 1071957875780075532) (lf 819738705199775878)) (node (lf 9002839869819446395028) (lf 981868288093667352) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1794139) (lf 1026920777310273590) (lf 1794139) (lf 1794139)) (node (lf 3178785) (lf 1103490770289606676) (lf 3178785) (lf 3178785))) (node (node (lf 6375596055) (lf 1144019866924613643) (lf 828750302701420570) (lf 6375596055)) (node (lf 12685107381) (lf 1026937269984591900) (lf 12685107381) (lf 12685107381)) (node (lf 61029942616135) (lf 8043735284817523802176) (lf 61029942616135) (lf 61029942616135)) (node (lf 3342667) (lf 1103512761730449446) (lf 3342667) (lf 3342667)))) (node (node (node (lf 11074084997) (lf 83572212629528) (lf 828744803935240200) (lf 11074084997)) (node (lf 101166882275492) (lf 126452897726560) (lf 891813893100847152) (lf 101166882275492)) (node (lf 14295801989) (lf 1026915279752134700) (lf 14295801989) (lf 14295801989)) (node (lf 2007221) (lf 8486529211176512684116) (lf 2007221) (lf 2007221))) (node (node (lf 1543675923) (lf 1026915282100977708) (lf 8781541966586139164680) (lf 1543675923)) (node (lf 16040452263) (lf 9371756720948718764056) (lf 16040452263) (lf 16040452263)) (node (lf 5704933397) (lf 1035926877187604532) (lf 5704933397) (lf 5704933397)) (node (lf 3219847) (lf 1130493675550572552) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 1116992771199516683) (lf 828747003763834900) (lf 84122774184073)) (node (lf 105015642742935) (lf 1143997876692402200) (lf 105015642742935) (lf 105015642742935)) (node (lf 9224362949183415074970) (lf 864793390150582330) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260715) (lf 1130512368188047382) (lf 3260715) (lf 3260715))) (node (node (lf 12886220952) (lf 9060565064) (lf 101165405372442) (lf 12886220952)) (node (lf 96114251527134608856825886) (lf 136347495694364) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1071983720075411622) (lf 9371927879724791709760) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3318163) (lf 1130514568956166192) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1630343) (lf 98965375057948) (lf 828750301493461000) (lf 1630343)) (node (lf 102816082649251) (lf 1117018061242564708) (lf 122058139566174) (lf 102816082649251)) (node (lf 4899528773) (lf 8043600170231632674868) (lf 4899528773) (lf 4899528773)) (node (lf 17114783975) (lf 1144031961552781398) (lf 17114783975) (lf 17114783975))) (node (node (lf 29139004497941) (lf 837768496066019380) (lf 666609717644263436) (lf 29139004497941)) (node (lf 1450157) (lf 837753100688637976) (lf 1450157) (lf 1450157)) (node (lf 122609976631495) (lf 8412553067204515938358) (lf 122609976631495) (lf 122609976631495)) (node (lf 3178765) (lf 1130525561388253192) (lf 3178765) (lf 3178765))) (node (node (lf 50029859676187) (lf 1035930177937129530) (lf 855785094202769428) (lf 50029859676187)) (node (lf 16711622839) (lf 1144013269854748700) (lf 16711622839) (lf 16711622839)) (node (lf 105785658228184424395685918) (lf 9371900854828492554298) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3359035) (lf 137999044902938) (lf 3359035) (lf 3359035))) (node (node (lf 1351717) (lf 1026937269984591883) (lf 891800694129475616) (lf 1351717)) (node (lf 1144019321196298414) (lf 819749695013699628) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 58830516477995) (lf 116554675683400) (lf 58830516477995) (lf 58830516477995)) (node (lf 3309935) (lf 1130514569895690302) (lf 3309935) (lf 3309935))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 1130534361910591562) (lf 1138821)) (node (lf 125905692565637) (lf 1035945571368353878) (lf 855785095410728998) (lf 125905692565637)) (node (lf 9445602264933595545776) (lf 9371810775139363586092) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 2105521) (lf 7114326088) (lf 2105521) (lf 2105521))) (node (node (lf 24740957921293) (lf 125353654517788) (lf 8781397851398063046664) (lf 24740957921293)) (node (lf 103915460059301) (lf 83567715778584) (lf 103915460059301) (lf 103915460059301)) (node (lf 1810635) (lf 954862082686779444) (lf 1810635) (lf 1810635)) (node (lf 2105589) (lf 1117012562409242714) (lf 2105589) (lf 2105589))) (node (node (lf 1237015) (lf 1035926879670681652) (lf 7305658327697637818380) (lf 1237015)) (node (lf 29140480991253) (lf 954846690329395224) (lf 29140480991253) (lf 29140480991253)) (node (lf 6510256201) (lf 8486457137089800208438) (lf 6510256201) (lf 6510256201)) (node (lf 3326231) (lf 1130525561656688652) (lf 3326231) (lf 3326231))) (node (node (lf 1279039888305635348) (lf 981890281211904064) (lf 855785094336987158) (lf 1279039888305635348)) (node (lf 105016045559979) (lf 105560230330396) (lf 105016045559979) (lf 105016045559979)) (node (lf 7047258211) (lf 1116994970223198266) (lf 7047258211) (lf 7047258211)) (node (lf 3260741) (lf 1130534359360454692) (lf 3260741) (lf 3260741)))) (node (node (node (lf 872488965) (lf 837753102903230488) (lf 7453115184498247565320) (lf 872488965)) (node (lf 8486322024707295297670) (lf 1035947770391609434) (lf 7010555475006696325162) (lf 8486322024707295297670)) (node (lf 15235342531) (lf 963864884700430380) (lf 15235342531) (lf 15235342531)) (node (lf 2023635) (lf 963886875604074580) (lf 2023635) (lf 2023635))) (node (node (lf 647215) (lf 837764092583575563) (lf 101164197412872) (lf 647215)) (node (lf 7449468971) (lf 9150359763266782461976) (lf 7449468971) (lf 7449468971)) (node (lf 6107619411) (lf 963869282746941492) (lf 6107619411) (lf 6107619411)) (node (lf 9445881521099733975230) (lf 1144039658134257764) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1253401) (lf 963870384875814966) (lf 891789699013197836) (lf 1253401)) (node (lf 30239992635415) (lf 1035911484024815640) (lf 30239992635415) (lf 30239992635415)) (node (lf 1558297154224275482) (lf 1144014369366736950) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3195173) (lf 134700107366420) (lf 3195173) (lf 3195173))) (node (node (lf 53328528777241) (lf 116557561364552) (lf 828752501724708890) (lf 53328528777241)) (node (lf 12685058221) (lf 981902372551442460) (lf 12685058221) (lf 12685058221)) (node (lf 108203214782563847118798918) (lf 9150539929242110165056) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277145) (lf 1130507971483648042) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13221601413) (lf 83569997447179) (lf 8191029983444245594120) (lf 13221601413)) (node (lf 101166882259080) (lf 9329000544) (lf 891809490222497840) (lf 101166882259080)) (node (lf 1630279) (lf 1144008871808598060) (lf 1630279) (lf 1630279)) (node (lf 8121147479) (lf 1035944469642133588) (lf 8121147479) (lf 8121147479))) (node (node (lf 10134659219) (lf 94567060553772) (lf 5682263784414951669772) (lf 10134659219)) (node (lf 35737416605713) (lf 7822239225953552613400) (lf 35737416605713) (lf 35737416605713)) (node (lf 121510330671253) (lf 8486529193584326639668) (lf 121510330671253) (lf 121510330671253)) (node (lf 3285391) (lf 1130496974085505032) (lf 3285391) (lf 3285391))) (node (node (lf 101715094462601) (lf 864793387331960843) (lf 8191048004439824875540) (lf 101715094462601)) (node (lf 9076653869361651925142) (lf 1026915279751708700) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810645) (lf 981886979388538938) (lf 1810645) (lf 1810645)) (node (lf 3244337) (lf 1130534358420930582) (lf 3244337) (lf 3244337))) (node (node (lf 2886000675) (lf 139647037456456) (lf 7453376403172240179226) (lf 2886000675)) (node (lf 140200686117051) (lf 1117018059967332380) (lf 140200686117051) (lf 140200686117051)) (node (lf 66527500755045) (lf 1116998268757999680) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 1130534360165761072) (lf 3514795) (lf 3514795)))) (node (node (node (lf 9740205138888510980100) (lf 102263909990428) (lf 720650714149552136) (lf 9740205138888510980100)) (node (lf 837764100167843978) (lf 126453166194790) (lf 8191246185913173721150) (lf 837764100167843978)) (node (lf 4899528713) (lf 9371765743541136310324) (lf 4899528713) (lf 4899528713)) (node (lf 16577781943) (lf 9371972927815693402198) (lf 16577781943) (lf 16577781943))) (node (node (lf 46732801187861) (lf 98965106786356) (lf 5903651734897633214476) (lf 46732801187861)) (node (lf 3691421747) (lf 7896071238244798824472) (lf 3691421747) (lf 3691421747)) (node (lf 1108007568553951430) (lf 864791188845625398) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3293453) (lf 1130534357481406472) (lf 3293453) (lf 3293453))) (node (node (lf 50031738707987) (lf 102263641948218) (lf 8191237155624174780436) (lf 50031738707987)) (node (lf 136902151184565) (lf 1026920777309929500) (lf 136902151184565) (lf 136902151184565)) (node (lf 139652943790294) (lf 9371909862027747311674) (lf 139652943790294) (lf 139652943790294)) (node (lf 3506491) (lf 1130500274231050272) (lf 3506491) (lf 3506491))) (node (node (lf 55528894275589) (lf 116557561544788) (lf 7010510435711887654948) (lf 55528894275589)) (node (lf 175926223028256) (lf 9371765739143089799212) (lf 175926223028256) (lf 175926223028256)) (node (lf 827437) (lf 1117009263874179144) (lf 827437) (lf 827437)) (node (lf 3391859) (lf 1130534361105285182) (lf 3391859) (lf 3391859)))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 134703328591940) (lf 286725)) (node (lf 15369281699) (lf 1144030862041055243) (lf 7010555471708161441828) (lf 15369281699)) (node (lf 106115691389105) (lf 837764095804915756) (lf 106115691389105) (lf 106115691389105)) (node (lf 69826438291535) (lf 1035945568885194824) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1138699) (lf 116557292929052) (lf 7010501413119470108680) (lf 1138699)) (node (lf 3288703019) (lf 1144040757645852683) (lf 8781541999571487998020) (lf 3288703019)) (node (lf 7047028745) (lf 9150422829054728552500) (lf 7047028745) (lf 7047028745)) (node (lf 140754200477940) (lf 1026940568519573594) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 117110136283283) (lf 963869282075574283) (lf 7453178237092054122508) (lf 117110136283283)) (node (lf 12282405043) (lf 9150449835259330035736) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 9150449851752004452406) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293455) (lf 1130491476795719692) (lf 3293455) (lf 3293455))) (node (node (lf 120409073868947) (lf 1116994971498381370) (lf 8191048005539336503318) (lf 120409073868947)) (node (lf 16711688377) (lf 102261024309276) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 9150566947541339553850) (lf 193520556818464) (lf 193520556818464)) (node (lf 3277119) (lf 134700912672800) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1204359) (lf 102263909990407) (lf 5460866824533992112136) (lf 1204359)) (node (lf 10847144907794593103878) (lf 1117010364661170262) (lf 101166210678822) (lf 10847144907794593103878)) (node (lf 1597507) (lf 1026915279751938092) (lf 1597507) (lf 1597507)) (node (lf 811091) (lf 1117018059967332424) (lf 811091) (lf 811091))) (node (node (lf 11610988677) (lf 9329000476) (lf 7453250292487068925960) (lf 11610988677)) (node (lf 792728653582860428) (lf 1026904284635299864) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1613965) (lf 1035926877187407924) (lf 1613965) (lf 1613965)) (node (lf 1810621) (lf 1117018059967332448) (lf 1810621) (lf 1810621))) (node (node (lf 84023517546404981246148614) (lf 1116991672963498036) (lf 7010555458514021908492) (lf 84023517546404981246148614)) (node (lf 103915996995733) (lf 8043744270026546003992) (lf 103915996995733) (lf 103915996995733)) (node (lf 8120868889) (lf 8412679167994082541622) (lf 8120868889) (lf 8120868889)) (node (lf 3293467) (lf 1103473178103300116) (lf 3293467) (lf 3293467))) (node (node (lf 2214846487) (lf 1035933474257109003) (lf 7305793441184017317910) (lf 2214846487)) (node (lf 102816351084699) (lf 6443040796) (lf 102816351084699) (lf 102816351084699)) (node (lf 125909316706469) (lf 105559559307328) (lf 125909316706469) (lf 125909316706469)) (node (lf 3293511) (lf 1130507971215212582) (lf 3293511) (lf 3293511)))) (node (node (node (lf 2483134469) (lf 83572212432920) (lf 828743704423596040) (lf 2483134469)) (node (lf 11879637129) (lf 1117012563684425818) (lf 1071957877793341482) (lf 11879637129)) (node (lf 11953868501719538221060) (lf 9371909854331165917228) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1859795) (lf 9150566961834990714964) (lf 1859795) (lf 1859795))) (node (node (lf 1140957193) (lf 94567328710700) (lf 8781505937789120135176) (lf 1140957193)) (node (lf 11879702695) (lf 7822230218754297856024) (lf 11879702695) (lf 11879702695)) (node (lf 14295916691) (lf 9371909858729212428340) (lf 14295916691) (lf 14295916691)) (node (lf 17249067201) (lf 1130480481410842632) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214797335) (lf 1026920777309929483) (lf 6272568606372032331796) (lf 2214797335)) (node (lf 101717107957911) (lf 1026904285038542872) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 1116992771199942710) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 1130494776001740822) (lf 3227943) (lf 3227943))) (node (node (lf 87045020344130017658339344) (lf 9328918600) (lf 828755800259641370) (lf 87045020344130017658339344)) (node (lf 69823350956091) (lf 119853210615836) (lf 69823350956091) (lf 69823350956091)) (node (lf 127008828350631) (lf 8486466149786613104704) (lf 127008828350631) (lf 127008828350631)) (node (lf 3440987) (lf 1130525563669954602) (lf 3440987) (lf 3440987)))) (node (node (node (lf 73735) (lf 1143997877296545816) (lf 6272586614173472079880) (lf 73735)) (node (lf 58827831894059) (lf 139646433230859) (lf 891820490707484740) (lf 58827831894059)) (node (lf 98531217821735768226848774) (lf 1035922479409578028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 7986798679) (lf 8412697199984778100822) (lf 7986798679) (lf 7986798679))) (node (node (lf 12013723795) (lf 1144008871808172039) (lf 6493920523659648335884) (lf 12013723795)) (node (lf 1369129474381414416) (lf 8486322012608304431128) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1098999269653250196) (lf 9371981916323250487348) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3383707) (lf 1103486371437723656) (lf 3383707) (lf 3383707))) (node (node (lf 720660063086346376) (lf 963872580610506763) (lf 7453205263087864905748) (lf 720660063086346376)) (node (lf 12416639157) (lf 98960878764060) (lf 12416639157) (lf 12416639157)) (node (lf 69825498701911) (lf 1116994970222919738) (lf 69825498701911) (lf 69825498701911)) (node (lf 3424565) (lf 1130500273828397082) (lf 3424565) (lf 3424565))) (node (node (lf 15235063971) (lf 981901276059746388) (lf 999900283084193824) (lf 15235063971)) (node (lf 140200551866551) (lf 810742495758942252) (lf 140200551866551) (lf 140200551866551)) (node (lf 1621361843598311496) (lf 9371972915721065496640) (lf 1621361843598311496) (lf 1621361843598311496)) (node (lf 3228009) (lf 138003608961118) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 286731) (lf 3506553) (lf 1130525565549002822) (lf 286731)) (node (lf 11611185285) (lf 117656804655190) (lf 891802893152731172) (lf 11611185285)) (node (lf 141300197744801) (lf 7896071249239915102252) (lf 141300197744801) (lf 141300197744801)) (node (lf 17114718439) (lf 119853210615880) (lf 17114718439) (lf 17114718439))) (node (node (lf 614411) (lf 117653515763723) (lf 6272640657369000624136) (lf 614411)) (node (lf 26941055082509) (lf 139647037456490) (lf 999907975907491910) (lf 26941055082509)) (node (lf 12175256455500754599946) (lf 8043645206227906461748) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140754200461496) (lf 1144034160576036954) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 117110136283269) (lf 98965106982964) (lf 7305631306099873546252) (lf 117110136283269)) (node (lf 12550856883) (lf 981868287690866712) (lf 12550856883) (lf 12550856883)) (node (lf 5839167513) (lf 100062001168438) (lf 5839167513) (lf 5839167513)) (node (lf 3227925) (lf 1130496974353940492) (lf 3227925) (lf 3227925))) (node (node (lf 981886983751221386) (lf 105562176553024) (lf 7305631311597431685142) (lf 981886983751221386)) (node (lf 1531963) (lf 105557948629020) (lf 1531963) (lf 1531963)) (node (lf 15504023779) (lf 1116994970223116346) (lf 15504023779) (lf 15504023779)) (node (lf 3440961) (lf 1130500274499485732) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 83572212072472) (lf 6051162634893771505672) (lf 1335435)) (node (lf 12282290339) (lf 119853210615815) (lf 8191210143922015158310) (lf 12282290339)) (node (lf 5570617411) (lf 1144008871808401452) (lf 5570617411) (lf 5570617411)) (node (lf 2023669) (lf 1144040757645852744) (lf 2023669) (lf 2023669))) (node (node (lf 385041) (lf 139646432673803) (lf 7305703361494888349704) (lf 385041)) (node (lf 1433647) (lf 1143997876691763224) (lf 1433647) (lf 1433647)) (node (lf 6375989323) (lf 8043735278220454035508) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884563640414) (lf 1144040757645852768) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 118207768879251) (lf 837769590141796359) (lf 891813890684928012) (lf 118207768879251)) (node (lf 103915996881045) (lf 963853890255241240) (lf 103915996881045) (lf 103915996881045)) (node (lf 8120770585) (lf 981884781439172662) (lf 8120770585) (lf 8120770585)) (node (lf 3473693) (lf 138001058529300) (lf 3473693) (lf 3473693))) (node (node (lf 4228112411) (lf 1116998269764829248) (lf 6051252716781923729434) (lf 4228112411)) (node (lf 9224218816401005428890) (lf 136347495497756) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134155788124324) (lf 1116998268757803072) (lf 134155788124324) (lf 134155788124324)) (node (lf 3244363) (lf 1130514568285077542) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 981868290979348504) (lf 5682272789415183171592) (lf 4630814725)) (node (lf 12416491657) (lf 125353386082400) (lf 891806191687614506) (lf 12416491657)) (node (lf 15369543875) (lf 981879283881033772) (lf 15369543875) (lf 15369543875)) (node (lf 2040053) (lf 116555346870356) (lf 2040053) (lf 2040053))) (node (node (lf 3288473609) (lf 981879286095626284) (lf 7453376393276635529224) (lf 3288473609)) (node (lf 12819226795) (lf 8412526029114077249560) (lf 12819226795) (lf 12819226795)) (node (lf 14698569923) (lf 9150566944242804670516) (lf 14698569923) (lf 14698569923)) (node (lf 3162371) (lf 1130488177992351752) (lf 3162371) (lf 3162371))) (node (node (lf 1677893641) (lf 100064618692662) (lf 6051225691885624573972) (lf 1677893641)) (node (lf 135802102669463) (lf 9150620972045170425880) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 8043645209526441345082) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3162411) (lf 1130507970141470742) (lf 3162411) (lf 3162411))) (node (node (lf 1319064) (lf 126450682888203) (lf 891813891624452122) (lf 1319064)) (node (lf 34638576148511) (lf 125351037239324) (lf 34638576148511) (lf 34638576148511)) (node (lf 135805189808295) (lf 8412697187890150195264) (lf 135805189808295) (lf 135805189808295)) (node (lf 3211615) (lf 138001058758704) (lf 3211615) (lf 3211615)))) (node (node (node (lf 1122439) (lf 94567328481308) (lf 7305604282303086018568) (lf 1122439)) (node (lf 90068884532267569981440010) (lf 125353386131556) (lf 108864000032838) (lf 90068884532267569981440010)) (node (lf 126457193447558) (lf 9372062976718496792620) (lf 126457193447558) (lf 126457193447558)) (node (lf 16712130791) (lf 1035945568885276758) (lf 16712130791) (lf 16712130791))) (node (node (lf 7748434236364146507923) (lf 819754091852234763) (lf 7305577262904345001996) (lf 7748434236364146507923)) (node (lf 1450159) (lf 837753098406936600) (lf 1450159) (lf 1450159)) (node (lf 5839052823) (lf 837769591081353270) (lf 5839052823) (lf 5839052823)) (node (lf 3260681) (lf 1130512367248523272) (lf 3260681) (lf 3260681))) (node (node (lf 828750302635262088) (lf 102263910301754) (lf 828753600833699860) (lf 828750302635262088)) (node (lf 106115288719513) (lf 1026919677798285340) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825364451359) (lf 8412670162993851039802) (lf 69825364451359) (lf 69825364451359)) (node (lf 3359031) (lf 1130512368456482842) (lf 3359031) (lf 3359031))) (node (node (lf 12013887651) (lf 116554675683339) (lf 7305793446681575456800) (lf 12013887651)) (node (lf 1144019871287689398) (lf 810742498040643628) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 7181459499) (lf 9372062987713613070400) (lf 7181459499) (lf 7181459499)) (node (lf 3441003) (lf 1103489673596534846) (lf 3441003) (lf 3441003))))) (node (node (node (node (lf 548899) (lf 3416479) (lf 1130534361642156102) (lf 548899)) (node (lf 15369281669) (lf 1026938372113596502) (lf 8781415882289246978086) (lf 15369281669)) (node (lf 141300197695649) (lf 8486367059599694495788) (lf 141300197695649) (lf 141300197695649)) (node (lf 139654017630382) (lf 1144034160575987784) (lf 139654017630382) (lf 139654017630382))) (node (node (lf 1663115) (lf 9328918556) (lf 7305658325498614562824) (lf 1663115)) (node (lf 97318390292645) (lf 1144050653250650123) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 864790091615698996) (lf 14698504387) (lf 14698504387)) (node (lf 2105595) (lf 9371972930014716657754) (lf 2105595) (lf 2105595))) (node (node (lf 7822230218758660702340) (lf 1026919677798285323) (lf 738667311682322444) (lf 7822230218758660702340)) (node (lf 12550824083) (lf 83569997840408) (lf 12550824083) (lf 12550824083)) (node (lf 8120885321) (lf 1144014369366540342) (lf 8120885321) (lf 8120885321)) (node (lf 3227927) (lf 1103490769752735756) (lf 3227927) (lf 3227927))) (node (node (lf 15944730714125) (lf 963875879145439243) (lf 7010510428015306260502) (lf 15944730714125)) (node (lf 1414164371814563866) (lf 105559559241756) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15504007331) (lf 9371972912422530613306) (lf 15504007331) (lf 15504007331)) (node (lf 3178821) (lf 1103490771363348516) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 810731505138958360) (lf 828739306377019400) (lf 1597603)) (node (lf 15503646887) (lf 1026940571136852058) (lf 909818391173873702) (lf 15503646887)) (node (lf 15235326147) (lf 8486457131592242069548) (lf 15235326147) (lf 15235326147)) (node (lf 2007219) (lf 963886874932985940) (lf 2007219) (lf 2007219))) (node (node (lf 647179) (lf 819749693805658123) (lf 891813890416492552) (lf 647179)) (node (lf 7449485359) (lf 8043555118842196099096) (lf 7449485359) (lf 7449485359)) (node (lf 7449862223) (lf 9150539922645040398388) (lf 7449862223) (lf 7449862223)) (node (lf 140203773386943) (lf 9150621013826612281444) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 963853893275631750) (lf 864791193341919286) (lf 855760901994168332) (lf 963853893275631750)) (node (lf 9002857884217955877012) (lf 9150566928849641881624) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 52232909905947) (lf 1035927976699232310) (lf 52232909905947) (lf 52232909905947)) (node (lf 3211553) (lf 1130512368053829652) (lf 3211553) (lf 3211553))) (node (node (lf 6375858207) (lf 1144019867797536832) (lf 7010483408616565243930) (lf 6375858207)) (node (lf 12685107373) (lf 116555346771996) (lf 12685107373) (lf 12685107373)) (node (lf 61029942616103) (lf 954868680561950784) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 1130534359494672422) (lf 3391829) (lf 3391829)))) (node (node (node (lf 13221568645) (lf 1026904287253135384) (lf 7010438362724686807048) (lf 13221568645)) (node (lf 96768164659336) (lf 126450683084811) (lf 999900284157935664) (lf 96768164659336)) (node (lf 15369543813) (lf 1035922479141093420) (lf 15369543813) (lf 15369543813)) (node (lf 2023543) (lf 1026937270387376212) (lf 2023543) (lf 2023543))) (node (node (lf 1812111379) (lf 1026915282369413164) (lf 8191264170624869285896) (lf 1812111379)) (node (lf 16040583343) (lf 6863008534118911098904) (lf 16040583343) (lf 16040583343)) (node (lf 5704818709) (lf 98963160825908) (lf 5704818709) (lf 5704818709)) (node (lf 3227907) (lf 1103473177297993736) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 1116992772475125814) (lf 7010456383720266088468) (lf 101715094462613)) (node (lf 135802505322647) (lf 9372062965723380514840) (lf 135802505322647) (lf 135802505322647)) (node (lf 9224371956382669815962) (lf 9150449853951027707962) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3309867) (lf 1130514567211335702) (lf 3309867) (lf 3309867))) (node (node (lf 1335331) (lf 9329000520) (lf 7305766421785276301338) (lf 1335331)) (node (lf 96114251522628260181950494) (lf 139646433230876) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108012517094375590) (lf 1026926274868412480) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408225) (lf 1130525564072607792) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1122313) (lf 100064618266652) (lf 7231844327605877866504) (lf 1122313)) (node (lf 6862972516324592599178) (lf 1144039658134208523) (lf 130854232637544) (lf 6862972516324592599178)) (node (lf 57729259987013) (lf 819754094670823476) (lf 57729259987013) (lf 57729259987013)) (node (lf 17114783959) (lf 8486529212276024311894) (lf 17114783959) (lf 17114783959))) (node (node (lf 46731190542357) (lf 864790093561856052) (lf 8781316788803793485836) (lf 46731190542357)) (node (lf 12953460909) (lf 9150422813661565763608) (lf 12953460909) (lf 12953460909)) (node (lf 118211661586583) (lf 837769593363054646) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 134699302060040) (lf 3195149) (lf 3195149))) (node (node (lf 32437539397651) (lf 1035930175722176523) (lf 7231979442191768993812) (lf 32437539397651)) (node (lf 136901614297241) (lf 100060390408220) (lf 136901614297241) (lf 136901614297241)) (node (lf 105785658223678075989245982) (lf 963872581281824826) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3391803) (lf 1130534358689366042) (lf 3391803) (lf 3391803))) (node (node (lf 55528894275619) (lf 1035944469373550603) (lf 909815092638990368) (lf 55528894275619)) (node (lf 1581121) (lf 8043600165833586163756) (lf 1581121) (lf 1581121)) (node (lf 13355938164155175485482) (lf 1026937269984591944) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342703) (lf 1130525565012131902) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 138003608305758) (lf 1204357)) (node (lf 125906229436549) (lf 117656804737110) (lf 882806693175001126) (lf 125906229436549)) (node (lf 9445602264933595545760) (lf 954857684640268332) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17181819056) (lf 136347495694408) (lf 17181819056) (lf 17181819056))) (node (node (lf 80999653353768227677749252) (lf 126450682527755) (lf 6494019600652427411464) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 954846689523630104) (lf 95119232770189) (lf 95119232770189)) (node (lf 1663117) (lf 963869282075738164) (lf 1663117) (lf 1663117)) (node (lf 2105565) (lf 1144034160576118874) (lf 2105565) (lf 2105565))) (node (node (lf 30238650343447) (lf 98965107064884) (lf 828755799320117260) (lf 30238650343447)) (node (lf 169328347856932) (lf 8412670144302153367576) (lf 169328347856932) (lf 169328347856932)) (node (lf 8120967253) (lf 954863183674900534) (lf 8120967253) (lf 8120967253)) (node (lf 3162395) (lf 134699570495500) (lf 3162395) (lf 3162395))) (node (node (lf 1279039888305635340) (lf 105559559241739) (lf 999900282413105174) (lf 1279039888305635340)) (node (lf 105016045559963) (lf 1116998268757737500) (lf 105016045559963) (lf 105016045559963)) (node (lf 6778806309) (lf 1144016568390074426) (lf 6778806309) (lf 6778806309)) (node (lf 3162439) (lf 1130496976098770982) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409359877) (lf 864774700399067160) (lf 8190984947447971807240) (lf 1409359877)) (node (lf 11879637157) (lf 119855827992666) (lf 792726999885283370) (lf 11879637157)) (node (lf 14161633475) (lf 8412679162496524402732) (lf 14161633475) (lf 14161633475)) (node (lf 2023603) (lf 9150548947436481200212) (lf 2023603) (lf 2023603))) (node (node (lf 81605370723245044590002182) (lf 837764098019508268) (lf 1071957875511640072) (lf 81605370723245044590002182)) (node (lf 4228243495) (lf 9371720692151699734552) (lf 4228243495) (lf 4228243495)) (node (lf 6107586627) (lf 8412679166894570913844) (lf 6107586627) (lf 6107586627)) (node (lf 9445881521099197104318) (lf 9372063007504822370404) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 18143619768341) (lf 981884783653765174) (lf 8781541968785162420236) (lf 18143619768341)) (node (lf 34638307581975) (lf 83569998037016) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224209946) (lf 1026920777712959542) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3227941) (lf 137998642249748) (lf 3227941) (lf 3227941))) (node (node (lf 35736342732817) (lf 117656804573256) (lf 7453223280784909303834) (lf 35736342732817)) (node (lf 864795044787683500) (lf 117654187327516) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 108203214782563847118798886) (lf 9371900858127027437632) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3293529) (lf 1130511270018580522) (lf 3293529) (lf 3293529)))) (node (node (node (lf 11074183301) (lf 83572212711448) (lf 675614717875765256) (lf 11074183301)) (node (lf 1400875) (lf 136348502524000) (lf 891817192172601406) (lf 1400875)) (node (lf 56630687899719) (lf 8486529189186280128556) (lf 56630687899719) (lf 56630687899719)) (node (lf 8121147447) (lf 9150621005030519259220) (lf 8121147447) (lf 8121147447))) (node (node (lf 10403094675) (lf 94565113888779) (lf 5903624713299868942348) (lf 10403094675)) (node (lf 11215908654132681342992) (lf 7896026202248525037592) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1098999269653364932) (lf 1026919678201331764) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3318163) (lf 1103478674856214536) (lf 3318163) (lf 3318163))) (node (node (lf 88520954912905) (lf 864793392365174842) (lf 6272613642368306118676) (lf 88520954912905)) (node (lf 9076626847213796245654) (lf 94565113888796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1826911) (lf 102261024423994) (lf 1826911) (lf 1826911)) (node (lf 3260721) (lf 1130491477735243802) (lf 3260721) (lf 3260721))) (node (node (lf 6644097059) (lf 139646433034251) (lf 828753601639006240) (lf 6644097059)) (node (lf 106115691372719) (lf 1144039658134208540) (lf 106115691372719) (lf 106115691372719)) (node (lf 57731273498697) (lf 1144019866924875840) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539297) (lf 138001461477438) (lf 3539297) (lf 3539297)))) (node (node (node (lf 9740205143286557491204) (lf 105557411463179) (lf 6125057697579801018376) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 1117019160485757030) (lf 891817186803892286) (lf 837765199679471754)) (node (lf 57729259986953) (lf 837768491569725492) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577650871) (lf 1035945569153761366) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980732527781374738436) (lf 954862086109429812) (lf 6272586616372495335436) (lf 83418980732527781374738436)) (node (lf 3959857203) (lf 8043645190834743672856) (lf 3959857203) (lf 3959857203)) (node (lf 999917328870719638) (lf 8043645207327418089526) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3162383) (lf 1103463281961631756) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 102261695397899) (lf 891794097059708948) (lf 85231410240267290920763402)) (node (lf 12416622745) (lf 100062672109596) (lf 12416622745) (lf 12416622745)) (node (lf 17047478490) (lf 981886979791339578) (lf 17047478490) (lf 17047478490)) (node (lf 3522875) (lf 138001058627616) (lf 3522875) (lf 3522875))) (node (node (lf 10773132750418740527108) (lf 1117009264881107028) (lf 828755800930730020) (lf 10773132750418740527108)) (node (lf 175926222913568) (lf 7084387488397454164012) (lf 175926222913568) (lf 175926222913568)) (node (lf 1957999) (lf 1144030862041055304) (lf 1957999) (lf 1957999)) (node (lf 3424627) (lf 1103490773510832196) (lf 3424627) (lf 3424627)))))) (node (node (node (node (node (lf 548869) (lf 3424633) (lf 138001863475268) (lf 548869)) (node (lf 125905692565667) (lf 1144030862913814612) (lf 792723701350400036) (lf 125905692565667)) (node (lf 106115691389089) (lf 9371783753541599313964) (lf 106115691389089) (lf 106115691389089)) (node (lf 13503516619794991923246) (lf 117654858416200) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 106507) (lf 116553869918219) (lf 7305649318299359805448) (lf 106507)) (node (lf 24741897609229) (lf 1144040758518464614) (lf 999906876395864132) (lf 24741897609229)) (node (lf 1663051) (lf 864790089333997620) (lf 1663051) (lf 1663051)) (node (lf 1153058410315284664) (lf 1035947767908532314) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 99516071190661) (lf 963869285632622644) (lf 6272613637970259607564) (lf 99516071190661)) (node (lf 12550840499) (lf 9371810764144247308312) (lf 12550840499) (lf 12550840499)) (node (lf 6510272597) (lf 954863182198407222) (lf 6510272597) (lf 6510272597)) (node (lf 3326223) (lf 1130493675819008012) (lf 3326223) (lf 3326223))) (node (node (lf 102264984453258) (lf 1144016568994218042) (lf 693636812966674454) (lf 102264984453258)) (node (lf 136902151184537) (lf 1026922976333217820) (lf 136902151184537) (lf 136902151184537)) (node (lf 1859683) (lf 9371927876426256826426) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 1130534359092019232) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335431) (lf 116557561364487) (lf 5534653800828964536328) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1144031962157006934) (lf 1071957877524906022) (lf 10847144912192639614982)) (node (lf 4765294659) (lf 1035922479140896812) (lf 4765294659) (lf 4765294659)) (node (lf 811059) (lf 1144039658134208584) (lf 811059) (lf 811059))) (node (node (lf 94567463469188) (lf 136348502523932) (lf 8191120055436793167880) (lf 94567463469188)) (node (lf 846773498580123788) (lf 1035911484024258584) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1810573) (lf 98963160629300) (lf 1810573) (lf 1810573)) (node (lf 1153058959936684220) (lf 1144039658134208608) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 84023517546408279848181766) (lf 1144013270459334708) (lf 7305703363693911605260) (lf 84023517546408279848181766)) (node (lf 103916265447589) (lf 963853889584152600) (lf 103916265447589) (lf 103916265447589)) (node (lf 8120967241) (lf 8486466144289054965814) (lf 8120967241) (lf 8120967241)) (node (lf 3375389) (lf 1103478675661520916) (lf 3375389) (lf 3375389))) (node (node (lf 4228128799) (lf 1035933476740448320) (lf 8191246163922941165590) (lf 4228128799)) (node (lf 9224227824150620029098) (lf 125351037042716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134155788370116) (lf 1026926274868215872) (lf 134155788370116) (lf 134155788370116)) (node (lf 3342663) (lf 1103489671985922086) (lf 3342663) (lf 3342663)))) (node (node (node (lf 4630618117) (lf 954846692946640920) (lf 7305577260705321746440) (lf 4630618117)) (node (lf 12416508041) (lf 1144034161180262490) (lf 7305766430581369323562) (lf 12416508041)) (node (lf 11953940559313576148996) (lf 981879283209945132) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1859763) (lf 9371927890719907987540) (lf 1859763) (lf 1859763))) (node (node (lf 2214731789) (lf 954857688331354156) (lf 7305793433487435923464) (lf 2214731789)) (node (lf 12819243183) (lf 7896017195049270280216) (lf 12819243183) (lf 12819243183)) (node (lf 14698602707) (lf 981883681256456244) (lf 14698602707) (lf 14698602707)) (node (lf 2105593) (lf 1103463281693196296) (lf 2105593) (lf 2105593))) (node (node (lf 1677910025) (lf 1026920779927552054) (lf 828744804740546580) (lf 1677910025)) (node (lf 105015777091751) (lf 9150611964845915668504) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 1144014369366818870) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 1130496975025029142) (lf 3260711) (lf 3260711))) (node (node (lf 87046200935750735069642768) (lf 125353386082376) (lf 765696606027989018) (lf 87046200935750735069642768)) (node (lf 35738356211759) (lf 1026940568519524380) (lf 35738356211759) (lf 35738356211759)) (node (lf 135805726941383) (lf 963875880487796800) (lf 135805726941383) (lf 135805726941383)) (node (lf 3473755) (lf 134701583761450) (lf 3473755) (lf 3473755)))) (node (node (node (lf 188423) (lf 1143997876691730443) (lf 6493947543058389352456) (lf 188423)) (node (lf 58827831861283) (lf 139647305891936) (lf 999906881764573252) (lf 58827831861283)) (node (lf 98531217821735768159698950) (lf 9150620983040286703660) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7986798647) (lf 981902373625217110) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 1144008872412823596) (lf 828743704692031500) (lf 14161207443)) (node (lf 11879702701) (lf 9150404799263056248856) (lf 11879702701) (lf 11879702701)) (node (lf 1761367) (lf 1116991671688314932) (lf 1761367) (lf 1761367)) (node (lf 3178761) (lf 1130507969201946632) (lf 3178761) (lf 3178761))) (node (node (lf 828750302635278484) (lf 981886982408585274) (lf 720657311219318804) (lf 828750302635278484)) (node (lf 101717107974297) (lf 954862082686615580) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825498701903) (lf 1144016568389795898) (lf 69825498701903) (lf 69825498701903)) (node (lf 3473717) (lf 138001058578458) (lf 3473717) (lf 3473717))) (node (node (lf 11476983971) (lf 981901276328181844) (lf 101165808025632) (lf 11476983971)) (node (lf 140200551866543) (lf 8043591158634331406380) (lf 140200551866543) (lf 140200551866543)) (node (lf 1621361843598295112) (lf 1035933474525855808) (lf 1621361843598295112) (lf 1621361843598295112)) (node (lf 3309929) (lf 16443179112) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 548875) (lf 3539321) (lf 134703462809670) (lf 548875)) (node (lf 15369347237) (lf 117654187327499) (lf 828755801064947750) (lf 15369347237)) (node (lf 106115557171361) (lf 8043645201829859950636) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911023) (lf 1026940568519524424) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155211) (lf 119852807454731) (lf 6494001586253917896712) (lf 1155211)) (node (lf 3288703013) (lf 139646433312779) (lf 1071965570348154950) (lf 3288703013)) (node (lf 12175328513094792527882) (lf 864790090944610356) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2089211) (lf 8486529214475047567450) (lf 2089211) (lf 2089211))) (node (node (lf 810731505810817156) (lf 98962489376779) (lf 7453205258689818394636) (lf 810731505810817156)) (node (lf 12282388643) (lf 83569326751768) (lf 12282388643) (lf 12282388643)) (node (lf 6510272585) (lf 1026920777310076982) (lf 6510272585) (lf 6510272585)) (node (lf 3277077) (lf 1130500272888872972) (lf 3277077) (lf 3277077))) (node (node (lf 981886983751221386) (lf 954868679756480523) (lf 8191075027137100775446) (lf 981886983751221386)) (node (lf 34638576050203) (lf 954868679756480540) (lf 34638576050203) (lf 34638576050203)) (node (lf 15369789635) (lf 1144016568389992506) (lf 15369789635) (lf 15369789635)) (node (lf 3506497) (lf 134702523777060) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 774702701744422923) (lf 6124949611188743929864) (lf 1597579)) (node (lf 15503515811) (lf 119853210615819) (lf 7305793449980110340134) (lf 15503515811)) (node (lf 13356277955) (lf 8043735273822407524396) (lf 13356277955) (lf 13356277955)) (node (lf 2056437) (lf 136347495776328) (lf 2056437) (lf 2056437))) (node (node (lf 647185) (lf 139647305891868) (lf 7453277314084833198088) (lf 647185)) (node (lf 3288719403) (lf 774702703623634968) (lf 3288719403) (lf 3288719403)) (node (lf 7449731147) (lf 954862083492184116) (lf 7449731147) (lf 7449731147)) (node (lf 1720444884563640382) (lf 136347495776352) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 118209782161559) (lf 837769590141796363) (lf 999900281742016524) (lf 118209782161559)) (node (lf 9002857885867424759972) (lf 9150548914451132366872) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 12691792315561036808216) (lf 9150566945342316298294) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3490077) (lf 1103486372243030036) (lf 3490077) (lf 3490077))) (node (node (lf 6375596059) (lf 1116998268757737483) (lf 6272613645666841002010) (lf 6375596059)) (node (lf 9224227823600260169882) (lf 981901273039798300) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1892455) (lf 1144019866924679232) (lf 1892455) (lf 1892455)) (node (lf 3260747) (lf 1130525563401519142) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9463472261) (lf 83571944194072) (lf 6124994647185017716744) (lf 9463472261)) (node (lf 12416589961) (lf 125351037239307) (lf 8781541985277836836906) (lf 12416589961)) (node (lf 125908377182403) (lf 9150566939844758159404) (lf 125908377182403) (lf 125908377182403)) (node (lf 2007269) (lf 1117009263874277460) (lf 2007269) (lf 2007269))) (node (node (lf 3288604689) (lf 94564442800139) (lf 8191246156226359771144) (lf 3288604689)) (node (lf 16040452267) (lf 810731502924365848) (lf 16040452267) (lf 16040452267)) (node (lf 14698569875) (lf 9371927873127721943092) (lf 14698569875) (lf 14698569875)) (node (lf 3187075) (lf 1130491476527284232) (lf 3187075) (lf 3187075))) (node (node (lf 2214797321) (lf 100064887128118) (lf 6272586620770541846548) (lf 2214797321)) (node (lf 105015642841255) (lf 9371981900930087698456) (lf 105015642841255) (lf 105015642841255)) (node (lf 9224371956933029675162) (lf 864793389479493690) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3195179) (lf 1103489670912180246) (lf 3195179) (lf 3195179))) (node (node (lf 12886220952) (lf 126453166161992) (lf 909828290133966874) (lf 12886220952)) (node (lf 69823216705591) (lf 126450683084828) (lf 69823216705591) (lf 69823216705591)) (node (lf 1108016365720846534) (lf 981890278997311552) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3244383) (lf 1130507971886301232) (lf 3244383) (lf 3244383)))) (node (node (node (lf 1237127) (lf 98965106622492) (lf 7453178234893030866952) (lf 1237127)) (node (lf 102816082665643) (lf 125351439925259) (lf 1071965575314260038) (lf 102816082665643)) (node (lf 126458200121478) (lf 7084369478396991160372) (lf 126458200121478) (lf 126458200121478)) (node (lf 16712130775) (lf 117654858498134) (lf 16712130775) (lf 16712130775))) (node (node (lf 1220629) (lf 819754097556504628) (lf 7453151215494289850380) (lf 1220629)) (node (lf 12953460911) (lf 8043618169236979400728) (lf 12953460911) (lf 12953460911)) (node (lf 47834326425623) (lf 8043618185729653817398) (lf 47834326425623) (lf 47834326425623)) (node (lf 3293449) (lf 1103492968507588616) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1026922976333217803) (lf 7010510426915794632724) (lf 1269787)) (node (lf 136902151184567) (lf 98963160465436) (lf 136902151184567) (lf 136902151184567)) (node (lf 105784551419033653416149022) (lf 954865382698156090) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3408183) (lf 1130514567479771162) (lf 3408183) (lf 3408183))) (node (node (lf 15235113123) (lf 116557561462868) (lf 882793494874718240) (lf 15235113123)) (node (lf 1144019871287689390) (lf 6863008545114027376684) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 7181262891) (lf 963886874261880904) (lf 7181262891) (lf 7181262891)) (node (lf 3457387) (lf 1130511271360757822) (lf 3457387) (lf 3457387))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 1130525565817438282) (lf 77978150488493595035746308)) (node (lf 99517413499013) (lf 1035945571099918422) (lf 828759099599880230) (lf 99517413499013)) (node (lf 141300197630113) (lf 864785693569187884) (lf 141300197630113) (lf 141300197630113)) (node (lf 2105583) (lf 125351037239368) (lf 2105583) (lf 2105583))) (node (node (lf 1155085) (lf 125353386082332) (lf 7453232278088559411208) (lf 1155085)) (node (lf 103915728511147) (lf 1144050654123114616) (lf 103915728511147) (lf 103915728511147)) (node (lf 119860392116362) (lf 9150449850652492824628) (lf 119860392116362) (lf 119860392116362)) (node (lf 2056413) (lf 1035947768177016922) (lf 2056413) (lf 2056413))) (node (node (lf 954862087049461892) (lf 1026919680415924276) (lf 828753600296828940) (lf 954862087049461892)) (node (lf 6863008549520194945170) (lf 1116976278525247512) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5839069209) (lf 954863183003811894) (lf 5839069209) (lf 5839069209)) (node (lf 3277079) (lf 1130512367516958732) (lf 3277079) (lf 3277079))) (node (node (lf 18143888187405) (lf 963875882702389312) (lf 7305658333195195957270) (lf 18143888187405)) (node (lf 1414162721943142426) (lf 1026926274868150300) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1035953273856082082) (lf 1035930175990972474) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195205) (lf 1130525563267301412) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 819738704393715736) (lf 7010393326728413020168) (lf 7158066364012550996100)) (node (lf 127005338427555) (lf 1035947770123173978) (lf 8781559997477323096102) (lf 127005338427555)) (node (lf 13624729795) (lf 954857686116761644) (lf 13624729795) (lf 13624729795)) (node (lf 2056439) (lf 8412679184486756958292) (lf 2056439) (lf 2056439))) (node (node (lf 385055) (lf 819749699509993516) (lf 909828288926007304) (lf 385055)) (node (lf 3154468903) (lf 8412490000317058220056) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 9371900851529957670964) (lf 1728595) (lf 1728595)) (node (lf 9445881521099734106334) (lf 9371981942711529554020) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 963870386017198214) (lf 100064618414134) (lf 7305793435686459179020) (lf 963870386017198214)) (node (lf 9002857885867424645268) (lf 9371927857734559154200) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 52232909840411) (lf 100062672453686) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244321) (lf 1103503964429336596) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 116553870278663) (lf 7305631313796454940698) (lf 1318945)) (node (lf 12953559221) (lf 1117009263874179100) (lf 12953559221) (lf 12953559221)) (node (lf 57731273252903) (lf 8412670166292385923136) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 1130500274902138922) (lf 3424597) (lf 3424597)))) (node (node (node (lf 10000375941) (lf 1035911484024225803) (lf 7305586267904576503816) (lf 10000375941)) (node (lf 101166211170440) (lf 9060565088) (lf 101166881767472) (lf 101166211170440)) (node (lf 125908377182341) (lf 94565114314796) (lf 125908377182341) (lf 125908377182341)) (node (lf 8523817079) (lf 9150611997831264501844) (lf 8523817079) (lf 8523817079))) (node (node (lf 5570207763) (lf 1035922479140667403) (lf 999873891047030792) (lf 5570207763)) (node (lf 8781505959783715651750) (lf 7084369463003828371480) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1531270608053633044) (lf 1116991671688233012) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3252619) (lf 1130494775062216712) (lf 3252619) (lf 3252619))) (node (node (lf 88520954929289) (lf 1144014369366392843) (lf 7305604288900155785236) (lf 88520954929289)) (node (lf 7010591510958326464662) (lf 94562832187420) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 954865381221662778) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 1130525562327777302) (lf 3178801) (lf 3178801))) (node (node (lf 2617548835) (lf 136348502523976) (lf 8191210137324945391642) (lf 2617548835)) (node (lf 106115691405495) (lf 1035953265466703900) (lf 106115691405495) (lf 106115691405495)) (node (lf 1108016365720617126) (lf 1035933474257371200) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3440993) (lf 134701986414640) (lf 3440993) (lf 3440993)))) (node (node (node (lf 9739988966106397196292) (lf 100064886702108) (lf 7305631303900850290696) (lf 9739988966106397196292)) (node (lf 783720904639398026) (lf 1144039659006836836) (lf 7305793463174249873470) (lf 783720904639398026)) (node (lf 40136939708425) (lf 8412535051706494795828) (lf 40136939708425) (lf 40136939708425)) (node (lf 17114783927) (lf 1026938369899003990) (lf 17114783927) (lf 17114783927))) (node (node (lf 46732801155093) (lf 864790088797028363) (lf 5682272791614206427148) (lf 46732801155093)) (node (lf 1581233) (lf 9371783742546483036184) (lf 1581233) (lf 1581233)) (node (lf 135804653068487) (lf 9150422830154240180278) (lf 135804653068487) (lf 135804653068487)) (node (lf 3244301) (lf 137997836943368) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 1035930178205564986) (lf 7305766418486741418004) (lf 50031738724379)) (node (lf 12953526453) (lf 981884780365135900) (lf 12953526453) (lf 12953526453)) (node (lf 140202699612375) (lf 8412679170193105797178) (lf 140202699612375) (lf 140202699612375)) (node (lf 3440955) (lf 1130494776672829472) (lf 3440955) (lf 3440955))) (node (node (lf 29140078338053) (lf 116557293109332) (lf 999887085186564128) (lf 29140078338053)) (node (lf 35738356162593) (lf 8412535047308448284716) (lf 35738356162593) (lf 35738356162593)) (node (lf 876645) (lf 1035944469373550664) (lf 876645) (lf 876645)) (node (lf 3482023) (lf 134702925938750) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1335429) (lf 3506559) (lf 1130534363252768862) (lf 1335429)) (node (lf 8412526040113556504708) (lf 117657073172566) (lf 891813892429758502) (lf 8412526040113556504708)) (node (lf 9445602264933595480224) (lf 963864884029227052) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 974947) (lf 139646433230920) (lf 974947) (lf 974947))) (node (node (lf 9887580933094851559428) (lf 126453166161948) (lf 828755799051681800) (lf 9887580933094851559428)) (node (lf 97318390243469) (lf 963853888912588824) (lf 97318390243469) (lf 97318390243469)) (node (lf 13624713357) (lf 981883680853655604) (lf 13624713357) (lf 13624713357)) (node (lf 2105533) (lf 9372063002007264231514) (lf 2105533) (lf 2105533))) (node (node (lf 47832447000599) (lf 98965375500340) (lf 7010528436916257636364) (lf 47832447000599)) (node (lf 169328347856916) (lf 8486457120597125791768) (lf 169328347856916) (lf 169328347856916)) (node (lf 6510256153) (lf 9150539923744552026166) (lf 6510256153) (lf 6510256153)) (node (lf 3195163) (lf 1130534357749841932) (lf 3195163) (lf 3195163))) (node (node (lf 1279038238836817932) (lf 105562445185088) (lf 101165136936982) (lf 1279038238836817932)) (node (lf 105015911276715) (lf 1144019866924613660) (lf 105015911276715) (lf 105015911276715)) (node (lf 7047258149) (lf 9372062984415078187066) (lf 7047258149) (lf 7047258149)) (node (lf 3211591) (lf 1130500274633703462) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483101701) (lf 864774695634010123) (lf 5682263782215928414216) (lf 2483101701)) (node (lf 12416508069) (lf 119853881704459) (lf 855785095679164458) (lf 12416508069)) (node (lf 15235375299) (lf 8486466138791496826924) (lf 15235375299) (lf 15235375299)) (node (lf 2056419) (lf 981901273442500692) (lf 2056419) (lf 2056419))) (node (node (lf 1433739) (lf 864785690750451723) (lf 7305766411889671651336) (lf 1433739)) (node (lf 7449468967) (lf 6862999526919656341528) (lf 7449468967) (lf 7449468967)) (node (lf 14430150867) (lf 8486466143189543338036) (lf 14430150867) (lf 14430150867)) (node (lf 9408965512754617893054) (lf 1117019159479009382) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 13745439023113) (lf 100064618610742) (lf 909804097522712588) (lf 13745439023113)) (node (lf 65424633159703) (lf 1116976278525444120) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558295504352788506) (lf 9150611981338590085174) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3309861) (lf 1130534358286712852) (lf 3309861) (lf 3309861))) (node (node (lf 53328528777233) (lf 119855827861576) (lf 828753601236353050) (lf 53328528777233)) (node (lf 1564735) (lf 1035945568885194780) (lf 1564735) (lf 1564735)) (node (lf 108203214755541699262988326) (lf 8043744292016778559552) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3342681) (lf 1103490771766001706) (lf 3342681) (lf 3342681)))) (node (node (node (lf 13221666949) (lf 1116976279532273688) (lf 8781325793804024987656) (lf 13221666949)) (node (lf 32438747504683) (lf 136347495694347) (lf 909831590682116158) (lf 32438747504683)) (node (lf 98530627489893313900199942) (lf 1026915280154820652) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 8523800679) (lf 1117009263874359380) (lf 8523800679) (lf 8523800679))) (node (node (lf 12013707411) (lf 94567328989228) (lf 6051198665889813790732) (lf 12013707411)) (node (lf 1369121227842879504) (lf 8043600154838469885976) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 1098999269653364884) (lf 9150611980239078457396) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3350935) (lf 1130500272620437512) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349909) (lf 102263910105146) (lf 828750302298767380) (lf 101715631349909)) (node (lf 9076653869361651826838) (lf 1116987273641295900) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332690034775) (lf 1026922976333332538) (lf 53332690034775) (lf 53332690034775)) (node (lf 3309873) (lf 1130493676758532122) (lf 3309873) (lf 3309873))) (node (node (lf 11208532131) (lf 139647305891912) (lf 855785095008075808) (lf 11208532131)) (node (lf 140200686117047) (lf 126450951569436) (lf 140200686117047) (lf 140200686117047)) (node (lf 66527500755017) (lf 8486529200181396406336) (lf 66527500755017) (lf 66527500755017)) (node (lf 3359079) (lf 134703329247300) (lf 3359079) (lf 3359079)))) (node (node (node (lf 9740205143287027277830) (lf 105562444922908) (lf 6272631650169745866760) (lf 9740205143287027277830)) (node (lf 1417261) (lf 1117019159478976523) (lf 8781650082664010203198) (lf 1417261)) (node (lf 7047028805) (lf 837768493180338228) (lf 7047028805) (lf 7047028805)) (node (lf 2039929) (lf 9371981935014948159574) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840614172431630340) (lf 954862082686615563) (lf 828747003226963980) (lf 83418980840614172431630340)) (node (lf 3557187619) (lf 864774697781821464) (lf 3557187619) (lf 3557187619)) (node (lf 1108007568553951382) (lf 864791190456238134) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3211535) (lf 1130484879725854732) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 102263910383674) (lf 5903651740395191353366) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1116992771199516700) (lf 16711622837) (lf 16711622837)) (node (lf 17047478486) (lf 8412697184591615311930) (lf 17047478486) (lf 17047478486)) (node (lf 3162431) (lf 1130507970812559392) (lf 3162431) (lf 3162431))) (node (node (lf 10773348923200854310916) (lf 1117009263874179083) (lf 7010528450110397169700) (lf 10773348923200854310916)) (node (lf 106115691421881) (lf 837764093523214380) (lf 106115691421881) (lf 106115691421881)) (node (lf 69826438324327) (lf 981902372551442504) (lf 69826438324327) (lf 69826438324327)) (node (lf 3539315) (lf 1130512371275055172) (lf 3539315) (lf 3539315)))))))
set_option maxRecDepth 524288 in
private def p37226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5c47f553618c8618dc037807106ba4d820b8d37d1f961a4c347936b272e3e1c0b88fdb080a0fb419c8349068e3d6c7da806703b60adc124824f04463e6c77d8741007e032c0a186cf0dce01da9cbc6930d1e101c1f74171a6fa3f2c0b882811f360a0c78f939580b24de604780a6a6d705c49be8fcb017e0b1c7ed828105063e6c78f935f80b2029a36dc6db027605240a18f3f1eb64d3e06d81328db7033c9af81c50e721b6c3ae82e2957b01a411187410d9e1b9c066935f157a050c0018076957b01a40a1812104462ad638b87f10e8d239e09080770e22239640886e69193204c38541718d261a3c46483ed269e1a3c348817111921a4c1f782d107da4de49be8fcb0c8618dc7ad835d27020dcc1b88c4f0a322ad2465c2f708452326464869102e2232c46680c291930fd49be8fcb0d221a4c0b88c01189a0994464937901164daa0b8d37926fa3f2c04586930d1e05c44728c0718d6099455e83f511ce4dae1638fdb26d64e4e7c3938f880e3faa55ec6930d1e0fb49a7869326fa3f2c0b8868f07de0b441f693790c8618dc7ad835d27020dcc1b88c6d0a322af2473d37d1f9605c44735389880a3faa473c68f11d6239c061537d8d264dee049937a82e31a44347934b01164df41fa817100de4de4349868f26ca4e241f9833906920d4c7da806903b60adc11187450dae1c0405e938f08163e1c0638f1f2723023c061538f80de1a6434a8fdb084603240668f1f1df64e36027938b82ae020a9c4d365017e0ab416882c726e23ed47ed8f7500d24dbc29b80c92712406a9bed37d02e14e2624e8f1ea7034e049adc0d101b24d6a0b8c171270f407c9c2c6910d1e15f29c1c095092d05c60b8853726ea3dd29c0c0670d261a3c1f683ef06720ab416881291f6a1c640ed8223269b1b743a441718ad215740b8934d0d22190431b901b25b614142fb8c408fd720543f5537f8e9202f436e8704a6fb1a4c347934f07d94dc6349869126e14dee1668278a6f34d7c7c393751eea06ac7ad8feb26ef1a4c3478349080e0fb29bac6930d22062e048818aa6bf1a4c34881a3034a3dd47ad935181224dc29a4c1db04452d669a78f5a82e31a4c348868f26a20fb41fa9349017e0ab416882c7059a3ed47ed8fcb00d2076c045935f01560b743ab86cf0e9a09a49b98f7502f205c45ac53738d261a440c5537181c6063a9afc3f50d221a3c2be901f26ca4dbc06480cd1e3e3bec9af80a6a6df0b7405e875726db204437e536b8d221a3c067936985ba1d5c36786fd017a4d949a55349a6a24d229b3c057014d4d9634884b1095a4d8e80a92db20354d86349868f01820fca9afc63f0c5e014c02a85aaa6bb18fc31b935ca6a31a5431f86370c5e4d442d38685204630ac23c901525424d7611a85d0a6b74d647ba5351a69e4d42559cab30a2a2aba9acc6930d224d4e048818ea6a34d44320863f0c6e18bc7ad85a7204617449a99357a54214029a9c6910d1e4d4c9aac4eb0b02407a9a9cc3f0bbe307a94dc65725354d461a38feaa69f0d247f5534d8d2231243478c6318a6158c9a5c57d203d4d26349868f07e54d1e349868f268b0b541f753198d2a1a3c1ee82f70c2a1872985c6c30c1a1ae20f5d30b0ee507a60f481eb0c951f0698c86e50ee61f049a1c3930c5214ea9a0c12f06b94cfe0bb819aa67b195c35852f7a5ee1dca99dc31f267320143b1c8150ec54cd632993348dc3201c370878d07f14cde16c83f8a66b0c1419853338d8e4cc633892f4a65f19c432686c906de1a22343c64d0d8e1a1a996c8170dca1d8418f532b8c9a1b1c34253298c520c7a993d2c1006d4c963728788a6471e3c1fd5321897214ea98fc6630d614c760e183faa6371b9498cc78907f54c5e1fd8343262b1e243b6c8190ed94c4e32683890d114c46326830707020cc2987c1c107f51d963b283fb0dc21e32986c817261720643b053098f1e1b8e37187d90b094c1e17d831ea60b1944183810b06614c0e08f8342a6031b2432683850d111ff63fe862a8f6f20243db52ff8f82206439352fd8f921f6c3bd52fb90321f0297cc7c125ef206440152f58c9a1a12979c6e10ee20d0a978c69307520eac1898276a5df1cac976c8090ec90bbe17780c2a5d700c40198596a5d307bc167827684eb0b3413a52e7859609da972c64f0b4d4b8e33183c906814b861d492cf012607841668276a5bf078414d8274a5bb13e427980eca5b7025421b8496a5b3194c1bb83b7065d4b5e06d810ea5ab0b7c969c74125a320443ab43ad8d260ed41d652cf8d260eb2966c4f90af11dfe408877ea5971a3c36283b90d4d11ae039846d0cf211aa964c06d02ba020a963c7a3258b1fc438b52c387660c1c19752c183c6079432544fd8cf213f495fc07308d94af6039846aa577055c0e552b98c72191427f468d8d921a32345c66d0d154ade2b18584a56b055c0e652b38a661a3c2be92a4a5630544957c0db02214ab660c83b51aa94aae326868ca55319343358688a54f1a3c3498d9c8a07140c31d84fca54b3bc429b8ef2a547194c10985aca54301cc217846c843b01b40414209843a082401b529f859e09e294ec1e704e94a6e34186af10064a6640c8816a52f03ac0c452958986131401b527f86020f041c8527ba4fe49ec2dc922ca527079c165823a9b83370428885151b4937066d185271b81) (ReplayFast.packedGroup 6 0x9ec13c803503c2079c15682c3059e125c7af8f611eca3dd47b7828d00d2088c04684af1e061d243e987b1091e10a42528f6a84bf097c9ba942f285a0f14a1a8f67284608fc1248ecd1ec23d9403280cd28734d24367c6cf0e8150de241804100f550d67af8f67286718bc31f85a92862340c69e81f9283950c61b58365192a07e46f0542d8c5e18fc3478d4728623d7ca198365285950ce34c862f0c8618fc347832f285950c67b3868f04920dac1b88f651bd60fdc0e98f5ca85f4dd413f862f0c7e1a3c19c83cf07822a346f5942f1ece08fc124837707063d847b28ce916a60cf41418f411e0604cc02c936700623c8410f80f70b4e1144730542f8c5e190c31f868f1ebe4b64a16cce903f216a475d542b85ee106aa14c1f90b5234f2a13c62f0c8618fc31b868f1a8e0d6c1b0823f0b5217ec75d542587260c0417e941ea847093c1268f6505023d7aa0fd41f28434dd47b4418d81ba0632a0fc68f0d26506c9ba83ef1ece50761b5837718f1506e16a9419858e4d52a0bc301079e0e4a40bc819102e4cf2385c70b10261ba2a0ac2fd07261dcc40c88030d054ff67b185f11edd4a969528ecca76b0b64347869326aa0b541f993fd276a0b649aa82d526c21a6432186370d1e1a54349835d07de108c12c825302ae014c04154138c7e18dc34794118baa1852a07c2af05623e729dac2d926334d5416a868f0d264d1c1f9823526314da60338fc51f824ed40d99368a80b12c42569404a8131a3c349834907e54ff69fe82d527f31a3c34993f8a7fb0b649aa53ef85fa4ff27a1d3ef1e82068c7a14f07a8123c1c786540d8d223f0c96d8fc08db7024c166869304f209f413f81d50db53c5e78b803b013d502e4008744a8130a341418f8a8dd7200437553e980d24fa2a03c691095e12cca02cfad25b63eaaa01c067017a4ea40945401817a4ffe37e86cf8d9e1d5c17153fd863a07ac1c953fb90321dca9fcc3ef06d60fca78bc69125b6127478b53f7819e033476753f58d261a3c1c1837107d94fce18e93f1a6721a0a9f5d3eb0de94fbe0d281ab1eb94fb63a793eba75e0b7a783c2811e0d4b2602892c8a7d300f403b533ba6761a0a9f3c6930d1e190c31b939706ba0fca9f2cfad0b72402a9f1c8130de94e3619c93488dcb1a447b08f6f0b724b6c7b646d78dca205c35846d3811a4e3403493bd1f8a1a4c34781af0da602f49b7870107ea1b5c1f68745067208a29c6c06f019e03340648f791db64e3478646d3a77a3f1429b81af011a01a413f86d3017a03340648edb27a63c32369c08d00d21bfc38086d30dae1eac3a28225002a12329f0c08b00d2076c9e193df84d61d0c9eec8130e9d4f6e0278082a74f4e9c3a253d980d24f0a5efc17717bd4f5e0d18193017a027c9eac6fd10221bca9e9c08f009e029a9c9c4af0966402a36fc7a7017a1b7c38346dd8e821d2436786dd0dce1e949c953d18e0202f29e7c0bd0dfa1c0436786d70dce1e849c9d39300f54f3605e84610e024f2e40087a0a7931d243e987a4a78f4e9416f53c5844a075413e53779f064ddc7f253c383b608929e0c42b09e2119a9dec6910d1e4ef29dfc03104f94ef627c85809fb316d47ec53bb9fa64b6c7e8537181224dc29dcc0bd0dfa1b3c3ab82dea76f4b6c80653b581a203649ac8f62a7673db496d8f6ea76301dc0018120a75f204c3ac53ad812a030a9d5c8010e294ea638a93a790021c029d2c6dd0ebd4e8e9d08f7103663d029d0c1ab035e3d5a9c9c00708c14e3e044808b1ec54d9e04793668e232044388538980ce00fc0658143270301dc9b6c0bd26da1b9a9b4c4f102514d6e3f88722a6ab1a5430e52d38d26079c13e4feb8d261a3c202834707d93cfe19c83f527411b3696982dc82e305c43668fdb058e1a4c34782f107dd1b3636681710d320b641518693059a4e240478abd84fa009c06146db856201a4349868f017a4dbc38083f50dae0fb43a2833904451b369c48171053e3f6c14e8fcb055e022c13f86930d1e4dd47ba86cd05a20fcc1f7835307ea3d6c120806703563bec0668f3e8d9b4dd47ba938902e20a747e586910d1e3fac3668f87080e4ddc7ad81ab2702139c9aa46cda71205c414f8fdb27463bec066829d1f963ed40ed80690db64dd47ba82af011609fc349868f157a0fb41fa82dd0eae1b3c252849d0d9a1d34804901b04d201042148175002d239647287409e7f1a4434793688db74e4c09d938926ea3dd49c7833927463bec0328171053e3f6c14e8fcb055e1b6c36787110e824d247da83531eb64d6c5acc1ab02411b6e9c9813b271e4e240b8829f1fb64e8c77d80cd00ca1b6c7c3829d1f960abc13f86930d1e190c31b86e70eae01dc5ac82dd007a0fd479f83ef02be4e76168835ca7271b6c7c381cb0db64e4a9c7c6db1f0e1a4c347938f07d92d66032813b02a201dc01e8f3e8db71b6c9d18efa8db74e240b8829d1f964e741688fb501820a7c7ed82af0d261a3c55e83ed07ea1b6a55ed38902e20a7c7ed829d1f96076c1578339157a2d629d1c24d1fd54e8616e92d304454e7e4088740a73b06dc9c48171053e1a6434a86930d1e0fcc1f7836b08454e6e409871ea71305c49cd82c70d261a3c1f7817127124e6e34c8693054e0aac04982cd03c209f23cec8110f394e6605e871f10261bfa9b5c6930d1e0b1c20583ee82e3)) (q (ReplayFast.packedGroup 6 0xb8a9d8c47708c1239e03293b10fa61d241118011000a239a9d8c0650dde1c649d85365896a4d929d3d3a70451513e348868f0d2634c41e28cee8f0b1fc43c2544d9f9e0cf47a4544ba7561c82a24c70504d21d563e98754a87b0784a1e479990021e62a23c2c31f391e9e3c387a6a88b023c349829904f11c963e98724a7ab4f5405e54438dfe02f2a20cfb7071e3f3aa1fc093263150f63498093052a09eaa1dc347083d50d603280c5013a01e4a19c6eb0ded50c606c8120a85f0e3c134542d8976157c29d54258abe3a9aa11c2c707dd4fe60458268a7c30f141fc53df858609f298cc69326314ed60d981b1267a0e4c9b9c81b0eeb20543ba536f80ca032c0d281c502424eac39b429f811e0a7c9af5325a6d63d9298dc8070f194c660f382cb04f92aa655480f301ee2ed2554cb2101f62aa2969c6570d054b4640d87c3902a1f0a3b9d31b0ee5201e40488069e431c1405e47b5a6e23d9a181c8150f69097e17e831e831b0634181825f26324dca4a6c2cf0c3918161fa86931299097e12f86931ed24b4c30283f5129b4c94a1192a68c0b063412f8f6925a625341818f6505661a6434a936f083618147b1938f27c20a8c7b0824d03b63b3413580cd16a71d3496882dc8c0b1a5434c830304be3da4969936f08360e0c1bb860501821a5c317868f0c820b2c1678f611eea4f7c6748b531a8e0cf47a0813301b64ed479053df8d221a3ca12536f8d264dba969c60506063d9412f8f69056606343218637067208c47b0835906d60d941b892d304ba0b3c7ba86910d1e4fe49ef94251bd54fe67ba86910d1e509495353df8d2e18bc3478641078a33a45a982fd072e1dcc40c8761063e03bc9dac0f709be3982969c0691ec64e3c0ed93df2691181612f8303031a4b4c3028f60a5a73da498c86990d1e1a5434992d327c24ed46028c6b078a305c1b5841aa76b1a649da53e19ed21a644a693b5854608fc7b3536fa64a354a4a6c68f0d2650b46024605831a0c0c98c825f0d321a54110860508360dac1c2838312994c6634c8093011e0a9c46f494da63225340615319a6320c0c7b2825f1ed20acc0c686990d1e1a4c1e7833d18d62a347608f41026600c413e8f6305464f841078f730bb63aea98cc3031eca097c7b482b3031a1a643498c0512f633d46cd833d1e8204cc018827d1ec60a8c9f0820f1ee6176c6c8460584be3da434986051eba4dbc9538d53079233d498c8f66a6df18147ae825f1ed2190c31b932506b24c661b881ca8c0b097c98c8f6100d20c0c7b28f6905660634348868f0d26069c1fb80cf1aa626a46e78deb05ba4dbc1e7875b0ad620047b88745277a08a4a0986051ee94c667b08f690c8618dc3498f4106c20cf49928cf484bf0c0c12f93b51ec9097ea0d86430c6e4dc412f93f926320d7296cc4051ecd0c0e17b818d06062bcea0d868f0d260fba181c2f315e63da4181868f18d60f1417b8c1695e70c0c32186370d1e4dc4579824306c24b6499282f1285b31ac1e78bf8a64b1a3c99283c1079e37aa992c68f1a8e0f1468152d98c7e18bc57982490b524dc4321863704860d847c98ff9264a4b642cf8d3ca5b30c0c16c830125b20e4a992c2f705e6305a96cc3f9264a1dca579d3710606190c31b868f06b62bcc1788c6b25b22fe2579c6430c6e0d6c181868f15e6340c6f592d9879e3f72579c6430c6e0d6c181868f1fba0f141e08d4686071a4c1798c04831b1a3c3498af3031a506c181418d95e60634953862f0c8618fc34993751ed23d9c1248f5f0b5236440fc8c8325b20d946a99423879233d2a0ec23d06b12bce9ba8f671eca06345798f69254e1a443479423283a3d7c1408f63059e3dd4a12c6ab0afa3dc2a0ec18d15e63d94349897f04fe08fc1268ecd019a50747b08f691eca0acc349897d12f24a9ca128f62a8470acc349818d12fa25fc4bc92a704fe09e47b1828128463d7c766823f019a3d84a12c1db0eb309b43a8874f1002204c3a2875927eb4d241e482e295e709fc349937d28364dd47b18f6727ea4e5ca04942315e63d747a081431d9906369ba818ca83f1a3c181c2f707dd06360c68f6685d719842b286b0831b0634a0d93f8831b0c0c0c694250ee620643c482eb1f9e507c1248f9307f250caa0fc18d1fb90bae181818d1ed209fc1758fbb284a1dcc40c87610502507ca14c2fd06390c0e9ba8302a84f3fcc2578ffa85d7024434982eaa83b078413d425f8d1e1a4c12f43038672063434786931ed2097ea0d83f2831b09fc34c868f0d2a1a4c1df825f031a0ce41e783c115222a346f593751ec609ec13c803103ce0b0c7b0841b067a0e0c0998f4085d709ec0189358831b097c1df94250ee620643b0827f0d32190c31b86950d260634a1383c506065074048937106b6340c20d82eb04f23ee2a0ec27f0d263d8ca1680932839509e12f83bf04fe1a3c3498a91284e4dc47b1942d283b075413d43038c5e18fc181836b06ca325418e81f30b5250c2181c62f0c7e340ca0e831d03e650a20c6c25f077e190c31b8303031950963218637284a0efc12f839706060c040c6c2fd285a4dc4a1383c5285e063411f941d06c2340a0c6d37101221a6431786910c8618dc349835b18f20634198542f8c8618dca17941d25b20d6c63c542f8d3218bc3218c951a060d94197542d84fe1a443498f630126) (q (ReplayFast.packedGroup 6 0x1a44236809526ca06bc04480650d2602f437e88110de61d344c38fff84fa00d424b4f9b807602824c3c6ab00464d9404481af077e519403280bd0e0a1f4c3f9948b1f3a16e4305474d812a02243498fcb04f209f413f81e11f36127401f80a11e3d11b629b846d202214dc4c38fc300461d324c3c02326ca02240d7846d055a019429b82c31fa6033405e86fd10221b9c05f931920360b347f986ab0eb216bc9f292a120020104240807a8eb302f438287d30fe6182a236c0230a6e406c9b281af01120194347869308da3f0c15d89871fe60fcc19c92a7017a1bfc380881310021d3c38a87451ffe1d62953c0cb019a51f47c049879f861a3c349838f0d56262c4c380c29fff3ffc9aa446d804614dc80d9365035e022423680cd018a3f4ca228f18a023506c7f94fff86a64daca4994311f011d6615d868f0d263eb47ff8ff307e60ce43ac4fff9f5a076c15d8089071e504c134446d80ca1a4c049931904fa3eb4013803503aa0afc9bf85af08da4f923acc06526911d36a30901a80470224032869100461d343ac809525b652a424b900d1f8a10c4801804108ee127478d80c529620ab416482d31faa3ebc14181db04d201ec37587508eb31d34011808900ca405c7ff82ad05920b4c16a82cf1faa3ebc7fa8fc5019a076c0d69011201a50242448759254d502603280bd26fe1bf42d7881125421b9c801943720394046255937f0b6e40727ffc74d202e008c04480750d1e1a4c30c8fd5294a40747e28fff035a4e847fa940907e60d4c12c4fff855e033434786150b5e01947ff900d0b963ebc0ed93c326fe1d1424488010ea209b27ffc0cd095651e23afc4051fc91d363af8537035e008c04486910e9a4b6c24c9499200e3ffc2419010a00f11f423b9006a96f03340628f0ea03314dc0d7808900ca526ca068fbd018a00ec25894b68e9b0b3c16982c9055a01947e18fd31f5a03340ed860f203252e480592a120020104241807b0dce20443a6828504d152e606684b10b6e51e2a5bc477290952d623b93cea82717e4136475f8a6e06bc04480650d1e1a4ca0986150c3216bca5294b11fe63f0c7e983ef019a0abc1fa82e30eb61d7c40087d30e8a1c149e180bd1f5a12c42e5900aa9631a44a5854998d1e1a4c6b385631ab951f69b58fd2a82714dc01186910d1e18542d794a5293252c430c94a528fa030c0388073282551f67e986990d2651f2a4cc537035e0224a06949b29323f2425880c5056651e2a52c69301262af2a3ec08f1e320a9c14188bca8df0a0ca3746f58126030a367c45f00f205ee273813b0269008e0bb817b0d9e51f401180c105aa1bd47fa40239eae1a3c34980231fea0fcc1f7833907ea51d47c193971fc9008e349838f0dea3f14013802304f951f60bb817901120194a3e94a5055a0b2416a82cf28e23eeca348fcf018a00ec14193d50139529634894a52963025424b80290185529634786150b5e1864a3e85370d9e05ec0bb817901121a4ca498ff31fa640641f983ef019a0ce41fa94751f024f9ca1f85cb1f86402c15784b128f151f629b86910d260e3ca528027004600a4060827d28f91b3e03786cf0dea3fd416a94091fc91bd61c794ad1f891b3e03780650d221a3c3498537294a1bd4a4682d507e60fbc19c835307ea52d430a92db0c3216bc7d68fd3019a0ac436746f580de529429b817b02ee05e404480650d22116c25894b1296a51c47f980c50076025424b8425013e1bdc37a880110261b5437f801704c602f2a5ac63f0c6e1a3c34982d507e61854a59c3530ba952c603794a11f863eec04a94af85aa030aa52c38f294a522ca56c09329570b3c06154a98d26024c167827d006a1a4424b54a78b5e4dfaa52c38f0a6e05dc0bc808900ca116c25894a11f86526c04a80c50076030c04f82ad27a9528e1599498a94318fc31b868f01264c64a4fc2cf28213f462e586191fa1527624e8f1aa8e33fd4789853728e1526e7e28f0d0a6e12747e154998c323edaa4bc38f0305515635594548e0f1c1c05e54958be251ec24754939eae14dc7aa5491a03e14dc9b1548fa91e0ae415d8ff10b963feaa47d43f1f763f042e59452a913514ca4453638d224d8aa46c6911fe23fd496d85371fe5522ea0685371f8952267dd82bb1ff5521e35583d4a90b02f437e88110dce01eaa41c0650286048aa40c18d27fa3dd2249c5f10925514e15c9452a8ff010423b807aa8fb125c7e14feb9fd63f922e5c68f0b9551ee15c838f002600540c1848b04d951e623e93cf80ca4f3aa3bd2db202d51d60a1936ea863050ca185393a7264054255901aa8e71bf405e5471893a3fcaa37c3f7071e2ff2a36d45705663eeaa35c0bd27721bf4408875728a23eec1408f92a7671a4425684b127654ffe05e83f727fd51a634884ad09623fcca33d2db1fe15196a3282bf05823e92a32cfb5057a3fea9dbd3b7202d518e13f82dea76316e49d844918be21242a30c68f0d261aac1c785eb1b39517e2f88d82a6ff4dfc11246cf8d9e08a2a27c5f11f751fee40a87fb0c55374e348868f0d26513c1e083c91b0d33f6348868f0d2633f46e983cf1a995176032945c87a30e3c1e8407f80ca01faa2ec03f00ed516e2d78614a8b33f2ca1e8f9aa70301949c0545785720abc7e745cb8b961852a2ac5f1202d50163489404a8a70b047e5545187ee) (ReplayFast.packedGroup 6 0x4b6c7f9936301860b0c2488fbaa6c71a44049944f1481312e4c38fa50d2218fc31b869308b616e42ec8a3714763a5c6c080c305863eec1748261189515c601186910d1e15c42be86910c324d9480f84b3095e51dca294571a70a008c348868f0d2618642b88faf1f6a1aac6c38a471496030c1c794468ae306b404480650c32519405e87030fe21f4401186910d1e1a4c9d8845b25b64d8c2b8838f1b0651546c3457180e651c40d680230d5650c42b880230d2218dc347869525ea144474f5363835a022403280bd0dfe204c3d5874f0e3e008c382936328f612329d8d46500461a4431f86370d1e1a4c2ec9453276216e451b8d811d320e3ca3ac6ab28e31bd47e253b18dfe204c3a7802301121a443498705071e076c9d88d82a8c717bc6c1545b8f3e516640987aaa8a71a443478693201a40543558d87148e0e3c7e086f585861bd2a22c065017a1bf440886e700f600149bf54318d5615d23afcf9d0ebe3c2aa0ccf130ebe3eea9d4c0bd2752048aa09c28316ad504631f86370d1e0ab4a084f4382de1a3c34981a31e863dfc1a983f2a81350fc348868f0b0218dc34986411f760fcc1a98500a7cb1a449c15361a6c2030a9e7c33d0be233d27fdc0711ff54f167e5875f1e3d406631f86370d1e406280ec71f0e9e1eac80e53b18bf209a29d0c2d329614dde16985caa54f0b24061501181b24042811c065294d0b5e0d6808905ad40760d68089292940661649410a023051c0915009a8c609ea55ec2c31579008e9c2802292e710ac23d80650d221a3c22f84e70b011c1638088010e8a1bf440886e71f96024c98c8fb5077e5194032869328b20b0c0eb945d04fa088c09d802700620ce419e81331eb5182e0d6808900ca25cca1f82d30b963f0430587050f42200438094a3017925ce0d686191ffe25cc30593bd1af63e747a3814720030cf4473460b8c1652847e0460b88b612ac3054fff85660af47cf4973835a0224032868f017a1c0440087a10e8a1c147ff8fc112e60b3ca2d4fff8d221a3c2c084e7035a02249de8d7b1f3a0b5c7a34d7b859e52924b9c0650d263eac7e08093059e4f12382c6910d1e160427380650e0a10ac23d845e8e0b116c305d4a11f850b5e06c833d2805008e348802305ae182c96d900d0e0a25cc2368ff512f64e840d1937692f7407c6bd82bb0966022403281db0b724dfa236c973011206b41c7846c92e70314a4e446da03e0aec34892db201a12cc03280bd0dfa204437989731faa12742368f1a92e71a4496d897b203e403425982bb00ca02f437e88110dce1c0440087a10e8a25cc7f5c2c5296125ce80f82bb201a12cc032863f0c6e1a4c7d785d903b616e4115897308c2119419c833d000e139c7ab8079027604da382c02305ae407c348860b25b64034259809501123f1498c8faf057e16e47ff87051fea06b47f54fff85ae3f1430580cd20020b0c7ea4feb92f61a4496d93cf201925ee34892db201a11dc24c90028c17008c16b901f01121a4c80b860b019603340628f831faa3c6c9b5808f1fea1d7c7e285f1071e25ec7f58ffb858a030a7f5c0cd1faa031478d875f1f8a02b480f8faf03b609b43a888010e8a3fac2da901c9fd702b403293c29f7b3ebc80f863f0c6e1a4c80685d91e2f16e46cb475f85865112305c2d7202e182c3af8ff49af73ebc7f593548ebf008c16b93550d1e1a4c163875f07dd1c1604480650d1e1a4c0499319059a4df47d7827d07e60fbc13f82bf03aa0ce41fa82230e921d043e988110e0a1d5c05e82dd03463f549b58f828c17008c16b901f095e022403281ad058202f437f88130e3e1d3c3d5860b287e52547e2460b80460b5c80f84af011206b403282c1017a1bfc409874f1f5e182c7e285f1071e076c136460b85ae008c80f84af011206b403282c1017a182c7ea809305821a4c9dc827f04f607841478f968c17024c37e88110de60b5c04486930586511413c8f1b04fe3e6a236c2831f350b5e011846d05ae52c4162935485af182c23680231af60b5c7de80c528e20b1c78b4fbd804611b43058d7b05ae02543488497086210941569365035e022403280bd0e0220043d094190046261c032948d1f4a4ec47f742d784ba0efc17682d69af752c4236474d8b6e408a305c69108da4b6c0119365035e022431b868f0d26190430589870e9a50fca458fbb05a20fcc1f7935520020ce41a983f526d63d1c2828f7901b213c4a3a940302ee35e43018d7a8e9b008c305898708da02549b281af01121a443a68fbd055a0b341618497291a3e947e784310b720334a5a8fee9f7b1d342368691012a1a4c7ff498782e23fea3a6c0231f963e7415f846d012a1a4424b84312031182e236809500464d940d7808900ca1a4430582ad092e10c43a6943f058a522c7de8fb7008211dc06694848e9b11b404a86910c16125c01a82ad0d261d34161827b130e3c5e24e94b6930f09fc01186370d2211b496d8095092e10c49b281af0112019434786930c8202f437e88110dce261c355849d1e2e363c2af84fb1af53c5e0448065017a1bf440886f302ee028c78b8f0b0b721d624c3c065202a51fc804474d80463f2c4c380c52935182e236802320021d34a1f948b287e4d9404481af00ca514c05e87050fa61fcc7e586ab0c1616cc7e45001812a1a4c0628abd29351d3601183bf28ca)))) (q (q (ReplayFast.packedGroup 6 0x8c348868f0ace514c03994710d56292c305c2ed0185159e348863f0c6e1a3c22d85b90bb228dca3a8e9888db05c406680230d321a4434a86930c3211b4a5b8fcf011e0e3c4b380c305a63e7c2b38cfd19de106ca26838315de04cc06d814d1e51172e9cd879e8acf18640b880cd08da3f3c1c7869300461a44a5b808f12ce030c16980cb1ef6190c31b836106b20dac0bdc159039505c60b893550ace05ec0b8868f0d260b541f783f30c2a0fd419c85cb296208d405d93850c161b4ca028fae8c173f4c2568fd48b970b546bd94b11f8612b42e5456782f6008c348868f0d26182c2b3936512f60e3c6c18d870c024d2a6bec3f71a9925ee0bd856726ca4ec22b3c60b02f6159c038937705a652c44bd8ff109563fca2b3c17b0ace51a49d845678d221a3c2be85670d261a44011860b071e259c6e981710d321a547d78d7d19de33f419e841b1eae0e0c577813301b6053479c4d7d871e1a4c01186910c8618dc1ac836b06e235341fb81cb1f05159e305838f0d26008c348868f1b0e05ec2b38d7c9fa30a0c6004dd382e205ec348868f1fa23d24256857d1fa933f66e98cfc9fa305ec0b884b1270a3f52305c17b0c164d949c384b3095e4e147c44fc987ee33f27c4c691276d3c2e1b883588c1705ec6bd8fbb1e16503424384ad0c163f12785c4b10b974e147e2446d9af63eda0bdc17126aa11b4347869305aa0fcc30a82350d1e11b416a869302f6172c1578f0b07de0fd40448065270a3ebc0d794009e1705ec2e582af0d1e11b4349871585aa0fcc19c83ef07ea1b4e03294388b971a3c236869305aa0fcc19c83bf00ca52c47e88fc90da6172c1a994091f8211f438a46d382f611b416a8fd10d1e18542d794b11f861a4c1f98339011205bc032863f0c6e3e749c285d5281e4e9c36993a288db3e24236808902f605c4785943f28da1a3c1698feb201a18549bb85af1fe251e47fc500d85a601c44bdc02312f53fae169943f0d1e18549bb85af1f8251e47e44f0b9e163e260b893549e87075413d827f27713c2e2368171011201947c48f4328ae02f437e88110dce3c2c7f88fa503b6408c9508fef286e3fe2785c08900ca02f437f88130e9e1c7c0bd80230d221a3c349838f1b0e25ac0c1801104d209fc14182811e16019405e870110021d1437e88110eae4fd27a1cf431af63eea7a1c46d02f60acc6bd8f43090a3f227c4cfeb02e2515c0bd8023011201943488693017a1bfc409871f0e9e40347d2838f12d6060c008826904fe0a0c1408f0b9e164d7c7c4500d8e0220043a286fd10221d5c032934927860ce42db82e31ba63fe27f5c45b02f65284a088fbb035a11ec7a1417b82e205ec9aa4fd1859a52920bdc17b02e20224032868f0d260b54a5283f30c2a3edc19c85af1fd63f447cf9385056e3f540d793a69fd70b5434786150d260fcc31f863708b617541a38fcc82f705c49aa817100461a44349817b1e9235ec7db944128c505ee0b88fcf035a116ca508fb708f605ea7c0c38f067a33ba7a4c691277505ee044806502e2515c05e870110021e8437f88130e3e1bf440886e704ba008c34886932882259c0c180d10026000c06c845f00f205ec7a44f438112019405e870110021d1437f88130e3e1bf440887570dce008c7ce8fbb00f6000c002818304460f04171471588b63f147e18f4708564da4278871b0f4e117a248cfcf0e0a3f6a0b8c0230d221a3c16c849100e250fc16281710e2a3f447a189870186292c3008a409e874d94011938512e51c56162845b296218649c9417189220b140b881ad1e864dac236d385284d05c624882c5287e01c416c80230d221a3c349846d0e2a4dac1f783f307ea0ce41a98fd102e23faca5880c3011e29042f888911f02064c78c4feb9ef23d1c0a180d901864dbc04781931e191c562368491058a50fc03882d9004602240328fd1291e02f438088010e2a399c7f5897b0f55399e4c394b12022030a4bdc6910d2640323d5c6910d1e3f2c7dd86ab1496030a382c6910d1e1a4c1c786ab1b0d11b624882c5287e008c04486910d1e1a4c22d846d077e0fcc19c83530c3205c43d580d90e0a25ec2c0940909ce0aeca01470588b618dc320855d0a0a1c123d5c46d09221a3c162869307e60d4ca1f8023011201947a394b105763d5405e849328b21bfa382c0890d221a3c06c84f11cce39a4301940288db1244162943f004602240328619291202f437f88130f56511c382847b08d91c160448065092250fc1628619291202f403880230d221a4c8068704a88f3eec4c394b109263fca382c491058a50fc01186910d1e1c1435594b11d3a17a47e15011a6c63fca7f5c2c5287e01c401186910d1e1a4c4b985811fd640361c7896b01853fae27380651f8213e48088f4692e71a44349900d1f8a407c96d838f28be405a236c70110021e8437f88130f561c7c248943f0046022403286910d1e11b42c084e71fd6117c4b98013292d11b60118089203e3f142369017092710ac249497b92f63f124b9c70110021e84a1f89731f85509e0d681af1fe91246248941f8d260b1ca0f4f7d8d1e0b1c34983ef080a4dac7be53a7a74e02f22b8c2b72691124601186910ae2124430c94271896519a248c57109224ec69c28ff4892315c4011808900ca1a440d7861928ca261c05e86ff10261eac6258ff100e6) (ReplayFast.packedGroup 6 0x1b4c9de845b0d9e01bc1a386910dca3fcc7bf948d130e4d8c2f880c309222f240c98f128dcb4ef422d9481271e1b9437e94611f111bf61c793bd00de1a4434984af0be225e46c1897f0a6e40740618f8310261bfc05e80c709223c6a372c38f277a116c03786910d263e1ca48896b018612445c181931e3d1b6e0ab806f0c8618dc2098359026600ac17746d38c6e18fc2ec86930da63fcc7d28ff1130e312c2dc85f10db51b4e31b863f0bb201bc349838f0da63eb4805901b0b7225dc30546d38d221a3c2be838f0d1e1a4c36985f11b3a1aac7de46d38c6e18fc2ec9015203e14dc36946db97be365a369c6910d260e3c38286d31b011b3e01186910c7e18dc3498ed71dce3bc477d838f0be2360c95293bd0bb23c5c77645738e9e008c76b8ee703b60e3c2f7826c892f008c76d824f1f71124617393d2868f0d1c15c82b71f490d1e4b38fba831f09a400881db03063eb429b8fae80474dd40c7834726ea125c9ba8022884b1fc43874023884a124405580b7031e008c032868f0d263d847b2857301264df4166827d04fe0fbc1f981d51e7d15ce0118491015602dc0c7868f0d262bbc38a8f6289234dd40c7834726ea124424bc42500463d847b282b10e064d52248d375031e12441a3c68f0d260b441f9834700463d9a248c49126ea0334065818f00464c947ae449189224dd4349818f0d1e0ab41f780231ec20ac496c8f6489234dd421280231eca3dbc7b08491095a4e147b8449180463dbc046818f00ca1a3c34980bd0db61c045778f6310020b543a2938d07e510960c780230c8618dc3478693058e0fbc1f984050f6a0d720c7c0232842124401186910d1e15cc0c78071287e28dc9d08f530d224b6c04a80230d26399c24b937500460194348868f1eca3d049c78f75019a12cc05e870110021e849f2842508623dac23b845f09ce13c42c08f70892f008c03293711eca4e3c7ba80cd096602f437e87011022200437387a127ca00cc21284311ed6010423b86ce831f1a442b992db00460194347818f015602e40b8858127ca2a0c273842508624dc47b58f6d200e01043a6807a831f12447ff86910ae64b6c04a848700461a4c24b8f491eda3eac0669371031e03746e94497892215cc34880950d261b940c78033092d1b967ff8703090e008c0328f751eca3d8437284b3019a4f942188f6b08ee511436e800d04491c0e34892db00460194a5493e5006610c49ac8f6b1eca3db47b08f63008211dc066807b0dce20443a087ab278515ce7948f5b1e5251942488f3526ea008c7ba8aef1eca3dbc7b68f61011a12bc2b981b102e24ef47a04573819a024c01180650d2602f437e87010e06204440087f10dce1d5c3a287d10ae63d0419e8f43044515ce066809300461a4c9de8f710d5615cc01890088ae701cc049802300ca15cca2e80771ebe00e402081e1006e10bc7b5457380464ef47b8807300ca04ec09981350672139c1118573000a14a403d4f359e523cd47add43f26ea2bba7abc3f7038925ee4bd8f5a9e6b3ca4248946526ea116c9c980230d221a3c7ba8f6f1ec23cd47a9c57d02e13cd62dc808d00463d9406694791ee53ca69ba8f289ba73d4c6e98f349e53008c7b780231af63d8c2f7818c9ba70cf409f88e69507008c34886370d1e19040b885010b0128dea2b946d1f6d1246011818d0d221a4c30c8a371ed2261c048818f006612442f884971fe5124651b849105863eea51bc619150650fc1629375146d2a0e01186910d262a0c6e9809525b6399e24b8f6d0066063a6e9ca830c324dd40118f6d15de01cc37a4a838c32519401180650d221a3c3498a830b02139c6e98487012a125c01a8033084a4d647ba8f610dca12cc23387a50fa61d249ef802300ca4f0c7b14dd38d221a3c541858109ce116c30c94650c6e19046e993710a01374e22d9393004601947ba8f611ede2bbc2dc842b287a119c7af87a503ae1f4c3a48224950718dc30c863f08b61764a32802300ca1a4434781711506121c04a84970066109421893591ed63dd47b886e508ee12cc3558461150a1e844008701017a031424e8f02950718649ba86370c7e116c2ec80230d1e3dd47b08f7115de1aac2dc809305862a0c0614aef8046520251ec08b280528de011818d1eea52c49fe497b8be23d1a4b9cfcb0b723e724b3c2bd1f391eae2db8f728e9b117c2b3c79d0dcd124601186910d263da47dd846d81224efc0c74171836206d47ab93711ee1008e0b880cb019a008c23694b71ef6023c9aa82d5272e4d82236c02302e2032c7be402382e20334011846d0ace1d349c284911fa91d36011846d0e9a01c41628e6700461d342b386910d260e3c4b58ffa8e9b159c0118171018a11b4348874d1e26261c047849d1fe617c451e860a8ebf3e944c386910c7e18dc2ec8ff10b723a5a3a6c56704ba008c23686910d1e1d3422d875f0e0a15f44b9475f8d221d3496d86930046159c1c7846d1b0617bc80d474d8d261a440118567071e11b43478d871b0618fc31b85d91b0217fc7da874d20291b4e3a68fb48acf008c0b880cd08da1a443478567296e4e147e78fdb1f6e023c7ea93190d563e7c3698fd91d311b4e0b880cd0ace11b4a5b808f1f6e4c6431f86370ba1159e0118171018a11b49c294190ace01c4a1f82c50f563f122b3c171018a1d7c9c2846d278a)) (q (ReplayFast.packedGroup 6 0x3bb238ec0231dbd1c5e0118ed68e2b008c767470f80463b2a382c0231d991c0e0118ef68e032d4c135413380de056409946ff80de05449a746fd811203540c8817c8dcb036c36dc06f02651b4e06693e88d9f01bc0ab81328d9b0eec15146858cde1a12317c62f03260644877462fa21e06548b242e18566033c1704605a75e1d3a170c3f705c111c60398470884315f42bf84c70aa50f4615e8069035a0f4421093488b4f1c943a445738d3a1a9420d43d5857a06b41c7934907aa10863a288010f051066210869f0831125e3c387b28923507c041434790221c720c7d34904c21b32041d375010505c6019801d08b1029e0118ee28107008c04180a71d9a091c7b340a78106008c0538083287e1a64348868f02e20d1c0c7824704820a8c7f1857d071e1a443498fcd1fca14dc60082811f21063e1a3838f02e2020ca1f80230922063c11f8ee2831f008c76f86990d221a4c76982a3031d124601192b2868f020ca1f80231db6091c7dc41718106091401182431dc5029e77382471fb9026609580ec81071a44347857d014e020c7b7808d01324d547b48f671ec23d947b893b302e2008c7668fff02c609347af834701923c0c245c04f04390d1e0eb80690d1e4dfc9dc85af050218541678f62814f020c7b780991ed23ffc7b286990d2a107c7ae80a71ed23d840c686430c6e0d1c25584891eda18147e44347811a033c0d3806927fd0896049929e814f02640418f691ec23ffc7b28f5d019e3dbc04681a700d23dc49d993fe810702640538ff3044a4d549c28ff50a6e3f740118ee700da18bc31f869302c6093416b8fef0b560d1c04982cf04fa007c04143479f263f3c34c86911f760a8c1408c490b423fe216bc0550439089605380991fe64d547ee8fa5270a0892134c2cf0c2908967bf81a301123fd42568d7b00463b9c7e780cf00d20ac4126946a831f0a0460040a78132029c9aa40bd80d20892053cd7b01323ffc0d6808900461a640538ef11f5a3f0c03481db071e02f49e982a3049a3f8a05ecfc31fa61a64348868f0d260a9c78c8283019230041348c070e9e204c37f80bd0ad615f480b40a781321a4434784910afa1b4c36d848b092e01b402780a70ae60d1a053c04f0db60e3c348868f0afa3ffc0d680890d321a4c29b8faf00d2063c40986ff0e861e0416b80bd014e0b6c7f286cf2691029e03686910d1e15f40d683d12716029a2b9c16301050b5e348868f0afa1a5c31786930c82122425292c92006138c79c84d51add063e044871f0e9e0b5c0c744978d221a3c2be80991ffe02240118ed7092e4a9403481db068e15cc0ac88130e861e042d3938d19f9169e037838f035a0224011862f0c7e0fd41e88339026600c400e80d103061c8c3f8875304d209fc1408ed3094a0ddc2d3821e89170e3c04c8fff035a022434c86910d260a9c372848b0506032460088b9180a14dc2448faf017a076ca2446e580461a4434992a51fa23b1236dc38f0d221a3c2be80230d321a4c76f8fd500da14dc1a38163049a0a8c7c68c01050e4f6c78746d38d221a3c2be8fc50a6e0d1c0118edb02c60732248c0990d321a4434786950d26107c2488f9d1f3e3ddc1c783f71a9a14dc2be8fae89231a44347857d09211b3e1e48c07049a0a8a302d3bd06c1124603486950d32026420f8fff035a022434984910c0a1b3c1c786db0da614dc7c183f7019e354c24480bd0dfe204c38f874f031e0a047cb824d1fc91b4e02786950d32107c32186370da51b6e02786430c6e3f5429b86d3868e33f41b0815b04391b3e027809700da1a5434c841f0c8618dc7db8f7929363f241a3836102b6020a302c6990d260a9c302838f0d9e1b4c29b8f8328de3c6a369c6910d26353460083f705063c12367c6910d263dec7878fd5032614dc5c146058d223edc7868f791f8a064c1fb85371725124601186910d263b6c76f8ecf254a0e3c6be448b8d320a9c34886931e1e3c6c29b8c011e0e09341a3c6990c8618dc34a8359083633f216bc27f27a50266349809901262af20bcd3d50141026631f86370d26026416b9481035a06aca138ff31f4a3eec4c38f4d277a17c42ec8ff10ebe16e40bc8d9685af0d1c7b481b102e20b5c7a04347835a06aca138f4d05af4ef480c4099a71e008c248861929021b4c36786430c6e0d841a386910d1e1a4c1c780991f5a3d5480d806903b6036419e8cf919ea1aac2ff9017045616043a484e70fa61c640944099871e190c31b8361068e1a44349809905ae360c4bd85f1067a3ed216bc38f0db60264348868f0d26029c2c084e705ae3ed47a294070be2407403380d90c0a204c7d18d530e26104c09181451eed0b5e19e824f1e95029e29b9493067a3eba04cc38f0d221a3c349892d126233bc67a84890a6e25ec2f8848b01b23ed480f81db0b02139c16b81290e2e1fc436c8753002e09a401c809904fe029c78f46cf8d9e3b9a36dc0230d263b5c76593cf1df51b4e30c94810c8618dc2488361068e008c348868f1db63eec7e18f9d1e8e3f2c03480d9067a1b4c22d86db0b02139c09487170fe21d1c1258f8b03ae088a36dc6910d1e3f14a4586ab1a611b4e7e5863f0c6e3f042ec89730bd2350a367c24f1fb9125e321863706c2008c34886931dae3b2c77392a51f01124624b861929021b3c24886db2575124624b86192902) (q (ReplayFast.packedGroup 6 0x3eb629389cc9f57164401b4fa58ac614f27cfc629072d232e36588ca9f3b0b341f74f9b8d961a9a48cc6c312313e5e2c8858f006d3e4e260854c9f23193c3534f818112022c1da83bb1f013e3617480c29f130ed43534f878c22030a7c1d31b07f5246648c8a549ee703ec0cf4975873a1a9a48cc97512321dec44e80870e5e02240ce81bb10ae06dc7bb89a50d4a29e446b82f50706108a48cc89d123226947bb872f0f1e1c9c97d81c11ee60efc1fd4f7392ea3dcc044808d0d7615747c3491992ea3dcc044808d1f061aec2ae89190e4e4bec7c3c53d0ab228e248cc6a50112021c0cf819d036e06ec20e885706f2246407d855b13e925d64ba8a699f0e29a24bacf8912ea227434780890116193c3538a7911ae0eec9658919134a0bf47bb83971f174fec3934f898d1e3e1c534864f0d4e0ed446b8a798bf229e27c3c5f714f13e0e044808b077e0e541ed89749f0325d448c8f7f85fa0e5a7bec2cf1ef7078413b4f7985e2106a7bbc089010e3dc27b9c675143219ac2888a7e9ee307040ce4f6b897214fa7b4c2cd07460fca7b3c6750d7d3d9603487a527964d349e8800d01793d7e04684af0f513d762ac85529eb73d740d58f5a9ebb3d748c081b323ad3d760d881ad036a46127adc1af035a468a7aac42b08fa3d4e230856700f53d3602080cd090601ea7a5c02503113d2607181869e8f151c3a74f458d1a07427a1c37102713d060d8833d02413cfe06e81869e7310bc79ac4f925793ca69e387188b8f0ce436d45c18b82171c3254f1f8b2e192a21dc43b0872192a78dc8e501793c663158390882f0cf40698571156a0482208c41708221a9a78bc4bf09b914e625c85388dcb05543724f138c721a22787c305065d3c36a19809e9e0f017406d832b1e0b05540874f03858e10141a483ea9df701bc0614ef78c361a9a779c55b0d4d3bc61f8830d259d3bb616380c28e7b0764135873d03fd3b9e03794ae8e6b071c04f93e30e690d56219845886a30d541a8864a9dc70ac42da86069dbf13e42374edb8e1a1bda76bcab504512bbe375870d27562bbc03c4ed385fa0e42767c55b09bd3b3618e87630f160fe200bc123258a005a765c6e70da5102620486a69d8b121403f4e67856216d496a80bc9ba7048c38887089b0313c4094462b8efa18aa6bec031043d35ee26a80fc9a9b048ca25817e9897312c1f54d438672500a67ed2c1043d33e6329864d071533be36c876098970b5435b42a185424de2600c6b505aa0fc25efc03101ca0cc410f4b938ae22ad44b346f981b2068c37b86f30df24eac1a38739024205f40e28339071a0fd41f54b598dd601da5a9c42f08b11c06045828103b21c02577c0fd0a12048a55ec79107f510ce21a84330c952a0e36092a8946f1db43b04987855e0a040ec93ed04d525ee36392aa8e7b1cf43a8435f81924fac04e435786ae18f41af4979a79211820c7c069031d1c06157870082f3021c0bc497380d24dfa40cc069274d205632e94149027031c9eb481183564ed236ec06b0db920260d2938889fb13f427f43d580d20f52400c08b285d0ace15994508927023424947ff896a50c23fec4ad27811fe604394348fef1a4c97047f580e6030a3f9c1a529051fc60438f9a8047008c952407b80ca01ea03bc06500ed01f6032807c80f3019403c417d811205f2111c0690445028604380a084d7022c135417f811205fa0c1c0890305118e035846288c301ac230409d810e0272247c08d091d117e035845e88cf01ac233446580d611920c0c0890301089e0348226845701a4115422980d208a2094c0670251048e0338122824b019c092412780ce049a090c06702411236046848c813f021c04f40a3810e028a136c08b04d91a1632686848fcb20243fe47e190121f823b8c8090ee11ca640a87288dab200436a47db90021f9239ec8010e791c36400870c8f532044a39479390221ea23c8c7930f211df63c9877c8ed71e4c3b547318f261cc23ecc7db0fb11f263ed87c88e5f1f6c39747ef8fee1fba3f1c7f70fc51b6640c86d88fbf20643ef47878f0e1fd23f4c7870fd11efe3c387be8fa71f4c3f947e78fa61f9a39fc7d30e7d1f463f887d08f771fc43dd47398fe21ce2368c8130da11e5e40987968e77204c39d462b8ffe18aa36cc7f90c55005e36c80168dab1b5400b46d18da2005a2b8c0690ae1259e06c806716b124b6195805d02be043a37ec1a30df922e633692f48f6b0ecc98847b38d1e4c2a3d5c3b326091e8604992e88f07024c9734275812609d2345c64d0d151e0604992de8d1b193434645a98c9e16a2199c65306650cd63298334847701c411d427d812609f213bc09304ed09e604982788ebf024c94e427b812609ea35fc68f0d7d1af634786bc8d731a3c35c43a98d260ea235bc68f0d6d1aee34786ba89bf194426f454f8d22153a2a8c6910aa1154e34885528a9b1a442a6413780de04da09cc06f027104d603781348b5b193c2d645ab8c9e16aa272c65109c9138632884e089bb194426e44e38ca2138a198c65306610cde3298336865f194c19746898c9a1a221d7c693075d0eae34983aa874f1a4c1d3474f81224a5a0c4c0910311061e04881868aab1a442aa446f80e611ba248c48709211d36336932a8e93194c9614745886e4af23a0c07125251c960118ef28e47008c778471f8046) (ReplayFast.packedGroup 6 0x281a099c8ef07961a9434e882500561b6c09c811b017e04cc1f9891f0c5e055437f842305ea440498c910ba61622da880ca411f9717e44664f0386021974988499182ee290248fc0950122131c2bb85548c5f20941e588ef0d4a00ac36d811b011e024c88083010cba18bc153899111664b641a180fb0ede1d8c3ba831d07260e440bb8289119a155c46348b3916617e448f4991811e024c15383791322237c7e585fb14e126462fb85f91f962352317c3cb104a23bc099910102363c0c2058301012a023c4c8934f0ede05dc3178775072217bc96a855714814406352808f01264c2c45b8a0785e20a9a099c02b0db604cc352869d02aa1bfc20e41338056209c09986df811e024436f49918cba0d0a477c3cb104a2644477893493cf082c15448ef8d4a023c049930b116e0a9c15482d903e60fe43c587632852082c477499187961a94412811b011e024c180865d132221fc1a1876f0ee21dd43c6927f07f20b6414282a710d9264605f83eb00561b6c04781d1104e05541e380912395209e0478091079b22441e6417382e6209a4a1c11b262524e60488877126a250c0bb81c123690f2e96f83cb005604e49748fc313cd22468f59161032a442a413c825112224f432e8301023602fc04783eb13360f0443d834323d60e4c3ba876e879700ac09c92df1f86209405f83cb07d624e4968811b104e05dc047809122aa44040cb887b1321209e32e8301111221fc25c83c106861dbc3ba87fb24fe17b445246cfa5e620721e6d2a923690f2e015813925be3f0c41293491272024401586cf02723f0c09992e102ee1c141e5934b0122024c8e2808f21fe0edc19b865304162344141841123910f2e32e830102ee046c988809100561b3c09981391f861b6c09d8095011e02141df83cf07960f3428e8527104e281c33a86c50d7613e483491cf21fe454c8e6803d018a01e4255936ca5c34b8444a5349805604e496f8fc3104a24e4365802b02723f0c36d811b07064d241df841d076e4d2c9708177269f023c04891b321fe065c8a9534b812222544f7891102ee03ec8a953498cba0c049a4931311294d2698c92e0a64b092c21153198cba0c04989c17726230e4c97987769f83194c7e052df805604e497492df1462149c4e0530b8bf2253a96fc825261605dc01586db02aa1bfc0a9813b01224b7c834848523a54c2e44a8527110505ce37f802b0db6055409c893d112205cc4cd53058ac614ea974c09501224b9e2638552a5c3147444452df811e024c04891b321fe471483480c705161fc601d807928661fc296cc65d06020c7c51b834293cf279c28e8a30a5ab27ec28e8a5a927324e428e89429323264428e899ea5a34b0c28e8991078224e2961c99f0782250a43dc65d06020f0498b4825904a21ea8f1c66f0d1129a61dc8a68a3c31a942114825805604e48f08825257626148f1896ca57719bc959c6c90d11478601586db07064782954d155032e44028f5c191032643a28f0c96d104a47844c291e38a4e257a8f0c02b07121b6a412c95d126200ac09c8095017e0fac0418091104a261433786890d3a1b040e8896d131610840e083c923d615448b9c56312d520964ae893100561b6c09c80bf07d60254047809103a24aa40b983c7098e15541e4857713151b7e8e5912b032a45ca0b9c08f25520f1c1e0817312d50f1e895819323bd05ce9548173104a139c04a808f010a0f1c4b681c12212478c0ca853722be47940a984f920e647840628527085612ac36f845ea55302448d991cb03820f044b652a58cea1aea149c76305260c8a0f6c1ed03de192a94fc64b03de4b3a94ec08b055e3c8294bc4af085616e423352938b7211928ebc0d91ff146169c191658ab20462887c1d703f9408e0838336a03f0e8c0c3501d8cbe1aba80dc0530439205e40b8802a02301bc8085019a00e030c04892cea02f051c86c5015a5a214ea808c0730a05403629b848ca017017408a5009835603640be4d7b809635ea304c5f10c11401e04982cd01851c2e24084d500f21c2c07e50038da21ba27ffc78b07f53fe603393a89feb018401b4ff383b20a1c9fc4fef8b26181633d864a85bb0abc16e860527f13fae25985b308c13eb607181389f030e8c16683ea950b0e8c13a4a7fa5da1e3253cc3d7061a0e9a534c2f108451a361c2868c94ab082c1974a3982160de419849f58d921a9a4e6c6710d0d0466263854e8227046400e8112934b19149724919859a0fc246bc64d1fe5215e7d68a7f0d8e215a44ec437257d215e7f580ef139a24645428089011a021c52a88571fde27d42ab889d14723e943e58731033d215e4e6885714aa29e446b89a514d23eb453f864d09ba19043534a699fea27d42288a68934b3e041dc877b113a26943978f769feb3fbc4e64feb939a3fac7f789f49fe71b1c3534ff1a5ea18e42d44a198c8e16aa42bc9f51f5a29fc2848a190a4619bc98988569fdf146c52a4feb8ab6137c25f8a190a1e29527f1c5570982137a7eec307259d15062b485409fb713042714fd9878a0e527eac379066d3f4e33e85049fa319f41ad4fcf8d960bdc30e4fcd897e13827e5c3b704260cda7e4c2fb1f8b0f241a14fc3897e137a7e0c3b70d4d3ef618283329f7711442d54fb98eee4bb412f4fb78cfa04bc1ad4fad9f5a29527dac3bf07513ebe33e812f09fd))))) (q (q (q (ReplayFast.packedGroup 6 0x8ac55a8128a3cb050c8f253bd80de01b482d833d21854eee1e4931f276f0fe49dac79110414ece0f982d904a91f5e97687d6a76301cc038860d0bad4ebe1d986a690674d2c41953a987122a0a9d3c58d0ba94e8e33e843aa7430ac44b946dd8dba02f298bc1ab035a4c5a9cbd31507f54e4e322864903e14e36186938b876a0ea21d0c3a1030d4e26213847308bd4e1e0eb937f857e02f29bec021005200bc01a929509c14dde3cc87aca6e303540ca817ea6df19dc35c46d58daa1d44135536b8a8e4d4a9b4c53703054d960da82c1290d4d8e0d580d902514d86264935f887e192a9aac15102694d3e15b822a85330b1414c81e704ed4c4e0d881289a9b06ac06c8191027a353258ed3130ef529e61d88a78959b2b3458e8aa501ee2eca58ec0f301f62c72566cacd16da03d465848339052211c07d8832a6974d2c43780f711094d2e07a80f311f94d260378135263300ac06153138f9214ea988c53b26174bfc0ce53038d260ec435352b38c1a19cc35b5257897e482e33e864aa40b19f427f481f8cee0f7c40f51c98b1a4b928dac67d09f546c61858105066946b61e483faa313483c91085f1244d454e33692b2a29f453c4525151811e024c10c82a8a29f023c04982f104160a928a6c20b066d3c6e78d807aa26315742c24a0ba48644c41419256914b282c45288bc94b717e44714a0b94b6282c88ed11d11c544d61df87b38ce61eca88ec5f91515442e2fd8a72a20f249407d88aaa1ef0a3488e4a0ba392442c883817321ee4aec0488a0b0af2453287bc17321ed442e0b9910b21ef43dc87e92b2a21705cc36491070d1219bc3358a2b941628442b18a2aa20f139c8858173017e02448838579226a19ac1f98a6723a249841e791b502ee22ba533ca67146215945254a678abe15a4533514d82ee474289ac1732565441e27386c902e61a2487ec095012218ec335857f0aa943de0b992ba94b743f42fc90f714b543ee2fd8a50a1ef147487e85fb012a023c2fc8a7113f6156c22884a8943f084c2d44849a2be454c0c990e682e70e140b988490c5e0e0c418852b11a125fe10782a490bb0bec079831e90930e140b9884910b922962fc897e90bb0e0c41d852b12d91d66257875890930e0c0e6838306ee04cc424885d04c2229242ec82d0056006c087809310ba45740a2914490bb20b4049814b02824622424c02b0706006c1bb810f0266023c048888904c2212489a914d21ee43ec09e885c90930e0c1bb91070056006c087888904c2212497486e3143e27ec286885c909300ac00d810f1112098442451078056006c087888904c2441c015801b021e222489a855b106945361418287032e46c412491aca26b023c04890db05060a1c8a88249229944961e7929aa22744d4143920aa20f15644244991850e0a048924943900a1d8ca144901a2260a0c90248ef84c2222604988ef1112064c0ca915c911323bc047809321c60644883484993222292371c0950122155c37148359112240441a80fb1091240607a80f312012226416887301ee2222334d14121b2064c8a143c78cd24c0a0b9c98512aa0f1c4558177148a250c2ab8a61140205cc1808095012203ec18f87612532141c512891f098e2a5c2aa83cf2615250e4c283c7115605dc522809501224ba42a98a25098228042838a60878f0f1c4554825811e024c15346e38982154a1e5c08f01260aa21e3c3c70796023c015801b012602441c1837710c6043c49280f321b64534143914e8797023c015801b012602441c1824906ee218c087892501e6436c8a88283229d0f1e471808f01260f2c47183b9011e024c12482a682e70ddc492413380561b6c37183830dc602fc412813302e60f1c1f986c5005604e448f8675257622ac4aa8a45060205dc1c9877b0f92250c31086670a762a042ae860d0d6d250e4128173026600ac09c86e3257622ac4aa8301017e0f1c1f9891f1286291249cc11b06850f2e17882a4878f00ac36d813907964aec1e388aa903f1b1435d46df8aba14ea1e3c08f01221b7c8e586ff078d0f2e1c383cb11551b8e0b98133104a00ac36d8139017e0fac49c86e307960e2445546e3a5c226c44558301012a0244989877d072605dc52284c726221554530881f0aba07043715313812220849888a4502ee472a4f3c3bb13cd4c4604a8091098e247c2aa8a972617157498f52e18d8e478a49cc02b0db604e443b89550796478c34e92e903a224e449e43cb82b2055441341738266209401586db027205cc96a83cb0d820e248f143cb92aa0f044d84173826620940b986c90d8a0f2a0b9c02b02721b6c0998173258518be1dc862ea587023c0498a8b05ee17e447192a987720a9a8d7c7ef0ef10f2e4aa83cf152d05ce1c391e2826700ac1e58133077e1b6c0b982f70d4a1a742b98159083d43f64688527118923be0478093012243f48d78197229d05ce9548825005604e41e5813311de0efc96a891f02e60744961817725c20f044d592f38bf22302970c093012222dc49a894f03824b7e13091aea5ab4b544ac83c512694b561e092d1879e26d2954c08f07961a9404991cf85e60a9a8daca4b079e24f27aac4ab1ea944062c6864a91df1a94047809310ee0f0443f91b5239d04ce1e588ef026644028e7ca0710d9440688091c990da46d62fc88a4a2031a94317c08f0126) (ReplayFast.packedGroup 6 0x1cc031928924b63d7c76549e5893e01cc194807113ca446c252922f090648ca4f2c06f00e601c48cb80d30292032c01e819711162bbc37b42a18542127c1948149019600f403980770dd24f8c445848522750a8600c82a100324344179937893c34a14241928e893f01cc0368329216a412c24f488b832e222a4b0c08b03b61b42445c0c7013d221633e8360893f127c28d8521110a07440e6838714b92216036807300de415c0a080ef02ca213a414d0111441127e036807301de0094932849f031241b224fc06d00e601bc82b814101de49946e9903901a63bac38f80190356048c389939b26f220a444284a71116278450484e502ee127c86693690af2433a445d3ff13ca05dc4b083b50d4e10540e8488591164ffc442482980da01cc0379057028203bc83b8165032220a26e9c06d00e601bc82b80d31e9641b40d58dd324194996039806f1fc62784281855d0bca48b64f5852713f94836021819501f946663868720a2fb00941ce8186a18f010c0638edaa09701b4039806f2096415a859c64509c5412e275850f0a2a179452e48e78b6e0ac40678f6508ce003c00a93a0907b01cc03886790ba9008e2ae807300de01b401480250c8218dc348870f27ca4d6428284f1004628222ebc6e700ed0e0614680a086530ca41c084a300e601b424890b509024992248c47b08e642ca1c0c3290bae1574808806f00da156c1c09199092205941c381d087030ca42ad85d70aba404401280192812045c1c08491907a50344f04329892211ec248807300e20ca4242923286531244039806f06520cee24291a886530ca4248807306760cfe242925a867712440a382b1092203342eb81b32096157480888e7067e0cec24284eb10960e241be8a212676240a825d3fd092301cc036922d0922175c2ae90112332057ca17807300de01b4a1a480988f211fc863449180e601b4404432980e601b419484911013412c8234491a2fa0ca62eb849100e650849fa82490652186423d807325061264242807300e201bc947920d246646a48f99289096a0afc40454218aba4044039806f00da50841949431286b415c83b84eb0b062832a18c55d202250be03684e908f228342c1907aa84301cc036922da16a11e485d4491a45a1a6c2488ef6a50712042429282a45b01cca1087d7245a11eca13c4811ff9508624886a6a83f076c4b95419856e3fca9ecc2b727b1503628a850913f9205e40b92d28653057c01280190652043a868c0712819432e8688473219550161f590bea45b01cc0368eeb08e63ba2529c66b25e91c7603684910e3929361dc82aa927f1974486d3f1260d1f5e01480190ca2193c22c449180da00a49f284910e45175e486847b127e1f5c2f28a5d149a294c2ef85d6949b5014506922d276215fa49fc7d70bca24fc52e490d8fae179452e893f121a01cc0368a4d218e11fc2eb4a4d890a175a486c7d70bca2974486893f8a4227aa486c7d70bca29742288a4d0bc2175e3eb85e514ba175c2968515109e283408593cf142e2434531867d25a624fc4028763260d175ea0c806d00e6175c823541988f601b4825c4792095505636c880294af29342fb8a568faf1794039806f0a4e146c28789fd1442140c9e7857d1fc61794037806d0a4e14a43eb885f036e05ac1c189ac8faf149c28d85290a1e217c4fe8a210216285c490867d12a216143eb9306a82316342d4540f8c8a18e4280540d80da0952a04c025003204424d6c8a7038226b2409c0891025501e7af86e69013023440454058cf2285aa00c6cb260545f623d80730baf12148be45d38bae18e42e953ff8ab63f0a9fec07327eb12149f6c47b24d94fae0078466a4a73bdc12c510da4820a0c9294edb832e3b6a881d103236e06548865103832e064488153e98d861a9a9efc6570d594f6e0eb93a0a76319cc9d853d7878a4cf29eac42b0919475e0d591d6a79f19d450b53c583564ee2815d3c52056065483053c5832e06448144edb813e3b6c07e53bd8eca097a7a9c015000a3d4a8d5c5591f81469e1c4897a9d9b0bec766483d907a141c28d89bc907b270c2848a0c8bcb179441e9273234701cc037857f279e15f28ccd1992346283429489bca347144c28b89c2a333213c421850f1095285e039806f097e140241ec66f27891f9e9e383f08bcb468c50b883d277a0e24916806f00e6469c23d81d3231e032c0a7806f00e6469c03891990cfe01fc8d586ef0b6e1f9c2f253bd870a285a41eca17070a468c276922d028e4ef4427883d00e6074c8f881c110514ef61c48a16a45b01cc037806d20b613b486751a380de01cc2818a17018228349e3922d23464f544c993d710960dd41f893bd12754f5e036813b0386074c83c53d580de01b482d838706de212c49d8145277a101c83c51a3942e0e1403780730a064f1c5138a0d142e03044c993d527ae212c1ba83f112760f248d153d780de04ec0e181d3231d4f5603780730a06285c1c48147109548b603780730a06289c060807100da42648cc814710960e1c1ba899307e224ec1e4922ca78f19ac939c6c125e9285e9e3806f00e6140c038926b233a488c27686870cda285c2db9272a78f01cc03793c70d8215fc2be866f279f131c28053c78d12478c9e2c66b0afd4f0e0a29052a78304f48295147a782050c0a49146a783457c09f918aa77f)) (q (ReplayFast.packedGroup 6 0x48343278a56808f1274023929d15193c263ba927e951b2a347a4854b092a1b1c784934b0bee37d42938e56a69737e42938e5ea5770f149f752b385fa3ee41cb4a8d951a4a7634f861b24b523ee05088faa503083c2d64a8d812a4a04546920ca527146c28e8baca50b146c28e8e24a507146c28e8e2e905314742838828a503152c24a80950d8e48340378f08a4fb083c2d45277864650a407d8b88a4b7083c155512583762c02440c0a111013c9605089b8951b27c44fb4a1d8382066a023c49d0a9605bc2ac8691012a011c80f84991e4a287431686390d4e0ee414d85ab24ee32c492d9281151a19e433e927d0bee39647298d6d1a32395c8928df4a5031ecc33b927d0bee394c6b68d191cae37d42ef8062a4fb35bc72a8e5f1bf234742f08062a4ef19bc546ca8d0bee38dc932c50f1be92a366fc850f1c7528763488a8d05e6287292dcdb724af17dc6dc4f25808e12647a4854b0ab212543488f250c5a18e4353829b0b56495c78451258bbe449292bc66f0a36141c919ce03221f17dc7034f378a36141c6d14f2f8a36141c64e4f259e92152c3488ee51e112a363518a8c9e2318642e84a1d8556078450e4f0989fa1c92780cb970bee2e6a772c64d0d4e2a360f68297143b253413e491385ea244a0f3c1e7059609f2489c3b9221d228600e818690eb19ac35d481581ba045a392c51b0a3a141c70441798a36141c585406387822052023c49d0a961564348809504fe0ed40c283a507461a9c31686bb241a193c316801900de01c4039811706c2141424c8913114227c4039807100da018c43a8047269603ec0508724808f3cdc7978f311e4a3ccc76381b5008e0af425880c502f121d6038806f1e223bf47808f0901f60cf443a49f18bee27c2392c07100de01b439288751dca3b5419e8ec8914327dc4508a8d143a03ec2b28f36a35f46bc2fa522f9c9217dc726522d99a217dc66a520d84de030a80fc2cd203e00940614cb1996217dc659513d990633a4a0b8c78a24b17fc892510f883e106c1c181cca1fb02844e985f7138d43466418fd919d13dd664a85f7192132f628d851d19512f7e28e851f15a124762838cbc9227244c2fb891c9323036c5ef4901932224027b7c4c71f5d105e0d884169edb191c8684ecb811e3b2a7b1c0d524190e0602283809ec311ec9414d43835e4da251cc65124ad222e01f910e900312cc9494541897615023ffc2b910010ace06782b2892712ac24947fd836a1ffa3fcc06b0ff91c9601d87f88e47010c445471d8cde43f238bc3b714711c3e1e4931e8e0b0224348808d1ede4b6c7b6808b1ec650fc7b094a91eea18fc31b913c80471a4c01380c104fa00949ac938f00de01b4387870501b201cc38f80290d224e0c39184ab0e3a01c438b82b10d1e008c392858109ce06ac04193e727ee350c1f9511b8d8a446a1cdc2cd073545461dd9150a3b31b0c9594387870e4aea3afc2cb0ebd46a68be896ea34b16e436e51978a9e1924967517d8112022c7bf513d8b72176442b513b8112023425b84c10a7e28ba89cc30d06b144de1c492aaa24f19b4980511b87be4dba87cc3bf26dd43461d483af076a1e82841c6470ba9414e18383b307513d4e21384628dbb3d4c36e504b83b64d3a7a8c675098e15dc27d4f4b8aee046254eca9d153614845554f41994637d407d8ba69db719f427c835c81d703ac9b54ecb80da52ba6e9cab5024d2d6602880db02a6044252ec4c10a9d2836325843313cb165401b49e1885e4af24b0c3f307e20ec4967478383ce1e0a44bc1ed04f9213e33a84fa8f03077c11d46d38e761d0a24fd4150d050a862dc937e81430a84050847b00de01b423c905c892315240c4439b87361e02209c1a5019e3fe2194d3f90eaa4a7214ac06f00e6140c7f193cf0af902861948141054213b405080ef052a104c506852707122882209c07300de140c9ff855d0bca48b428d852114b90a56039806f1096140c2ae884f0bca149c42f40a1865202840a082a100de01b423d9052814301b41508491065201b403793fd20a6034c03890911dc2029c15084a5206a010c24c84a3216e10ac05087131e82104c85881ab20d245f492940a1810e01c403690910182018c01393e30da225840eb909f210609dc13f8295014203248544413a7fa01b4194806f20a60a8406984ed02450cfe9d58122867706cc278812285430ca4037833b054201b4077816903990cee150849f00e6104c19f82a10652127c19d80d3027e01cc038848524661b4c37387111e8249f420381d0867701cc037833a8faf09242d444138826074237cc4831ff90a8624f8073054212148f942a18542069424f832900de01cc0a480cb007a46a424191a500ee129437490f927c6222a150c49f06520524065803d00e6009415089e513c21f5c44b85590946062488186f909062d6437b888b22752d660a480cb007a2d6237cc0c100e601bc89b91a523b2222c06986f90dee49dc9d58f40912f0524065803d00e601b438f80630d4e3bdc30b8897090601dc37386e927c6222c893913d226e0ac424c8f5f2271225e0a4803d2276496c44594330da51f5e039806f0c9e1f5c7a88ffd1e2a034c0cb8edb0886225a4f0c073094a127425394270292032c01e807300da1c7c03186a71dee185c4f082bf1ba6120c940940700ed374e15f81490196) (q (ReplayFast.packedGroup 6 0x1d9c0318d6d1cb22ecc0bb8f7f0ef61f247d28e4880c72b3c658836f090e09742fb87671906079c96d84b917922f745c382fd00c6174c5eb40638b16197c0314bc9890e09742fb8bc927ce338e6c9851d1b111d9e64181e725b609742438e41178e35fc74a80fb04be1d9c3f785d31e6e3a3a1b7ccb1159e0974243836f19c635bc7308bb502ee3dfc3bd87c91f4a3932671cacf19620dbc64181e704ba4f9c671938f17c1365e1e292d325ee3b4a671c48701f62f246714d83a5fa3daa671c4b925b636746cd8d9119c6201496985db0ba6365a671c763060645d493b4bc982ee3dac97e8f7e86df320c0f392db04ba360c5e48e431d223a7407d836f1d36332c2ed85d31d2d332e12f933925a50dbe17e86c7063e1d849fd8ed3077e0f141e78dcf1a5a0ee417a836f083532c6641829b059a4f3a641c2cf279d27d6014804713ea2b3e9c18665887e10c497241ef83de19924fac1e704ba121c65893e713ea2b3c2fb8c8119922db467081771ed61f1c3e587ef0efa3cdc1ca8397282e336c1df83c50c4e0be463b867b192217d41ac83610d560db47a48113159a456a567cc8319962dbc67181770f961cc43be90d1227a0e547ba83bf07721b2c17a841f083606dc1b6819b01ea2b3a671cc8319964fd45b749f58d8647644fa85f71902337c6648b6d19b605dc25c858b0cb23dac3e287c70f961f943f7877d060217d41ca8c770bfa43e24facc8319ba339c6658b6f19c605dc2ed865913e94fd60bb8f6aa7cf1b1c9e782c312994f3e13e80352705205640a881ca71f14742908e1a99df0bec6779306a6ff0f24983930d0d5d4dae1ad936981c606229acc765260d4d3e28e89c2a5671634959534b8382068292dc2f124b54bfe33784faa5f339842838e82a56719b42e741798a3e05e294ec5110a4e37ba8bdc0fb22f5499601b8315235f132c3254fd3899604c47e95019a0323aba8bdc1c1203f4c1c53f83fc8053011c9c1802904de4eb280cc5631d353c662b492609ca70ff498d86829aef17dc6ea4cb38936235a5e0cb9b1bb237846f58db91b9e36ac07d8563088645ea4facf6b25f21a0a4dcd2ff1ee522862fb8cd08d7b19344fa462b9efe07aca14429b8d861af2023c559008e153c08c84b70c6618ec32284cf1372228414d406380c63cda14dc559092a1a4404a84870c562f04659829b0d8e35dc2fb8e531cae1444724429b99661a442ac86a705364d6472985f724ca3922729c5f71c6d32ce34885591f3609746b78e611c7636e41e28ed30efa20841758e4c978302546588a8d269e19960f085a88c57097436191d90d4e1aec35b829b077e17f43328bc10bee16a46b690190c56394a5e0c5a91961247622e85ba8ccb32cc6b78e3b1cb60bf476986650eee1f942c485a91ca9228602389b90ab2153c26786450c7618cc25b811917823c6448e88a09e6f162c2ff85f4923b125404a891d1aef2a348d7934e923b1a442ac8f9b03ce125412e8487257a527c2ec85f7123a35dc2838d89203e0f147534d779aee39ec73a83c50bfe406248ecf371ba9228624a891d151a22848d7c1e126b13c664dc85590a9e191431d8633096e046434884871e32097436191d90d4e1aec35b829b077e17f42d485f72032141c80fcd890c563a8280ccd771cea3b4c2c591ae8c570bf4769858b0cca18aa78cc6910ab204642a786330c8a1b0c353829b0b52247691685f712392f0602389b90ab2153c08c825d203e4a745e08f189af30bc41554bc18d961b1c9a5901925662f046bc8e6f26d20f143ba878b261d4ace9b583c51da61df441082eb25654dae2858d9a9e334a7480f86450c7618cc25b85590d221a9c1dc829b1e314da66bc8e83078a3b4a78cd34b092a3c649acc4990b553c660f38f19241b4af42ea4f1984ba483478c85071b160f14758534f84fa030401b520d9af23a0c1e2920ca6973b946ec529da03e191431d8633096e1b0c94e52b38a163aba94ec5590d22097435386bb0d6e0a6c1df860d0b52483478cc5071b163aa478c8ea2a41b39dc5e08d7901f60bf41c8877725da1edc19091758b46135a78cc2fd0cca162478c501f99aa141c6604f9b87723e6a4dcc5590a9e19243198691076a4e2c4dc86a6a0333a0c2858ec0937309bc4dc4ee58a0e371a4dcc6c7076a26e480c49c38a0e3a024dcc0a11372028441489c2951b115447dc21b0b55228604a88fb006d205640392d280c71f943f6404782de097424e804700c61a7c40a88a10d961b1c361901f151a2e145ea8ee51729407e6b58e511b6a3b967bf83c50eea4fbc3c581f307f20b641554a8d81f64acc6c685211ab9228612e88a10d96323c66a8c7f04ba1b0c3638cd919ae0f1432b83950efa208435785ff19a61634489c49925c9228691689130bee362472488a11799244e7268bd11b16228607d92b2902b025490682978142270a031c0470ab21a4454680630c9e1a9c14d84990b59018e04a901f052e018c24c922d114220544898ee50bee392475285211c2d3b967268bd11d623a8c6c58e1b1bb203ec22183c522e9018e0b78095203e48b414b86bb0cee19cc33a8913245e4a742fb80631d4a385c2a5c5df1d41018e2fb8d891d4a34cc0318dd4852f025480f88750d2215642a5864d0d4e0a5c772866d04d2187294ece1b0a1239ba546c5590d220ed43538047012a) (ReplayFast.packedGroup 6 0x10f44278abd269e50da74bc7d30f49295e1ce8acf1d2e295c01494609d2f295c1ce8029159e515a73bc5f717b539be0308458988317fc32f86ac97db08d4a1c4bc18bf2313a52bc39d159e00a448e839d1782295c5f685fb18ae141c74b8c4097db2fb47514c65806a09da5f6c5071d2e39da5e0c91d073a00a496d8bed01f6319452b867f270600cc010843d0862045c7378bc10bf603ec62b81c10a0e4d6462091b517f139be6f0945528b933be0e0935894af295c63485fb1d71319675d85fb18d524761ce8acf123a00a463285f728a617e462985070d0a30f2632c6c7188717dca29491d873a00a42fb8acf289d20a628e8c528d7b18b431885ce8d6f062441483aa873b156435e86b70c220e7404a8f2501850e7635e855923b200a448e889d18861b0c349864f0d4e0e749e38e6f1c5e142474047df8fbe200a621c5590d861a4c32786a7073a4f1c2fc8c430a1614246154c439886148460f439d8cea3d2c1ce86ba923b00a4a2086bd0052337448e85590d86465c34980951dca3cbc43a88d7073a153c25b80fb23b217ec6328bf90b12199c6774f2f8bf651446344ee58ab21adc3088a6d018524762ac86c30d26247443a88d7073a153c25b86c3232e476407d85f70bf2512462e8bf70ec2162c4bac2fb0cce1b6248ec5f712391ade361869305361adc31d862d12ea153a48ed44f28a5244e2c585ff12391af677289130d79302e2fc8c0a8d7b1af40148f2f25f217e472f52f980523cbc2fc9101a84e39327d5c5ad0b5211547d54f2f987230c42938c1c9dcb00a435e8c0d981a50fc2fd8e54981b30cc5afc5f7186d1af635e8b5f12271b1c97a863912252d7e0148c0d16be1484622c51d17492d7e5f085f916bd1f5e3eb868898330c34608c67b06b9303601485590d7a193ca008c45181a519c6084c0d8ab21af4327940128c631146068c190ab21b1c32794010d0a17e47724c198bf237a2606c0290ab2193ca008c190d8e1a142838c0c988b3cbc07d802928c61af4622910125f2517c36393370d8e17e49988d36a66f198c1e4930726fe1d8c2fe878b266e1872a2fc5f91d5d4be662c8c230d8e142497a866f1875440607d802903824d6497c91010d8e146c97a86710bf23442880c6930a361c94689830d22014be628d85070a3e2fcc60f8f6f155d3116a2f92f918895196337932aa5f317e476086c70d0a4be2622cc6d0d8e141c3428c449e5f00a4a3494651e5e32f43a684c70cde227427d546997d2146c5f254678bf23762a32c5f919a944063279100a8c700a428e8521271e17e4611545f9d6217e462d5101898e46d433e9101113950ce2c6867b28655106a208b5d8bee2d72a20d44117b1180e2fd8c688827180c30080d308251af635e802928be51865ec8b5d8bf62d72a2fc6bd0052515e2fb94418bf22d6a35ec02919ba51042ac8a5728ae1af407d945f0bf631ac5fc93590382315aa2fcebb28bb34f49ac81c11d451af6a2e85fb0d2631a435e8c16a8bb1a4c75c86bd1bc1515ea2a85fb266631a2a2ad3331d71295e52b851d286d514628e8c56a88300a466e94510bee515407d85590bf2318c5fb944126b2070462954558bee51542fc933118c1515636394538bf23182a28c0290bee513e28e944d8bf2314a66ed44b17db2fb42fd8cdca89717dc2fc8beaa8934c1c5fb51cf8cb2473aa23c2fb06394d7e21e935ea8831a4c6098c610d7b0ec435e543f8bee17e4619543d87620c341eb83a8a87319ec89c54378bf6315aa1ac2f305453d4616c82a29cdf142c28e8f511cdd50ce11a85d483c70bcc0f1535987924d62a18c5ff0ecd50be21f8596a84f149c6fc54218a3a2f42994c4cf030a153a8e7c5db0d05465e1f286770d753bc699484d6957b3ae452bc51d1d4527de349830d1fdd27c673785f71cd5128655e882083c7083c151402980520ed40f184a1239d20a60c48ef083c70ed401481e3259e18d44f8449f8972127a0f1c1e3105206224f5c5f71d4920a6019938283c70ed40148095092a15648cb818503c627ac14b8f250ab202541da8495232e06144f5869311ae20a24f8c3b50d2650ca4f5cf8d285e081c15141e380520ed42ac9197030a05bc24a80952842295c0f189eb284d078e1da809513ee27c41da80951f1a50bc15182a703c6025c1d383bf0bee2ecc6db930f1ee21ca43c549f793ee509a52bc559076a1a4c46b94311052295aa19c49d1dee0a9aa18c095005215641da9197030a1254a13542f9f1a00dc05282a6a84f3e3415182a7014a080401b5421876a0bd424e82a6a82b21e47b98962a81b3dcc7c5917c937326e47b554098ab6501e24c84dd098613049c14f898d263e229fec68f0cea192a9fbc1c103722ce29fac6790bb135e61dc8d78a7cf05dc5d3513d8ab644f2892d125172d4f3e99c8e170a5a2ce299cc5270a562c4297ece1b0a562c52732c5651cc94bde1b58356a4ef037408751758a4e1454737515b8d8221d289ec45109b9275e05089d693a702844e950f981de2872868c17703193a5e337838725b64cbc27d850309961b6a747c033004204525ebcbd71cbd32c6264803697af17dc72b4bc98bee3a525c3c5f71d2527d617982aa8ecf198c1e486ae80c719743414047887e4e0a014c0470052018c4fa449f8b16196424f436f83d63b4a031c25d090e2b3c658836f0bee)))) (q (q (ReplayFast.packedGroup 6 0x524aaa6c1e72a9617420f7c1ef04f9552e307827caa930c449a95531aa6237b2a5ec30d2a3d4f0633e94bc85d30aa415582e904f948e61828fee9b6336c428585211b4541168a39073278241128d7c679235d47f60488093259d43de91c90f723f9551e480923b223e0a348ff4431812a10c2aa2c69f0c39550e348954297df0f241e28beeaa8752649055541a5ce15fc2a854b78c7652daa9fc5d32a0a1d12905c4c724155226a829488aa7b10842a8553b80c24b92a9cc1e104f554de1838330886310c401b4d579aae35742908d6a9aaf14746ab553581a6048a9f2c2cd04f9020e9f28082aa6704d41ae5487a90e149c68647658eca0c7229ac7750ff614d41c9552785aa1852636d52718d93f263318fc8a3af13c48eb55319b3e0f046a4552f8a061c92a96c3c507f528dea238a371f9134366838d0d0a3a344aa95c67b2932192a682d50d1a0954a61e28ceca8eb0f041308d46a8e751d4a394d578a4e355aa93cec104c2367aa92c67d235d548e611851d18395486184830b006d52661879498a97f30ac62c851b1871526618880369aab3554584852b1be53556292851d161d34166aa83cf1a09520ea4c9483297e393a531d1b1066a0c2401b4a2794c6291c2af8a269407280c2838a26aa2f19f426583110c955456a8b9497aa2a525aa8fc67d268154760978356aa3719241ac5493a926347aa8cd48d1b5a36ec28d8ddaa91b5234290851d1b49545e7198e630a363acaa8ac5210a3a387a592c3c507212bde1e08af68d932c945998569164d05e60bc86c8aa272cdca88c55f1661543e92f8537239554361e483c519ed542e6e885631bb554263b8881caa0f037c070864a86df50a41e2836eaa070bf417d8cf09287250c969550181ca1402672c68325a6339240ac81527bd0f661ec80c28a1b540ca8085230a1a3822558cab10a4214945574ab1983a14b45584b198a4214b458c4db19b4214546d8431b8636135aa82c6790ba1540e71e8b230a2e37eaa80cb170a122cbaa7fc6db0a0153f605088c2a9f710bc23854f984b2406c12954f786ee232aa7ad4e1065d53ce1e483f8a9e34ed435744a1879212843b354ef87ce184435c54ed8aba1b5aa75c6790c9627962c989e4a9631654a5854e9a87e00da1ccc5690731539e22584e2a9cb12e41ccc80510061f0c94c83990a75538e1b5942b8d9650aaa70c203042200daa6fc3f105aa0b442e954dd8706232aa54c67d2951536e2648fee9bc317e46f054d98f060952a6bcc610bf23ae2a6ac6c30c1a3bb430e54d3a5f64c82a68c5fb0bee31a2194c2af0651533e2fd85f718992d7e2fd8b5ea89b51347515439861a50e489c50158cc212ec2b490150d61533618a9436a9970e2434354c98e1e4c34a234b258ac61594592529f8d264a7ca1b54c786ea1a22a62d31d14ff29fc18f54c386fe2a0aa60c57d09fd045602b81148f431a4c3d046c98d9237bc2898b08a5574aac700850d161d52fe2948dfaa97b132432554bb8bf23932955c5090a462c9a364c50f0a522c621bdc6c906f64aaa48cd2cf12320ea2a5cc65f1c094bc61ed92f0a96f131c90654b590161f8c2de54b1845e1752a54c3712681529e29d855d0d7552960e183fca94719d4a354885825e2212a50c05504a91816327858d0c094c1625c9304a93f08542d6549d889a16aaa4cd4992905526e28e85210a4a2c3aa4cc51f0a463872a4bce51292b149c6fe54939a72146c6894bc197823a6aa48c2fb0cba0d02a46d48d1b69339632c8ce4a91f3a2c25c8e4e997b32f46548cd70a3632d265ed48f197a149c64d548f99421484657548d8a4e3682a43cd170a423432a41cb3f162e146c591529d8142210a392d4870e4a4a74a41548ba8e20e9aa43d48d2916521aa46ce351c9e14546f9548b8a1614847005489a57a174aa43ce1d0a1239c2a41ce3d0a1e37eaa40c52b28ff149c561547d8a223272563cac71586144c64e4ac78a52143c5634cc5a8fa333c2af8cc4a8fb15942b18cb8a8f70ea41d5809328e151de0488093075551d629585110a4e2c2aa39d4730a3214b47005473961e1454593547186260c5401b52f187560ea4049863d25e110761ed841ca8df4e0c254546d858609da978c6c507b64bc41d582cf0d711e861d387a10c9551ae36283db0d7551a611f8688a8cf19ec11a858d0ba14ede9db86aea8c7163495f54618f160ff2506c6731419517e34980370626283297fc4bf25fd517632b865d1a8d51560dd819aa8a71144972544f8a22149c7034c178bf6305a9bfc69326fd39962b18e64a8930f24175535981e606e49ac4029a81200a2a1fc67b0b2a192aa1cc783074d50de96783a9059a09daa13c6510ab650029bfc30d1471394e0e08e52a69f15a473553378a2a39aa991c0ef260d4be62c882050b5146d6260855709b9465e2c882070b513ed633c864a9e5f0dc45f64ee5845e16540f84e558e5e4c8a659c30d07c60e9a567c0ef1fc52af633d8a0c94af07048d6443f8aae13041cec06100ba138a014c39d159e00a21ccd33d02de3ed2014c399087e395401485fb186d247631e85d48dc31b84341443f873a2b3c21f487587e20e9a21fc5f7087d213e18683ae887f0e642fc802918650e661ce8acf14ae1b0c1ce8693109e19343358875270610f421f864b073232ca427c39d14ae247401492db2706) (q (ReplayFast.packedGroup 6 0x194471b85e11bdd56f630780c2aa27183c30e48fd809623f2364c6c92a262d02addc37728553d461d28f470f413c26784878a8a8b0f0493f83f904ba3d4221ec43d0a8a4e0a5f6c3e517d956e679f8f5cab6f09c41d655b590a60a5cabe55b384325042526c20f149956c636088b8ab5f03bc7e15567aace00daad6c0652b59486615d82b7055e4862ad6c06700d6415aad5c3df1f0e4dbaac7c4bf2aa14f7e32886912b1d4dde2b193de888f10a42479377088d3c1625f8fc309ba017c78255a9897e3ebaad3c05f09b956861e78301072143fead395a121fd3c3e1b28f0eab4f065c87f55a5a4ba16dc90d4229857a08a2a8dc63b2a35471e0458089238d52c633c94b122ee00da8d2c4b32349568e2769584a76b0b3c13e529186d608d4129528b8ab6139291bd3b5235948d69189235251216e49485231a51648c42d99236a51716dc2da928aa2c743b48b1819322ad43fe884819121fd56860ca91b2ab3f29cc47181f91249567601f8078a787053c9e1559b81b2048aaccd0cf0a6e4332acbc4010d4d3c1606d8f04ab2700ec03c538781ce04e28a0c301072540fe8a08143207d4b5e1a9834b08313a5e2d291aa85bb076414082dc8e03439486f870121c50c5e01a8033062e10ca5cfc13d21cd2e660c98045013d2a9e5e78aa703862e625c8c0e302691fa602892d68bc716d49c3874b0fd2178a007c00f002a25ca54fcb910386070454f4b9195f606ec5c84aad955a377458381bb173d2ab65568bd503722d02556c1c303822ab2303ce970c0d52161dc82f1054516fe2ed85bea8870ee491cc383285547c60858336a3cb18342e751ab80c2087a789c37f04264674197869f1e2616a28cec6470b5145be1be916ea31f548401b8101066146361d9833486d319c41b48686a2ef164c23485d4a2df084c97c92a30b520ccc21a805f020200da62cc6490c7a13fa61ccc3918b2147c55d51438ca648e2808c56f02fe4e6c3e64f9b9b120f3c6994d8184ba3b4a549c6a509bd280e1db8a0294fb07cc52ec2f70d96504430e85ad0c2a0b4c129825507060b5a513c4cb0a0128861b1933494070d8c787441f87720bd4365841e93b70c047b883c10e4e4fec1c949c78d2246aa367c6630d9e4c7a4d6c0910185028e21584ab00d602340d587072886125c9ee93e3091a4fe40bb80a293270194a42498d836613aca9a495189624e2207fc713119203fa49dc4ab0856117a49bc0d5034605fa248c0e309211c2e01e870a8807103420186a6924306cc6c048fd884e11cc26a84449187271c3c548658aae297242fc0cd00f520ce33086cf05d517963ec92b6881f07440b54023881e19ac06080230ce20fc433785e511860a5c2c1806f00da074442f81651fc6219450188330a2624ec8b0485f80460744207806f00da009400c810f071205aa207c023052e103c293898d052e103c28888fd052e103c293867d0cea40442ae89db126e01c403683c90e1e4eec41082d90f2209544c981f32991103e0118297135a103a423d30d04bd103e4908023052e01cc037806d03a2103c510851310be059407788470cee254498387690fb2161427584e92319211e510829700e601bc423857f231e13b48f84a098782229a4c9d30f10dd24ee4c983c9127527f68ce91e5217125e625981d712f1271e3ba88a6924f05dca16490381f64c1a47ec0a11379229e17e839280470a5c4538023120614ac47e884a92070a5c28888a780460a5c4538921120617943358565124d23f61c1959291870a5c51385650ac62822432c8650aca212a453c68d00462884ac9836b0706254442f811f10be0a5c03780250032229c08781cd037603cc8a1484795261594510440f8cde275a011c63b081e008c20ac55b09b9008e31680a1004611442ad89c70bf63e6c461440f8cde0a5c20789210a3a23f2207c297081e1054037806d004a0064423811713fa05a2423c51d108d27f628e8383108d105614b852b081f19d4808857d0cde0a5c4fe9177081e147c42f440f8cde19f433a867914fa4044316863d004601bc036816502d2101c2078415114e03ec8b783a90a861a9a8bbc0250032045a8b7c95115260304039807113020fcc12f83cf0ec245bc8bb92990b724072acac6470c720d72ac9c07100da0bdc12c55918aae1532205c40b04b1563e2ab86a6a007400c03d558d8d864dbaac5c30107820d02ac4c6cb05ea1872ac3c3bb060a0d9c198525b8772496aac2c13d2b091076362841ca9df1b0ca7754f7876e53da1c0c0c9070154de1d99536a6ab036c9aa4aef82822bba3acc08d0eb14c5e0d19316831f09940c749798b7225e41505585834a54d2a30c053264d0a4e148829328c1560e2c992bcab03014410e4a5587762952abfc1f304ba0a92abed4d50f6555ee07d825eaaf30eec3535577a67e55d6977825e9f073e0c34143e187c2030a20ec3b1083929fe53f952c943f163450f5101a71e4402ab9c563263d55c60478095095155be04880950aa555b609892bf0a0155ae33d82352ad304c41ae435b86b608fc1b05567a9325492ab2c12b06b9558e0978faf0c923f42ab0c63b0c7a03b2aafc455293d557633d82352419556e2c7844f25c955661308ed2aaaf115ca4f49d38bf2274aaaac6470c720d6aaa9c5c90c952b561e28ad4aaa319f40978500aa9f19ec2ea5487a90e) (ReplayFast.packedGroup 6 0x15d43d2934d0302172e4b081390c9218f427d4575885612ac2d7802b08ce139c09c834914ce42e20c0c33906a6412c8318537213105ce21584ab091a1eb49e5847908c1026e38f905b012a41642158091209a12c429b85af091a12c43d693cb09d2119a022c8450e3e01ac04a808f010a024c04880450cda05cc86990c321623d6c2ba904d204e414482d90590a6e12c404d84932b8a417a04dc2b90a6e0e3c3d887af092e1d549ad87071a86060404d80110ffd15d633681730d16434c86181b10b5e01ac04a808f010a00ac04980910aea435481e9071214e12ac1c782b90b961e7c9e593dd27364f447f99009018e422c0ca9079125a41222e5c09521aa10ac25584ed08cd15d60d885af012a00bc00d8093012212c4278857520de42941c782b90b96119c21390c908b21b8c97f8a2a8b97025404990a5011e40ec258806b010a1e7c9e593dd27a23fcc0649089049242ba2bac5af011e02443fc879f273615d48339029071e03646a145758ff21e8c3e892c509e212c40d880930122419406c853726c6172c1e78574a0cf16bc3fc93cb096206c4035808501220ae481893d10192419c12186190ba5430e2d780950122430483590b120aa40c486150d38126024409983ab0d3e4bd2858c095005e020c04884210afe421634e8684a06310ac25585370ff21e7c7ebd45909192406a3a88ea83fb024c84f41738cda0dcc8184045908a16bc38f80bf012a024c0488a972162011433d884f130a08d40b983712a9e26c432383c506c243048509093269212ac21593d909ce3f5a022d0b1108a2a5c2d7871f12aa198c04a808f010a024c048817313620f2481b90c120d642842558045124a0e2c17d813b03fa07cc3b28ecd299228dc06382af23ad07f60228093011e4214acf82f30549011604a90c1085612ac04990a1011e40dc4aa80910632414c1be813310c6415408f84670f3e1e9439d934d27b2424c11f8243210a240402281d903f942c64228a97216242fe33d9030a163255484e8a07136142761e490b0940f023c049907f114a0ee4503507f8126024450a5031846a175432383589fbb024c04883b5075505ce049809106d605cc50ac3b107552156049809107663f72422d3c7219d172e049809120ca414485387f90b96350a418d03120fe0a3484e471f908a20c438f860d10a9251e1c790be90ab024c8518095219a434c2f88a8a906319b4343866d0126428c047912707120dfc1b98947048608fc42a90ad054a421c1408830928f16bc048906d0126428c05f801b005a42542ea81db27b2191c3a193dd128e421c10f827f075a1ffca0249478126428c0ed809120da023c81c80bf050e50643ff838d28092156015837307121b6c4a39056908b00acae390cf2b9a21542ee838507120dcc36d9057108a251e0a281d320ed2156ae6809120da02fc04a802b005a0e141c4837310aa1b6c11d894720ae425419e811f0b6a42fc50a90d307e2247c60095991469433e54585f714e51c7e54b871f012a024453090cf084215642be50cf812241b404a90cf2b3215945228a25098e1552ae6ca830d0e02fc01686710c2a08ecae4d0d30b6a4252ae3ca8100561b1c999894b216a0e2442c86db20ae047c3428a1aab8b02fc9e3874d0c294ace04990a3012a433486985f115164acc53d54f1803e0872859c55b08a242cc7dd54dd806613340c38f5ca92700dc0c2947a91f7115c47d53c98b22081c7dd52858776082c1514ff7878a53c4a964fed878a230ca964c9b8c5e22925efc0d30249089e0eb8226958b19749f894468f731e743dc45678ace24ea20bc4170ca22b147f695c50a5a2f7c0798ba097bf19443298c9a958b105c32886530c9a3fdc5628bdf15953fde20b8ff701f657143288b1b0a4e2c227fbc6510c9a2a727f6c64d0ca6149407b80f516e13f5e9e484669f0b37cc07d8ba49eb306c4a9a4e779cee2f825e1c5f71755105e5e18416998719747c144178ca2193439286a3082e53747c295191fda330c34d82ed1fae18741fb9284882f04ec34d8fed19860bb4a49861d02ae0b3c16982d51eb23f1c7d884171fed330e66180c2a92704ec34d82ed0c3a0b3c16982d51f8e3ec412c8ff7082e05647ac528585aa3fda7d3c6530c9a194465e864f297e07e4654ce57250a3a925ebcca90ca2193c5eb8fa71e9f14847a74bd78ca619343288cbd17ae393c07d8bd297af32a428d864d0c9e19445eb4ca9a9263e9c65454938c9e193432892e99c2e4a146fa4fa78ca238de2fb910097872f0c71b8fa70c9e194432991010bee3d027f6c6a10c9e194400d802f011e4ba422c946e9f4f193c32885210bc23d3e2938e489c6f19343288ca908f2121423f94831c6e330c077869b0c9a1944ae380812b92572cae795cd02ce3d3c1b88247049e524c7d3861d067a52bc7f655cf82c63f7aae6c15b1fbd572e327865116a5572631686330a02056c7f055c799861a6c7748eeb2542030c30782ed0c3932a632686510ca637ec65480fb17592c7e725852b163d571632686510ca632d459180f3176d570e28e8525167557065db80f716e120d632886531069441e308861c9c7b0f243674e378c9a194432991071401330e316863300de01cc2804bc38c9a19443298e37198638f407d8bc2ab7f0bb411882589c6f194c71b8521193a03ec5d14e378c9e))) (q (ReplayFast.packedGroup 6 0xca4124834f0ea612243eb8287116e22f451b88c08faf421c2db907c8913428c2db908c869f1ffc04989771296269c53d88d904c20f04850409b85b610043ff80450146099c05f8615069e026c9594401808a028c1788267012602442008a5b075e1b1c31e86470fad100602280bf05b6028c178885504ce00b411d808f0056006c04883f10652092420093a9021e072c24489a7113e216481581b920811226047809301221d4c41885b72146421c24490469063023c0498091211a41f48218489850e40ac436440185b64472194c0450146099c05f802d04762a0c54090910b6e42d2178c04501460b6c13380930122281c452840105e220c496742db85e6028a133c08f01260244133925b24fa083c12786470c720aa41d6869f0d120b6a133c24b049e0bdc2d486470c72099c34382db817e0fac016823b12aa26c44c28a8107825692133c0bf012602441d783f115064472051c045017e024c04880a304ce251c19482db09120f6c4b0863d26024472244c947065221541df80bf07e21224360892a891302fc016823b011e024c4aa892511c62a0433382fb091207cc12694470ec21db41a085b7221a44b2244c08f0036024412989d9043a05840b184791156440c8b14329811e024c42242db808a028c1338947125a21541c680bf005a08ec1df87b104aa07cc4598955124a238c540866705f6511c244876105b61db449c832891674f1c4594329811e12241948753a07216dc8174489a15a16dc8474329ab5a0254042809301220ca42db908d212e418c8278283055e12ac9e24329ab5a02540498091219a428c836909520ae0adc0ed82830356036446f93f906521d4c244935b0305251e05f808f07d629343ff492d817e00b4133823b01460efc022808f0126215445983db126a23e44d382fb0cce1ec412a88c103e60c743b0876d068216dc8519039050642b2459c267014602fc049809107e22584418c34f0c7a4c0454042678146011432780bf04ce1f343d887ff125a20c41f891c90d96128c98148318ffe0f6c4d888c1150608fc13247cd817e024c04893a70ff219cc4b04267808a163405180bf07ea0fc433991e484cb023c049883104ca40b4140903284cb0a0c14390808147011404a808f012602444bf88b31456255454589b114b61f340998985128e0f0483590a1206e4304855905504ca098413380c901451f3604780931fba1f344719411047e427c81a82832151296e54589b112aa02fc0168a81047628dc4c28fdd14b528de4a383c10b6e424a515d3c7008a02fc4a786150d8e18721a7c0bf0c2a00b411d834f2b91253e363894e8137026c1a78a7a928f024c04890a3128e41b21a7c5b7069d253e2c6866d0baa51a4a08491d84aa504411d48b3923a1b1c459892b94562a0a459ca671eb624ac1e28a9104fe253c7898f6d116607cc51b92ba9edb023c0499546946f198c1e2809503e6093412094c9146e497492f95a52061253e0478093129e098488f923b051a47fc126923e9523299c7ad86c712560f143d88a910e3a28ac3444a91812a006c048857d119a08741c4950f24c124ae4ac892b0f6223aa495c3c11522023c049826124fe447c91d8777051a4bb48ff9447042624aa7adc6c714ce3d6c49880bf005a28ac5418689131619b41e4823b2b4a25da7adc09301220ebc1d5863d0c8e1a7c344824d0b51299e4bf89ab0f624bca515c24d1fe125fe047809320fe4aa4452492d8482504248eca8b14b61ec6047809312fd01163d88044908b0ed415342f187b60bc445247ff817e1ffa3d8c7b1219d1ffe45283ea8ff318f484147cd8ba6024c04883af1eda24723d8c6c7226e1ebe00d821c8f5b0a048724755a1be1684875471f8a3e28022aac24121ed0d4e049809107ca213a022c04506a6433c3609330808b0d4c022855526662a022aac55506a6011438f85b30eaa4ccc3d6862f0bf6238a3d6ca97130a02fc1f789b1078a18548624755a66629ca2aac353008a0c348fe869f0aaa1d549988a728eab0d4c2ee933113b1155618691fd0d3e4cc45404353808a1c7c1a98555069d172e05f8614869f02fc30a834e8aeb0e3c4ae89310792262a1a7c0bf005a08ec04a909701260d3c84d85b314f515562db8a6b0b6e17dc53d435388f24f1c4ec41819fae1f3204dc133017e00b411d80930c2a026c0c0834f0b6e252c54383cf12ed0d3e84685f12135060685085f12189026e05f802d047602548609059212e48c419e894a808b02fc0498091108a011404d863d0cf6258204dc3530302026c08d8045108a1c7c05f809301220d3c32286470a0a258499984ed14490d3e1a981810136046c02288450e3e02fc00d802d0baa1554324834f0a0a537c1f9862f10aa449cacf821f144a13c48454555812617540228845017e02442ba4353808a211405f8095012602441a985cb0aa90d4e42283528b9718ec32286490baa15d611a89608137211404d818106a715fc04a8091098e3d720c0c8450af905ce28d89d88137011442280950126024404d9065214a414485385370301026e04d8845008a02fc0158093012205cc2e58095069242da0c0c0bf012a00ac04980910302537c4b086db02720e1c32485551489060604a80910cf60d241a9954f0c8a15543438a4482e71c7c2d781730a66011442285af0e3e02fc01580930122) (q (ReplayFast.packedGroup 6 0x24c3eb89170fce268c3e682f3104a0a941da81f3113625c40bb93ef25760efc53b87b305e11f9e31787cc8faf103c3e6c8d50bf229c20b2c16d1e8605923d8c23504b11c7e1b38fbc85e300ec17889c90bbe29aa2bac71f0ae91d4e3a9850b0a3a28423a9c9e30a2227ba38fc091012a3d7426386e300761c7633f87248cd3191431d91e48aeb00ec2ba8a35148227042ef8a3b0b1a49f47e54575807617844e0455585e61ec21d5c095012602441d583af0d4a19242a9440f811e024c4f344018ab61144ab8413f803600b409f43ad8d963f02178c03b0bc2176c4e74267a46e1c3a132c6e30056006c088414390c62984371871e827f0bcc10f403b828604fc01d802f257a12fc89e90ce84c719cc2c685d10c9e1a3c3d986c32392504430e823f1e72128c1259597081d050e09f814282e71a4404a80912a79050e5308173140104fe01d802f0e9a519423840a3850e0a0c8b5404585e6187201dc13f00764ccc1b2830514aa447201dc263027e215405f802d0476026c1f5803b130a25744bb837f1506262c2ba95a4807704fc04d8263008a01d401d89b10146269a04dc855229d00ee13180bf005a08ec09f88550266011403a83f507d600ec0518955078209941be886304ce026c2db91a10286074c8f44267827e084c1d68a7284cb02fc09f8263005a08ec022807504ae084c10582f0814702fc42a83eb005a08ec04a809301220dfc541825704ce082c2aa86c70d1219bc38e85810c2a48d4051927b0a6e0994466403b817e04fc42a83f507d6098c016823b008a01d4540894b06fe0f0412b803b041623641308a7a84c704fc131832986fe1a2a133c26725a224d2133c5750782256201dc08f012600ea131c5af027e2154022808f01262614131895504ce174c16d8329114a238c3ff89b107822a2c130803ba23e00ec0628095012649247aa92468653023c049820b14aa090c15242db8c7a191c2e74267827e098c42a808f0126279c4aa8985114a238c4d885fd0c1a2a2c54b82612b424dcc3b3426386ca0c1452a8a1f05e104fe022813f223a011409f82630c5e26c2131c263008a04fc4928075011e024c19482db05e620943d882a50d3e29cc30e826715020eb62ee89d884cf22ac4c283f5017e19ec11a860d0ff209641f7835b06e23c1c133886285e3442c4714263808a04fc1788045027e0eb41318401076a4472200c92512aa26c405f808f0056006c049898507d60f0420082a503e622ac9f78177148a1b8c500811703a203ec8f5916088030f0449288e31eda07cca238a8b0ec209849fd927e875b2094194434fa7f65562194c045027e4472131c045027e4b0a0a4c3b90762229209fc40104c64ccc1948389075a02fc0e587e7003600ac08786db01220d3c9e386690ea604fc0a4917e8ea721a41e488368cd302448c08827027e20b21a7c095011e0214048834f21b645648aa91572296031401d82b9034e11f42558992875b00ac999832907121b6c131840100ea210447c802b0036024408781cb10fe03cc81f914a86534ccc1318401017e0244541832907e20eb44ae89b5126a0f3c8e543ad8d16100405f933315060fc4194826300ea024c01680910476096412b82d903e60eb41798615014615542ba8901131515d61e283c9126115568ea85b723810eb648d8555150d098e20083ad27520e241319333136a0ca44ae80bf07de24d434383cf0cde1c742c089971e32266a131c0bf075a4ea4200838906520fbc131857511e60f14343866f0e3a16044838f19121515d613183ad00ea4ccc05f93a908020e2419483ef012a024c01686870cda19bc38e823b0c2a160412c825705b207cc2aa80a3246215d4766927b0a6e24f22aac97712960f14766426388020eb49d4838904c60ca605f809301220ca41f883af075618f434f86888653024c0488329109d098e1c493a9080202fc1f793331316019404a808f010a024c09989590782497c92e919b247e44ac23e84ab085606ac06c80c50076400c131899289130bf453f43ad8802072c1d64401817e024c048932f2602281c31e866b12c10eb600d802b021e0eb40a68488875b006c015810f017e4f1c24484010aaa22bc43f93330db621dc1f883c907591556047802b0122051c0a7866922be0dcc36d4489a78e02fc0478091105a21a4999868d106e0fc442083c907991006015932f070a1b6c8a3434f812622248ae834f22890eb6047889122c245241a7c14310590ca633880bf15061a241f7869f03f9099e0498091037203cc0e5914b22ba0e3c8b0409b80ca025404780850126024490891c1223248ac8ca922923f60764062803b01b211f42159002808b026c999804484cb25ac1308a4083fb0c348fe40a3869e16d42d99212808b011419487b10146026c0498a8b1502238c0fe8265130a0984244826706e2093416b85ac84cb028c19483ad013507f602283290f62238c54580a301360eb44c282610802099411f81fc8803023c04982470aa90eb60498091109e0c341a995272a8a4b3a1a7d24f0b6e4852194c09b26660bc6179911c85b7024c048830d0759099e90785b72481028e04d94330089026e02280a30136099c125941084cf0bdc1339411047a1f32133d4110f6609244a789551362427454b409b8146011405f808f012600b411d826705b60bc420087ff0136) (ReplayFast.packedGroup 6 0x75642f80050445049603490d901a2139c80b8124830701a486c80d10066060c16282c70586438487490e3257a4afc27385af262606b655a904a830700ac3fa417b8bc64382073d01700fd0396390940b03b60cf41114069950a034401980e321b6022453f81ad02f643d416482d5059e0b4c87290e921c643843c3838f00d2039407390ed0b9a43c454390ef1a8612b49cc40e794fe05ec87a82d321c20b3c87181db150a039c50380bc81cf29fc0bd90f505a6438403480e321b60b5487482cf21c60e3c16490e50f0e06b40448a8501a200cc3a1940b27362a5c9e840e594fe05ec87a82d321c20b3c87181db059243943c382d521d2038c86d80e701ca2a1477f8efd0b5e17048768ad50b4e02f20bdca7f02f6439416182c521c643840c1874303aa16bc9ec41d583061d0c53f817b21ca0b1487082c321c6076c4b58a7f02f6439416290e101c6436c16390e90586438c1c780e5075e17f4019847125ba3d9c87890f30d5616d46cc418381c6436c53f817b21ca0b1c87482c321c60e3c16290e103b606b454280d100664f749cd826d030617c4548417b82f643b40ea90e114fe00cc11992be82f7075487087ad204a019407190db14fe0b448748787035a022454284b31e424e944ae83f507ee43740bd90e692bb1e1c17147ad81c6436c53f81d521c20b4487482cb21c60e3c874813721ba0fdc3c382dd0482437a0eac787035a038c86d808903aa43c425a87ad204a25843c393db12b91eb60d687ad090a43ca3d6c7ad21e5075601981d509663cd487641d580d21e1c0d680e321b602245428f21274a075487489b5204a04dc15990dc936b06b403480e321b6022454293d100663cd4876847b136907563c381d521e506b653f80e321b62a14012802b015602e40d181ad21ba43a4a57813705a243d481290e115ae43b4574c47b23492b5e1e890f295ab06b454280d100660e3c4ea8a97830612ac548c533270643ba543d18508e1173627c84708b8b17142e6864a950b0ab453fc025263129ee2e1955294ef032c0a7807894cf1d2c9cf87a70dce1184003807c939f0cf46e9822892e34d3482547ad857e23023c3c0cf019a437409b902485c70ad41714755819e4e82232c4f108c9178e12190e687a301cc01d80c3200e0ab416882c721c6438487281db12e202f4066874b0f0e3b8c2f889cf21dd074e1228418826f04dc0b1c24721cd04de2f190f3007601b409b94ab21c504de87090f30eaa43b42db85e314ee43ac23f803b00da030c16a90e902c61eb49ec90d90e961e9c7a984e7026e2e4419c90db03a60fd41e847ad867a15c43a587a709da3d4a3aad0e10bc6299c87181db21e629dc0b1901b043a437c3aa802100724afc2d793d90e861cec87381ff049e1eb22f1c5e314ef058c16b45e3a1e6438487a90eb08fe272486f87550bc5049e76b812694e3120c535d2bf085e43aa533c06d295925c601d85b512e100460d88067067a002c9e8940328160044115400b801600349df4a5b8116076c9d04a4d855a0b1416390e121d2076c19e822b156a4d8a300d0f5096612d425790ed21e243bc96d93ff0aee1d34a8a86011483440451dce2f1d5e146c72f49e3855e278a472c8e500f528d62028c0092c316d4879495d9392437a009c013002a048c55a80bc8f4b4a5c4ae90ef093243aa1a6c7a30f4a4b149a68123002202f21a5c08b05724f420b6c16d068b0564873416d825e01bc09d83391dfe3bf44b0902502da0d2c1a6834521c228d48768a3788764af251ac0af017611ec25584b321de43d404a80c3059e438c0ed822311ca01fa515c4331fe9281e2db90f282c7058c87349e7a1ca093c87349e385020b7a4eac08b283d26d62dc84b32796502c230801505410e7ea57839b807643ca13ac54925b507562da81d50116022400690e321b6399c1d182cd04fe09e20eac2b100d225cc9ed93b903aa076c86f827f21c60e6c5428275073e50da460c5b5136a23024e7c0730b6a401c87181db27b2399c9cf82810dce437c24c90eb1e9a40944e4c24d21cd26d6000800d1e35269e2a493829337436480b9000932f1ad4a93497f847e439a4bbc47b204925c6a5790f492d70a84876496182b6439a4aec5b9084e12cc23349599f72229a4a7c67707ca0ecca1c494ba906251e6aa949b0a5a149c58d493d8a4a14ac724493985e64a1249acdd50a3a36da2dfd1cf0fbe16fa424d0ff109124b6492892d0bf624c66a08de507823652496c5fb125724ac68083cf1aa124ae1e483c519e524964928bf117fa0f3c60d492597de2fec1e08c06923722bc57b8b06915f22bc5744917a0e6051c8c5490ba786477a483cd052a61240667f83cf1a9d16fe2c485be91e736ec5ce80fb192d23365588c38918f52647e847f1818a1fc2462c05f022d230615f9444855304fc15448b7916e16d42db9012916f3ecc2d98fa89167016cae5460985761822457cad515ad227e1e283c919e122462be817301852226074818690ff13542398b0890ef16846fa486d879254a242ccd211ae60f046de48459942097c6ae46618cc252e2420c671298d20c67e081128fcf00d422c42f183824cfa131c58d0c1a476433982630b9d00ee1788555007610043e687d70a42231a3ebc5f922011f3646285f913a915d625f8fb485e300ec17885e10bee2752178c575011e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x437c4c389e30be21d6c87786eb09323d34875403f80e2049c8794013a1ca004c87940158e7e1bba009c17b002600ec2da85b721ea43b416487f4802702b4812807f00de01c403990d900264384876847d024204944a4833d21d2439c12490df03ae00fc03d86e70f3a4e7c00a80bd21ea02ec51a846521e1049603f80ad204a01cc876847d00e2438403780130672049486f824921cd0486056902500fe01cc876847d00e2438403780130ff2048419c867b06ba092486f8125844e00fc4724121a1ce01fc090807300e2174c0608a35080a47641f84121815a409403890e100de004c87482bd00e901fe09490f5007602b4812812502c643842e986f50186438c09082c727b243a43a3939f0f0a1f44373807f015a1214812416380763fea092c17b025243d401d80ad204a0afc37a80c321c6048416393d921d21d1c9cf87850fa21b9c09290ed096604da092c0ad204a29c4056902500ff01fc09d8125202d04de23e86dc825300ec95340ad93ce272487980ad21ea00ec03680c321be058c87982ad0f0e04dc86e85b503ae02f4733940b05021d6c87182b3059a43a2056d0f3007601b4061878705b204dc86e806905a60b3c16a90e121c643a41fb89c921be094c38082dd031e0ce419e90d902b61b6a00ad39f0f3a0a8400a8fea81570ac43c380690dd6502c03f81d50276171c80b4075a1b206c44cd4013807601d409087f521da4364276901721b200ec03a81210fea43b423e80af015602b4061807121c216dc009834d08c10486812878721ca02bc03482c9058a0b0c87a90e121c616d49ec874b0f4e0484876847d1002299c273813b026a405a090d0250f0e439416290e1059243d42da82c321c64f643a387d10f0a0b1c87480cb21ba04841a2812580d204d436d84e709f20ce487886ab26ca1ff41ea838d0a660492090d0d9202e1e1c87282c521c20b1c874833d059243d42da82c321c64f649cf86e70e8e4b1405589cf0242139c001807d0906278487541278076030a092d35321b504762c183f703910396999894a80d300cc08e90ed01ca436c03484b1095643c44d390ee81a3281c007406994fe049c09290e1023a43b403490d9150a03440d690f50b72004487482cd21c64f643a587a70f490346093812521c20474876806921b20344055878721ca060c16482c3025243d487187190b7225c20d6c127024a438403490d9150a034416a82cf21d2438c0d8833d1479049609290f114fe0b2c87182d321ea022c54282c521ca1e1c03490d900ce0b4487481b10e0e125c0d993d1275603440d690dd04463fe43f98b9f048e4092111c4e70af106ce07290db023a43b42998549092643ba0d6c06921b2047487684ed026e409453f82c521ca1e1c03490d905a243a40d882cb21c6022c5428222824f0474876806909da4362092c12521c20b6c09290e1024e1e1c87282c514fd049e874811d21da034403490d9024e24849d5812521c206cc2788067150a500c1a590e30596101a093c12521c201a486c81b3023a43b42788a850672178c87290e70f0e091c11f81ad204a437c01f807b0de2049c4c987a70b5e4faa0d6c24712ed049613690e5023a43b409290f50b7229fc08e90ed00d2436406882c3058e438c874833d035a2482203c0e521b600cc018808b011a438c20390ee824b09b409290e484db01a486c81b3023a43b4278826d204a04dc86e88e721e517362dc800e84db1e1c03490d90366047487684f101ca436c54280330062003c2dc90f504da022c04690e321de0b3c203c27d030a4e0a136c06921b22a140d9811d21da13c4111c0d1202e3fe2007cf65001e119a072c0e5044643d4092c02500564a9a072d0e514fe1e1c11190f5024a438403490d9035604748768a8501a200cc16a82cf21d2438c19e838f01ca2a5c1364223824a438403490d9035604748768a850b7212cc53f840721ca1e1c111833d0f5a43a2203ca7f023a43b409290e10b7201a486c82c321c613b45264223823a43b4259806921b206ac5428089024a43842dc8818824b00ac09287871ff64392092c40700d243640d58089023a43b4542812521ea439c12390f3204a16cca3c4125811201a486c81ab150a0494203811d21da034401882d304760ce41114407823a43b4012802b096643d416980c285b70b4453f426d823a43b403490d9011206ac0688a85044713b4a01412580d204740b7812505a629fa092d56105b6173c32280ec823b09b408e90e1046629fa08ec743204a09b42d78125067201a486c833d0b9a43a487380ab034a06ac08e90dd21b6101c7c090e327b24e7c37382228b9b00ac03490d9024a0cf48748a8504da16bc2e687f50f5b0b1c16690e521c61e1c4ea4743824a01a486c87ad04da173403490d9026e43740d28a7f0b5e0b1c11982cd21ca4384871878714b517362e69025024a01a486c87430f5b43a419e816382c643823a1c26d0066009401580c305aa180495e45cd80d2405c2e680af0445173601980d1017201a486c86e70e22048c2d3c4e72579060e03490d9004a00ac0c1426d80664afa0c1ceed21d23fec19e90e0824f2a143a090e30116264a092c06921b22a14019801d257a4afc27385af024a409409b8a7f21ba08740d282330276049c8704125830643943c38033257a01a480b8125258a1bb4111cec521e5) (ReplayFast.packedGroup 6 0x4dc48cc8f62918312fcac88188915f0174993485f8356566a41ec1612b0101ee06e807a9033042c7e147f38bb638a23f3c7f30fce339a3f9c6c716de1a14660932b0fe6325466a866b0ce233a463c88018aca1f4220ec38308391fce3f987e78fce3352385c70b2b111ff6306911a8ff31a3c9f447f38d1a339a3f3c527194d1f460e08266878f0c041e347b984e24b3a3d6c23525ed1e960bb83c509251e1e22891c88f0b0ee43658f7885a30b443a083a68eb31f9c10f419b81f6066a3abd24522660a0c92c474b8bee305a3a3c58b0bfe16f23a1c59504f91cfe15582a5076a4ed2385c3b9295e50aa383c7070a2a2c62383c7070a3214946f747079612142c585417982f24aac6f98b1b0a2e38d2380c37106ca044a378c66f29950c8617e8320871f483c1c7921a85a30b4411d46eb82ee06e41e0933f1f16450236ec5f7185105ee1ef817a8db74c541a046d787ae0c347db4601877e45022f1c3010ff5175e2bb8f6e86370c0c18d87fa8b9f195c17e94290eca1d842c186d68b9b0dd48f145c7878a0baa2d5ce331c3e14447054571829635ea2a1c1630b2e4bac00f810e808b1b1c02244b18bb619649f944978d8a106c95386b889274cf4232c81b0eea1f0c9a1446380be3a3c22c4461812e0a0c87b445f85a20faa203c031006a3eac22c440580be0d521abc15706ad0f56258858309d2117c3dc852e87a3312c35d40af8f3e1ba422f80af00f10e7e1e083cf1b5d0e6e25685830add0e6606a870a86df12b48064367845a547a1a7c0e11961074e0e992f683670dc40d9434d84d2549c1d3434b860a450ca74434587724f7a171cf3f25cd0b767cb82190b550496352812514320cd2104c4cf099a08220d9c679046a4d04a8e812f0c92190c31a86470a0211a4061952b058e02040d9825085b719d436186b881d70e8c07542cb8ab6235a15fc20d13e90ace25f84c32ab90a8636182ed220d09b6a23930d0ecd08a61dd95210669089e22984e084470edc7ea4217876e280c02e8a2083af0c141b381070665075618283671f6d06b634784bf1f86563c26e8109020611a4a4c8a0c82db05b432c8e870f661974694816d07d228c414b80c282db05b432b81ad1d2a17dc74e41c98b2611a42e741b380ba014c0b441ad8cae1974698865928ce3a620c7c30506ce547a0b6c65b0cb2197432b86230caa05b45238e691a623a64525818f199e3a740d6864f0b1a50448e481f300c208d401f820522ee314401b94990262549418e835b0d261d841df834f1b0d06c69319243071e474a0d6c6571791063e32e86571a620d9432b86591d32183c32e8d311496195418282351df60d720c1c3bb04163c3a0b6c60d02d905ee1db830514060d8ca0e841a82db19647434163806600840874159ab862c7a008c011225244541409120826f0c34aa44129a786245a093c4bf22790496227845709b6298a090c6910ab20476329957881cf269427040d189760e6205ec5f9187502ee9f0952d019e4f6c4ea836e815b0d0c275931e815717dc6c5407f8bf6316a03bc217021a0cd203ac69d00e74de425440698c8e18e41ac403f841e504201cc0dd0311004e457891b07920f3c5754011802248f4143920680230a341419200800f0edc5104005860e4632001c005000643b40398013007e438415880ad204a1e1c032800721e600ec06182cf21c6022c00893d113aa1bac2d78f4d14d50046003800321da01cc879803b01860b540084007a1e6001c877808d21ea000c8768005002600fc87082b1015a40943c380650b6a0f4487480110eb23d7c40c83c90eae0b8a008d0e9036206d486c90f11dbe13e43d9857e800f000c876889d0b5e00fc00190ed002643d400390e9000a438415880ad204a1e1c3a284e70022436427c90f1036a43cc24288c0800f000c8768005015a2b5c8124005800643b40398013007e438415880ad204a1e1c0028075202e43a480390e3000e00e487a92a121d6010403b86e721e64e7c2da93d88073000c876800721ea12bc87786010e89001e009803f21c20ac43c380ad204a001403a90e9000643b4039839e800b000c8768073015a4094009803f21c201a477f8efd000a1b6c09a833909ea13e487884b5095a43d487790f3073610dc9d68485059e438c2b8939f0dce217c7a6803921d6526455e92a0800b02e400190ed015a4094009803f21c21e1c034813b02da04e427c90f1096a43d4879839b090a3b9c05590e90e6e439c0ac811d21b9000e03480070172000c00284e7026a05b409c4007807e43845038013056202b4812878708f61b72002c00300de001c255800521dd001e009803f21c20ac43c380d0800b02b481293ad08f6004c01f90e1056202b48128787234a43d487982cf0b6e438c9ec874b273e1e9c3738463000e217a001c45b002600fc87082b1015a40943c390d9000a16bc03f90f521e600ec23e8137096243c4276800321d21ad4a57857f281e20f2001c33d04521d1c9cf92c50dce4c4c001885e80ff02b48128013007e4384158878715d1001686c8013007e438415880ad204a1e1c032807f21ea16e425985cd10ae25cc40c87a9000a047c2eb407f802600fc87080ad204a1e1c87985b708fa01fc87193d9273e1b9c073407f939652b203dc543031100fe01f82cb21c60b4c87a80130f0e02b481290f312fe)) (q (ReplayFast.packedGroup 6 0x21ec3c687890f1e050442f87710fb21c4c38c871b06824f749a687bf056e076c13585ed0db2134c27393d90bbe16142974049860219741e081dd0eea450498b80d524fe1d8c33f814b03220c6c1a187710f1a0fe406782af05be1d6c3ae870d0e72071c28e8b6701fa0124a23431b8322052c06a808b0ec6019cac28d4d0e26232439d8d7b197a511c02481d903fe1b4407e859d097a0c6a0eec3c1060219740ee40bb87820c0432e84e704fe02ec0eec76f0f160d041a183fb149a0fe205dc11901de1a942738fc30aba02ec1e083010cba0eec351827f0eea49fc8a080d5262e07741fd887b0f1a1e2408d814110be1dc462c92b90e260d049ee939b056e076c13585ed0a6a1b640bf84b727fa2c720eec3c10eea450407786a51f8619742c181911762134c5cc40bb87820c04273827f01764f5c13393bb0d9e206c06795850eea1c6493f93a5055e0b7a05dc11901de1a947e183bb03ba16c42e78e3f13da2ec40bb856d0ad628243ba80ba8b9f15741e085cf0ac6160c0f98cc310f6167c08d8e41257216a22d8ccaf0ac632b20eec3010cba04641dd851d09a62e7c6638b6b121e05dc2b6856b282e1ddc3ba88070ee21f943c592d325c607742d894f30eaa54b25cfc1190cba03ec5e288930ada15ac5cc80bb87821dbc3c5880510365244a7992d30ece0ac42da80ba97331dd42f1927f0bda2f425c4c7750ee2279c1a04b878602206c40e87750ee20d044f383428247083c17985ad0c3a465c252873e81b319741e0830125b20c7c3b087630eda4fec3c5949122820fec1fc82b1262e03640a280cf1e52048a55acc85156a2e2a5bec3c119852dbe0bb8b6e96f70fbcab14b6f9c8a03ec6664b1f87f64c6c9694b1d9c8e03ec6674827904e22aa51dc25d14752c66666933f16e12c2e7cb8ae8960f364c2fb8d9a81db04c40764ae9aa2e28e40878ae929312bde6d385f71b552bbe0b6933a95d74afca074ae9885e563a56bc17714cf03ec5334ad58bde36e255ec17709722c748a0449382ee124a463c0bf2932231a55ac0fb1ae129c6100820d006d231e33e939d118d29ae53595c101ea03cc65a4a6b96462aac07d8ad0949703b44f2488583d2221251dc2d9054928d61e0914091130704a96470f9d62147473045c1995217dc51d411987720ed41dd870f0232292c33e84c7025e140435285c125ce227434f8a6b146a55bc7c6861d0c1e22422e0ca6b0cfa131c35186990d3e222421d92bf14e21704a11861c952f2ce42fb8b3c952317dc6fc4a8786e6478a525c70f14961a7c543837312952a1e8f1894a8233131c352870f076a04647a49204950b33445b681c1192129c635186990b8a0d82535c6a51419299eaba819a94c717f40224a3d9aee3762498cd730a3a367a387ca4b07760ed41dc89310e1e28f43528a0d28ca32f417d8a6b14c6299c18f4a6394c65452535cd571ae1299e07d92931709296e54287e6947b5194a8c470f92620ed4525870f147a0f3c18084c7136a00fc5338639257e503c52d84fa94cf49f43874a5b8aba046c3674a3d8d4a2834a3295149263292c34f8685290d1c3e52583bb076a29ac51e870f14b617dc69b83b50776292c5358a3d0e1e296c2fb87e716fa347434f851d12621a1467b4a5b9a322dec63b8cf31a6624c607d89308e1f28f453583bb04fe139c53385f714e21574387881b103a20843b187710f22296c66887d116d929c635283b514960464538946513e9299e52584c709ce0eec1da86a504fe1f9c17d8a63063e2a145388a670a9d2a165c480fb1add28f61dc8a85147a3c02542c3b907763dd251eca6b0d4a0ed45068a4b098e0ee4542854f0aba2a1c17d8a3d0bee36e46a980fb079e2a4251ec2fb125628f4548d32d263d2a1653583b9150a2a1e68085f71a052a161da83b914e235442fb8d5294e30ed40b786a5136a0f3ca0b877d10424c7c2ae84fc94d71a941da83b9141a29ac6f285f71bd529ae35283b5141a292c1dd83b914d617dc4958e5917ba33846a080fb260e1d8c3c583fb03823a9a535c6a5076a292c5068eb11cc2519428e8ec0941b131c2bb8a0d1e95299e2ae870f103a20843b8879114b5298e1e486630d3e1d843b192990f161abc1fc85fd05b2187252dc2fb07923f249dd83fb25c60c7c526d585019e0ac47944a4b876a131ca0495b927fd0af62fb87e685730af415c920e942f008c50b44fd898e04647a484fc908f211c9eb4a47832254b251ecb9701f636da498c1c1091124ae4958930946b008c8d14a218d3e1a1250cca1d1f16281a506c6751e9213fa503c3c5114d27d66718d6c93cf45041c8885f156a4f62321c6470c7a190c32481ed2a99154e0c3855293c70f3c17549d5970e3a6a4e7c5f71c3527362fb8e849397040c084803693933a142fb8e888e8f197c3a34609895e18222bac6510ae926d624a94dc9337031c5cc49618c8a25824aec95d0f65264e25593d4868b1b2c1a2499186ea27324c6c3890d15072633c81c880ef0eec03b49878ab6539a3f4c1530fd107960f28e9692ff0314ac949778cf245da4b9c141131925462748950926f064449b49718aae3e4a4b5c06d28c10e860698aee81d303a41d04961899a52da4aed3b129a9252600e89908e0f1a44905450d8e0e1432490c3b125e1246e2c79462922f0c3ca1f48e79bfe38542b28e0c91cb) (q (ReplayFast.packedGroup 6 0x332c6ee40f189ba4a84ac740a1854a005407c82fd0092046434f825f0ec24bec9fd80f10a4e0284665933b0c4219540b6817707263dfc29d853f077e15742f786bb1d61028608c8049002a03e415280f10a4e097c3b093fb22fa1d8c3c59299014209fc27380d90d4a00ec2ef85e10a4214b434083c312ba0cf44238489140e0f149f086af035206f40bb8ed3055e12d451693b887873a847258d351676465c158433d9a762d040d98eac81e30a9407885270a422ec2078c015009203e415280a104fe139c06c82fd0d4a1a8c19e889501e22de4665933b17aa19642968bcf035a2a8a19ec527054b005407c80490232139c1dd86a50d461a6413f82a5067a036425e84d3097e097c3b1878b1102220c5ba852f263a0f0c54d452f91020efc44184bf0a563f0c26e85cf1535134e25f825f0ec61e2c3b4872f0d4a1a8c34c930f05e20efc4df89c11a1614ac7e184dd0b9e2c3225ec015009203e419e825f0ed21cbc152811909a60bc425e44d3854a14745d044bd8d3e147412f87630f161da43ec8baf03824c3c44483bf0b62391a19ec3b9067a2bda1e1d58f056213742178917257d0cf608c83b9054a005407c8049024e14746d9825f0ed21cbc3b093fb25f614745c78177267e3dfc56a83178b0614f2152c3b91b4a03e408c82a5174a05dc70642a5854a046470642a5802a012407c825f0ec24fec17e8393077e281c7bf92fb0d3e387c33a86bb0aba14f42f78e1a81f30ed407c82a5015702ac6c442a5824e0ed46ab40f9876a355c1da83b901f20a92158c4bf1f86563c4e5842f09b90a962938d4a81f30ed407c8527170103e629382a505e61a947e183b5077614ac2938aed0206285c25f84dd00be070400a80490d461a6407c930f0f161e343b18807260e0c7c19186230d06167c6768b0b1abd0a961da895e81f30efc25f86a509ba3f0c1da801500920eec35186990b9e03e40d08097037e19d40eec86d1acd06fe08183bb076a1a8c34c8317115e272c0f682a481f31cac976930719d900561dd83b5002a31fc2938c7c802b0eec0ee84d302320eec00a8cc702ee24441dc8c8f052e15b409d804909ce1a94351869904fe134425f8fc30206137408480f9037e06f419e876f0f1620141fc84bd15d231d432e830106821a0c15883c30a5e0b7c9d287bc897b244414b8f9713ca33448e78cd2867b1dd43e19141072631d431486df1f5d06fe72a933e81f3244414b83bf0782173c63a401582320eec00a8527193d00562b684d302320eec1dc80490d3e03e40e080150a3a322200ac69f07720ed41dd804909a615b408c80f90b06070447c88f5037e05dc09d86a50d461a6413f84bf1f86040c26e9353097a0efc2e78c6f079e326433a8317139622bc0f4833d0a023c143f491bb237e41a4293888b002a567219ec6a3097e1a6433a83b9077623e42b686a51f8623d426e83bf0b9e0ed418b89cb0d3e1aec35c8c6f0232040c9a9845b259a465c648833d0c1a324a19ec65d0bb616fc19e91868b9f042425f867d2b1e2ba42178647110a272a25ec4bf0d4a15b426e8fc302120ee41dd88f911ea134c0bb86a30d32124c64c86750b9e140421789cb03d212f46379499295112f626981770cba45043bb8807097a1a0a2e7c11b025e3c0c63740f982ee4cfc39387310e5e4fec3ee878f0a3a03e464485850aba158cad48c9918de19d430086ba81f322241fd83bf078244c407c95a9254a31ea07ccc71063603e22b6c4d302320eec1dc8049076a1a7c2b68abf15922b2c560817703822874398872f0fba1e3c44483fb15a60efc2d8c67522621aea2b6c3bb076a15b42958c7e8adb134c08c83bb0772012434f852b191e331c0dc86eb02ee4cfc63a87270e5e19f497d93fb0f1e0feca9683bf19b21aec2ae853b0a7a18a41cb85358bde1f9a269c3bb16d6149c5b244bd87760ee464385e10bbe324401f8c92878717842ef8cd1007e334a024c0bb077601240eec67f197903e665b83c50b62124a024c0ef0d4a3f0c1dc8049291903c62f085df179a00fc5e740498d4a03bc2698fc303ba012433f8119290e04bc29a8f850a4238fc5d8817701e215b42b540f18a6a1a9407784d31f863e142908bb101e203e40ee80490cfe521c097867d0d3e0efc1e283c32a2a4dbc25e856d836e0dc40b344bd84fe046471f89e913da2ec40bb869f0d7615742b682fd033a025c2e783fd0f161d8c3ba87c30979173e16c869f0d7615745d881191c7e05dc1da86a30d32173c7bf862b0ef607cc3e482a50a760b3c25b88968b9f0b6412e82a503e650a43b092fb0a7a17bc726456d85fa1cac39392ed25f64fec25ed4290a7614f41cb84bd0bde076436a4535809219fc35280ef1f86521c33e811903ba0bf434f827f0a3a149c5d08df101f207040bb8fed2a2a15ac1df83c30d7615742b683fd0b9e3dc4988872b0e4e1884976880725f64fec34194290a7a0e5c29a85ef0e79173e16c855d174204646f8817705fa025c2c287d50ec61dd4a14957f072d15b60e093088ad7230c1fd45359376176c4ae8df689a703bc33f86a51f86252a18dc67d0d75077635283b503b9012635283b5009207760778fc31aad01261dc804901de19fc3528fc32a3105062b1849281771a94ad7404981760f04180865d01de139c1dd86a504fe3f0c0ee877524fe45040248cc307f6) (ReplayFast.packedGroup 6 0x1b1c7f846ff8cea4d5a375c59103be16a236fc1e7054514ee662853b198d1b6e365861c8db33a4c2b18ea485030a0488846d5809a0aaa368cdb11b9214246dd4681810e02348824655812216c401c464182ee4052311c85507dd18061da83a68bdf19f4280940f0c8219242f245eda52a138a2f2d3c12acd173e03584b3279916fe4e584e08893135402584488b631a44325856d899e133401b42b78c8a292a135c04d054d076e0ed82b704d515ae1dd914c8ac34ae4a82453b99b215a465d4535a69e3a9a297c5630abe382a26bc6511de5134e1d883a6878700a44b843938a4214746114321898e13fa051c0a300050c6e963885e854b139ca398e1d0a262c5a0f5c99328b624ea0dfd473165e38242948e70837b18f432385d082335344a6b40f988a24a0205dd13d0c8a3eea026ca21002a013473b80a18d3e048a026c015023228841c980bb01420ed40268d8d0d4a03e472781bf01de06f20dfce8b02ee07ac12f8d390ed21cbc99f81b900922cfa07cce8b02ee1a7c26880fb2af607ac3b087691a724bec9fd872f0cfa0a92026c04d002a288408c869f1d3617dc0918e92809b013407c801514420ed40bb851b1ac9013605d80f901f613441c981c1002a046451083b50d3e066c39587270e5e4bb43db92fb27f61e3c98383fb077e06fc99093050aba013467b831b12610136190804d1efd06feabd8d8481f30e4c0e080150232288405d83b501f239146b8817707860ed408c801514422c8c1dc83931ae206fc1b8818b03a246ca0dfc0f11a3d03e61c980150232288405d80a107760ed435281bf09a603e417e80f3078653141e08d2e81f3070407c81771a5e3f0c1e080ef277903e625f81c11f8603bc50c81eb1a922b9c6898675020613749a992a10a021bfc3f480f889a706fc1c980150232288405d80a10d4a01242698b352b5e0bc2269c3c30a52384a0dfc3b5144200540df8af50a5235920dfc3b51442005405d80a10d4a06fc17d804919ed06fe3528fc301de12fc26e83b5144200544c289810726070405d80a100920c7c67b876919de407c3978d9f05b2068433a8097037d12f636d83fa878703cc17843938d3e048c00a8a2107720cf66f185f71bd106ce0bb8ad72af6160ca698760835b05dc51a40bb944202ea07cd1b708f6418205dc119077600541da83b90d4a2dc466b8c97199a32140e08177017603e439487c316324c840778fc3196903e600a83bb0772325c5b88cd7038202ec3ea858481770eec1dc855d0d3e005408c8ccd19ae158c67586750d760efc5b88c9703823ffc1dd83b5190a2dc40bb87750f860e4c1ca86290a6a14fa050c01502320eec51080bb19ae3334050855d0ac6476467540a18776005451083b5017632140508119199a05dc1dc8c9719ae07043e08c85192e0efc1e287b319d502ee00a81191442028433c83bb07721a7c13f80bb255a37446ed82fd02ee03e44798dbb097206b41c983bf03664c843e292ed0f6e0c8426b81f32822168c6f141b38aba542c35d8dec835b1dec39787c90336160c99040f98772005451080bb1bd217dc3c38de28177005451080a10cf20ed435280bb036612fc0d68d8d130226140e080f919ee33bc983901f1b3e1da416c833d0e5e2bd40d08fc3012e06fc26e40f982320ed45108015035a36140508d8d038206cc05d869901f2367c1e185e50ed10f0e25f83c281f3288400a83b5035a06cc4c0898501f22bd425f86991b1a02ec19e83c3863e0be43028b06867b1d8c3c59135263906b60d980bb002a046451080a1077206b40e0833d09120f0a19ec0a10772046400a8a21017606cc0d682f1aaea0bc20d6c29714c23a2c0bb81eb1a7203e40d641eba60e07ac51a41b38176005408c8a2101420ed40d9833c809b12e49908f6b09ae146c2b085ef0b460134223433d867a36346b8851f15e90cf633c84bc836702ec00a81191442028433c83b5097a36346c28d710382134c3c583fb067a26144c0893103665432269c4b90ec60c0c19184d70882168c8e48d92867b070419e44bd8d3e097c3b087690ec64bec9fd872f0f160a940bb8e8b038222241e1ce9f04be1d8c3c5833da26a0fea152c8a7140e28741df8eb31d16523ca5340bb802a046451080a107760ed435280ef01f606f40e080bb156a2dbc7f6856b226a398a0decfc31c9d06b612f81770ec21da49fd872f140e4cfc55681b92b6903c61e087731469028600a81190d3e02843428bca8143005434f80a101e24cc45e940f18e9a005405080f1110222ac55580f925262eda07cc6a50d461a6425f8917056103c6294874d1759028634f83b9076a0eec00a80a101e203e40d68b6310e621bc5b08a990782070c1fd8789253255ccabe8b72835b1a7c1dc83b5002a03c407c86a5014228845c58b7f15560bf41e0851f298a56bc5db40f98cf24bd45e940f1802a03c44c68bd281e304ec34f83b9076a005405085af09ce26345c588ab16fe0f044ae8be30cc62e1cab940a18d0a2e7200ac3b9054a028400a85271729005615285270029012625f80f0802b028415280f9002a012408c83bb076a0ee46e58177035a177c2f08dd7007e37520d6c99f052e0bf433f86a50d4606f419e95190a5a2bfc0d68cff0cba4cea19ec52d0cfe2bfc33a9519097e3f0c26e810326a64a842808f050fd2473423d9068837b)))) (q (q (ReplayFast.packedGroup 6 0x5dc232418d831a38ba111c0ad052d06362fc8c2a815b02b43658aad156a0a5425a856f044613f40c686cb023a38342958b0d0bf60e0c610878507e6506c536418d879e1b2c0bb81410bee17ec0c68a6d1845088e1e78e17142e05041118e0f19462a6c7f18761264515be6af8d5d0a562bb41118c7d0bf62ffc1a283b91ab624c42b0c56305f655cc40b8a09103513f61a28a9b1fc61d8407785fb260e271c5f244b5815a326c5d38a1907061c2c3c4439f877e06dc20f4295956a2ab405686cb0ade1edc974872515220c041e7865d0a3a0a5470684b50ede201440d83430682473c98f86af0236088470c855d073d12d63b185fb0f890a5625c8177282e1ddc40382950b364b4a249c5fb185907761db95ba815b04740ee87cf155a2ad427e8af70cba20442b084b50372070458780ad0aba124c3588e0d10363f8c3b180ef02162112056c4b503820c0432e86cf282e1ddc3be87750ee2208455f80ad1c011b3e0b7817710ca383225ac3010cba0fec58f826710f612d425e878b0bb613ac29589e68ac30c0432e8ba50ac214ac2888583102e1ac436785db10362e2440e4811974e385c0e0881089fb352c5c08d5d0fa214442b1855d1ab2356c2ab84fd089646d22b0c3010cba2c7c1338ff710f612f42ed855d0bfa046c2758221175215845d1481181e22a8c43647cf823a07746868ab51aae252c392951925d204ec2738ad50ade07044e7456f988a2e8225ac3010cba0fec58f82671fee21ec07884bd0f16176c25a84eb102205dc3ba856f2b421f3ca0593d895ab0c0432e83fb163e21ec25e878b0bb6279e3ba89e6956b047455a8e26955b2ab46874ad384ba5212564c8e70ac615a47004abf860219743b788051036562c1a191cf0d5e088408d839f1c312ad62fb8e30955b17dc6884a9b879e4a649fd8a9b263d20ce08f88329537157454d91409547099c078855d153705bc4324a9981f64cea436d3e71c1d0e7e2fe856083bb077467d81dd073e352a0eec1dd078221b468a4a71a6d20d823aec57923b104769e3811c8e7b0f6c1d88677103e446c7a88a78823b1cf408e82a48e7b1cf408ec68f0eba1b0c08e8a6d8772135a498c3bf24710bc63618930823b0a5c08e82f1076a0a9408e82f1076a1cf2178c6c30eba1a3c26b411d95ee0474361875d0d1e0bc4525868f0d8617dc26b804d149b513c70d42f1823a1a3c3ae86c319460bc4525c3bd09ad0bc66af86c30eba2e9c70b8a21009a292c9ef80ef05e2383a525d3ff0eb9288670b87c18a22380a08ec6c30eba1a3c08e8da70bf61f0426b411d949a04745108e171abe070439e875d02161b0c1dd93df1c1e05dcac380f11a1d04763ae8a4b162204742fd8aae852f0a5c7124a4b8eba292c361868f054a29b402684d694db04ec0124a4d854a1d7408ec6c30d1e156c08e4a4b8276285a516d30b0a7d28ae33a85770d7528865e18ba6892f19dc1b684968447042c11149d3897e274a50ec7e509bd28665d68a9b0a562e9250bce252672385a1e3c3c103864e5c1e34a098ec6167c18e49ed845e4e4a3d0ce190a223812159c645056517b67a38189062a1e8200cc0190bd927a600c94ac935b00644d645ef803217ba32ac0190ca916c600c85b08adb00642b642b780320ada2f2c0190bc916fe00c85be8563006415848af803222ba4f2c01914e1272e00c89ca918f006446344978032125a385c0190e15182e00c860a8453006411442098032082216ec01905b9101e00c8406869f00641a749d7803227924e9c01929d5049600c8124869700641a549bf80324eb24dec019145526ee00c92a6933f0064a9549938032524a4c6c0191f2d224600c8890930300649324931803256aa487c019296123e600c95bc91eb0064a4543e180320f82479c01922dd236e00c918e91a700647c34431803210c2464c0192a850f6600c83d891870064a9048a78032526244bc01929c1225600c947091170064a3d48858032517a440c0191f551bd600c86f490e70064803486f80323e32425c0192721211e00c94ae9087006477642ef80320bba061c019018500de00c80368fcb006494a47dd860e0df452a47d5a66634223e4c1b901e64ef23e2c7c52af62e923e2cc23024232823e0c3bb18111d769e3875c8f7b4ccc68747b79aae35923c6c5f91c5d1e262fd8b568ebb1d745488df484fb09f49da82cd0d711d763ae85f7271e17023aece250eb7147470b46dd8e7a0a962fd86dc82f719dc0bd42978bee38ba14ac3010cba1f920dfc37d0e9103061f28f2e80e30404036c01929e9009615281be8047112c20a401980461a3401182f70032008c038806d0706096200cc75b00e201b4012801904b2275c0608297021e0a523adc02300e201b41bb8258852f0a5c296851510950a5e4218519137903060118f250706149494e406f81e64cea013c5571fb5008e013802300dd009e01389d680474cac1bf8022804f009c94e852b052d009e0378371018201b401390fd0eb6083c179891c8eb7274ca7e416b87820fea094c649066101be037806d03a205ac094929c8e9f1624a5a471789821d3a111c3830e2e088c3ad856b06161d74a70878911a617e453647898bee17ec46d475d8e2e19244c3475b876e042c1bc933501351d5608587170c923b3a39ece230bf23092073c45101cd1cee0dc91668e73) (ReplayFast.packedGroup 6 0x1de6f385f91829005603b803f00a62dc400a807705de19fc05683b5023a00ec2ad8765004a06f443d863b09861314260826b241a09c411b86b690f7156c1da803b09ba137c040844b1396225413883a7257a537a3b2cb710ab6014c00a807705de19fc05683b5023a194401d8679097e137426f80810896221444a8b8885df0054029867f16e2509c056407796fe1b7400acb87007e2e1c00a820b170e00541dd8b71007646c41778693060e01dc43d86438ca2274a177cb87002a0eec17989390c860aac0f381c98916095200ac87b002a2e1c1778b7100761d9410081c916462e542348977090a11e411f824121692c8e5c3820d16e212fc33c82f300a619fc1c58b23006611a4a7f4b23897e1a4c328803b112a29eca7c41c98eca080417980530cfe00ec0e488af17160e2c5914b8981ba2462591cb630f111d961da82f300a619fc01d82a3055609c45c780d98716122c12d401590f617845c38b2300a60bbc49582f304fe2dc433f84e7002a2e240f985271baa34cc5e68ea719a23624a8180d9257606443b24b9593964ffa5c7c4bf0ab6008c5c5c9cb1f852e2615181e704a609541c5816127fd2e1e5bc8b7f8f0e2dc25bcc5270bc251325bac7610eda4b8a5b9c5f90fcd2dc65b88b730faf1f5c6fc85f918392dce01f8b648faf1f5c1c94b7196ca00fc2908527220217e46184b6f8776190e329820b0fba0df449c8643065d2d9671b867f1e9e4ba25b1c23329f10fce1f683f30c1e3f3a5b0c37d0ca61a4c18387492a6e080c1088101096b275c25a4b3593ae174209bc13706c12cb660e85df18692c8e01d895c963b541c0884b1989962b5258bc3e90c2256324a4c44f12912c4e2b6854c961f084c7874b0da5f2085401b44098b1e16442d543ff87fe10224a4c58d08ae2522585ce290bf2309a57fd28105e6028457bc20f15eb12941554ad58cfa55b250ccaa70372070459d49a594323862029cad500a651ca367c64f007626344de92e4813311444d2913c80a70264029803b25f2557c367813115db00dc4c68ae9889a4b92440c03b0b5a11344404ad580a62b5433f87250076556c22880e725ca16444e54ad580a6026409786cf8c9e00ec11c92e508aa4be495085ee8473163c57540998cfe014c8e494110d9e51cc030858d0cf600ec392955b241a229c11c8949006e1f944e5937501311b3e33f805323921144367894a954747242c6844d2ab9285e97595068a972b546ef43578bc2152a029c357142e014c5518ea10bbe0472551c3571523149c08e4a6d8bfa563250bc3570bc204723e0d2eb2a2d1e96305825486af285c1ab8a910bbe385a1abca1706ae2a442ef8e2686af0d5c50b933886af014c1ab869315460c3453687c086af0d5c3d287c19522177c50b87c08f4b2a8c54885df142e014cad48d5f00922e9c2ae85570f4a383a1abca91142e0d5c56ac5df1b4d2afe829953702de43e255acc030bf23642551ca910bbe285c3ad8df49523285c0298ea10a4e388250bc0530bb6178470c8e2d142e14ac5894a1780a6176c2f08e19142e1a4c18685110a3a38146fb8a6d8cfa1944ac7843b257d285e02985e10bb6386450b8d60943314746fb4a178bc2176c02983571b521444702851d1bee0124ad485570aba2ea43d28e1087bb0ec41eb94e286af0f741ab836b05ee073420c4829905230ca1abcfcf06ae0f761ee878886af0bdc1b684190f1256fc16983568a0b12fc2824a099c4e177c75b45358a6a3a124f8c34906b90bbe365803b05de544c06145538d4a154a4f3c6510c961a5c26f49cf810200da4a4c6510fca267a408c35902b60d823f4c27105450f8e1f180c286930c141a4813501b60cc22d5c10d1021166e2ad826b09be137422589ca84d7156c26187e51396114c27241bd8b2a19142c989cb09bd0206ad384de80a719ec01d8235010225dc0de836b05ee094c3d88053114e1d2c1ac41bd8102166c0de86cf04d5166e3678235060a0d942cd860d23b23b6c2e9426ba90216aa0dec31901021b3c11a867b0076251c25f88652a0a06f42e987e909f20d8430588af09ba24c425281e510e609aa457c69d0c3921b6305861c8fd308d4a8286310c8a4d744bb867b007613fc098860b13ae21b47e688af0fd20952498c2d704a921b603094a090cb183c3c4c03b01851b3e11a812f06e252a4a8e8789183206f4306860f07dd166e11a867b0b350206367808106d60bdc94887b120361e2601d886d0e970f7406146cf846a19ec358c60d0b7f1744ac185d28b370c141b2859a8b5732842f08cd086a3370c2fb8dc6810302041a889f10a562cb42fb8b2886a302042888519152d0ace3a586b081d313043c4408190da0dc411a867b0f8a19fc01d87250ca20acc43d85ab144224c4074835d15e6245c1a88fef0b7e275c4de808104ad03a65d2830d01d215fc6ae88650d9e2b248e849318bee513a43dc5270bc24cda2cdc59b06b2508ca7c486d846a19ec01d8f0b11f206f2422c30d07ae4daca1e481795e6020a408c105006d1f3e33d823506e21f1432981d706951f161889564892f0f7c24b47898ca21a4421f8cfc8d633784609459b8e9208440c183b30ca60c34349803b0cf608d41ae894900da275c21d954e8adf08b4101825683af08440eb44fd83822e9a25ac34f1f691196183837714a90a561e795730ac6)) (q (ReplayFast.packedGroup 6 0x14b603786df093e14b440cc55b1031149625f8414893f1b7c2928127291901de00a85f900ee127c60748f38d86048a292c8f3002a1b7c2ad84bf0a4a137a154c093011e0aa41534975897225d236fcdc100de1b7c00a867f130e1c9450bc10b01cd06fe10981be941345443f449ed83e615124c9c7dd00dd1b7e4c989ed01321b7a4f6c993002a2b140f980bb0e39274e29385151cd91b7e36f8cab0a2232ba28cc3b523fa14644e549a5878228d40c88cc29327370400a89878cba1a0c40192990bee24d649a8e6b0a4e380a49ac5151c2e5124340426b88024f24135913c91e7005432e8683100a1d8c2fb8c91172e240c6db45258cba1a0c40287630a491fa6479821323391b4e085837d0ad514b62fb89348a330c4c1388039259d0fc601a82f313ca0ed43f4406f80de0fc459e852716290fc6295852d1c3601be03783f10a322b6c2908ad88a331464093806f07e22b7428a8ad88a3301bc36983f180de0fc40378987024e14b428c8d08930f14b40378830817b17dc699406f80de02f42fc8ab0817b01bc05e8987024e17e4559498780de02f42fc85f7156d02f603785190a56261c09380bc930f14b403786dc8a4b03bc2fb9307192101be57f806f0bee4ce454b406f928e14ac296806f002a14944c382190811261e32e8683101e1e445d2811d037246b470f45258a5614b46d2406f80de19fc1c5865d002a073c34188050ec6149454e89871326240c4d24993802a2c6c0e091e6930f2b044818af88a4b156c4c9406f8a56149432e8015130e2ec40378cae930f197400a8683100a1d8c2ad898680df0bec03749a58a3a2b2a4c9c99328fe2b2a4c9c65d0d0620143b1930701de3f0ca3949878a5614b428c8ca11c0256bc98345758b1a15d24c0ca17022124b63618f88906317dc68747f3823a37f23e7c2c504751e062fc8ab88e3f12dc26f44099f76100420490b28da717dc57146b188e210e426e4071860e01c22b9c02b0ae508e62c682388adf0d942b7439b805a0e6a005c0b3001516ae34c85aa82f71b140bd4681823a389a32ac58f15d1176604486808ba7130c4c344618d2626021a5c653069506be0d79010874300f41d0440785b211821cdc01f080d0e660d4839a829b05341cc41d386d6074a005c0b100150eae1d589928b571a7c4184465869252fa16ed15105b907fe36981fe881f103c9fb91251479103e5cb8aa503862f321f9c05728dd0e4e1da88748693548c1c98527186107c629687ce81b303645b780d904160fcc0028465060e060c1dd81f105e60d2415580a5081d164e01080a500be51ba207cb89022107c606c820b07e600141838855077646c408686b713ae07c401185aa87e703641dd820b05e6177c24582aa8693103c4ae40d9943e0d24a7b80d9000e0d9417b92c90f610d2606c83050cf60d9411a83492a3e1ac42ec4349860a19ec1b2823506b20d7457983f30c460d241f7942316c50fce33d82350c1a47642e98edb0b7d036632a837d01b20edc04d942b07b2026c1be83b728560f841f940d98caa0df438f885507660c1c3f980710e9200d401980210b261fdc3c080d90c1e0bb41198189115e54fc2b688858afe15323c0c593004200cc01a87808e3f19541be871f110923d632484c50986225c199488587da005449692628f9f145457d471f8f661ffc4ae46558dba14b42938a968657080c108832b14391766182867b06ca08d41ac835d0bb21d2438f942302a609422ecc1d706ca19ec11a87c5060a0d6431189d715e6194c44b865508760ecc2ec4623817e188a32ac365266a080c182867b046a0d6457987c503ae194c3e7889713ae195421c94370bb34d142ec434987661d241a4887b860a19ec1b2823506ba194c09894db112d1fce42a8b608faf16ac44b83368f030ecc18387490fee215432986730b6206223b2c37d11861d920f8c22f03e11d9646d803100d91d6e34f82a280e30df41d980712a6d07c613881f08d6f1adc3f2474186020e5a1f8c3f10a3a14ac56d46df8a3a142c65d46db96922b8c1e48b008d6f09c44f645359cca14d22efc6df04a915ce1da8033003a23d42a5c26f01850b6e46982da87e32b842928d16874f2d142fc8ab686af34d428e8d1a85df0614a66423785ee096c12c878105a61b6a0adc15b17ee17dc5fc415b8bf217ec69e40d987e20c1c1d987491ef60e9a056c8af108e15ca00ac0ad046e036400a815b0076084c2d4864711e64bf42fc8c230a562aba11bc0d9002a02b40ad86dc81b3005405680d902b7014c092c3bb1272082c179874105560954129837d0915036611b80ad16f2084c01d955b25f216acaab87e5024a137a056c2ef002a02b465285db0bbe328a056c35715fe0bbc06c801500a62ab42a580530cfe02b42ad942702b5152e00a87f31c45056e08e815b0bb6282470b854b0a22380c5d395af19dd0d5e1ab85df813203621abc6dd05df0bbc00a8aff0a4e0d5a177c0d916f2555c97c803b0fca44f406c41e3825a08e20adc5f71c41036617785df002a014c33f86b71bee2e8468382f30bb637d4091927d0142083c36186cb0b1e078c1558dfd1b4203646f992bf0e821f4412982550aba056ca9746b785de177c00a89a50bb60bcc3ad80a115ee4a022efc0150bbe14842938e4a85df1f5c11bc0150bbe148459685f91cb506f668885f917e5) (q (ReplayFast.packedGroup 6 0xde2056c377075a0bdc20580ac8723310c76083911a89102e1db8855104a22921c8d0190a5905064ec895f110627144e0814113bd0de6205835883bf19f41ae81df0bde0d3c21d85c5257d0cd67b08809072103fe06980ff2a690c0680d86d284530ddc1bc8755076e0cd41bc8755004a454c1144025804a51cc180412982521382385c55b09511b7e36f85b50b6e49ba36fd21f0b66489a369d2c9066d106e02f845886f31b4c1bd850c84534cbc11b409b86f21b2c1db824b0452106c99a809b108e3f3a369c37929ee3d1439245458c5e1c2a297d1f9222e0a1c907452d97c2397c6cd8abd1d35142e01980210221127e33d8f0a88c30c1433d89f0882717e455d43f99592239c2978e1e87233d848654343a7da42ea19fd28f251217c49264335a0360874086833686030c04294850f165d0c0659f85171ce10b762fb8d3e856703bc3da42858bee314a135c32f06620174957422982ba4c9210cc66d06fe1a220edc98d114e28e20e4c7df0d0506b67f789d7133d05d632c865b1b8905ae179823503920aaa03bca07148e097a037c06f00ee34dc2938d10817b10048598fbb020604244c6407780ee01bc33f948680ef026403780bd0a4e20c2037c16b00ee06b40ba865d00de005410c8683100a203c3ba8791142e06fc1148d8b03b6315a114c51d13f61fa210cc17500ee06b403789ab0fd106b603b816b02ea1f9c32e80150d060bec99d80ef100a1d8ca2381f3035a086414790b30452240c7298e4c845342cc16d421998ae14748598c36835b376428e90b31b7105d60d6865d02ea0054341880f0f222014394816b00ee01bc10c8bd91d4607041fd83bf078236441be8abe8433086400a85fb2882315c60281c116f908661d986930cba0054341880f0f2217eca208c57038246b463586c309ae14745af41db878249fc14283f8835b01dc0b581750fce005432e8ac5035a2f6462f8ea3051e394a0d6c5fb18ae149c6144175856605ae0b5827f00ee01bc09d8219035a1b4c16d865d002a1a0c401876d100a1dd41148e4d1b160c041e08a3524fe562c1a1931702ea076c3a8850b067d08a600a81c119860f0428e8d6e843301dc0b5806f1bb2086428e8db88433376440c85111b8d06b64c9816b8cba01dc00a82190d06203c3c888050e521f9c56281f305f64cec03781ad04d608a407d8e4d261e394c1df83c105b235bc1da82ab012e02940b58f70845301dc03781ad04d60b6a10cc06f00ee1f9c0d6826b05f6197400a8219173506b603b81ad04521f9c17d865d002a06b4341880f0f222b1499d81f305b603ec72681c1261e46b41e08e611ade144416e8e3a85b750845da42298cba00543f382fb267603bc2ad8fc30cba0054341880325321f9c49a8015158a156c17d865d267603bc34188050b3a1c7c3fd41ad8fce0bec32e8015173606b410cca991b7106b62ad82fb0cba005499d80ef1f86370200cd0b308a24f2410d801882d705bc9c58a3d111501de36f816b024e0cd416d86df02d6049c32e8077002a1a0c4078791100a1dd402681ad043215146ab41ad80de01dc32e80150d0620140b582db0dbe06b4479880325321dd43b1851d0722240c63f822919b10e46026865d0d06203c3c888050eea2dac2098b84835b2824093804d0cba1a0c407879109ce04ec47981ad0722070432e8683101e1e444028775195e35ac209c9ed15890e461fd91ad10b10b6e0b586df05b6049c19ac5f906910b6e03786df02d6193c32e8077002a1a0c40192990fba0b6c19a88f30722244466c87670bfe334c33c91c9282216342268455040e11821c8c65d0d0620143b189030a422e9219ac01500de1b7c03b816b0a3a0b6a16ec04d07960e4216dc7dd024e1974341880325320b6c4f78caf158a07cca088e4b072250c472842db8fba049c32e8683101e1e44273813b11e606b40e091ad292906b632e8683101e1e44401876d253220143b1888716ce2ee498383c929e62c7c3b384131f9105ae36f806f02d606b440c85f70bf220a20d6c65d002a1a0c4028763035a3374606890328ad06b632e8683100a1d8c25f855b09be03bc983944a82d70b6c00a806f0dbe01dc32e868310064a64402877502d620640d682dd0bee24ac661852d038236247538229845249fa16ec0150d06203c3c885f7245e2ecc6b688891cb106b632e8683100a1dd4361812105ba17dc19a851d1b1206b474243358bee14b216ec65d0d0620143ba85f7176635b40d68e4082d7013432e8683101e1e4440287750cfe05ac2fb89f50782151466181f3158a2a120b5c65d0d06203c3c888050ec612fc2ad84df01de4c1c2fb8c81150a05aa16dc06f0fba005436f80770cba1a0c4078791100a1d8c19a82db0bee127c16e89030a5b14745e6449f809a0aa41c8c67529de030a16dc04d0552197400a8683101e1e442fb922f1766070498791ad077e0b6c72c43358cba1a0c4078791100a1d8c32884bf0ab6137c49680ef260e17dc16eca85235a3382114c5eb0ecd01de00a865d00de1b7c24f881904520b74605852d0d0620142fc877517fa0c0419a8263130e01da19ac5f917fa249460d929b0bd60e4216ec52d00de06fc24f422980de1b7c24f804d0a5a4544114810702020b7422687648453086419a8229147b191ca4e42298432454419a82290c8e2a324c3c5591419) (ReplayFast.packedGroup 6 0x49406c8333023104ce06c8133142e0462099c09b01b2049409981418426557c1db40738d4a179401b942f086a01ca092c365024a0df43478141064e1b0c26b894a869f1b0c105414182820cfe06c811882675344099414182820df41b286750b524a8c15086450b224a8416b94ff123a00ac305414186fa0502196c56d0c46546a009c013060a09441ae832d04d50b9e22e833e84cb0f0413242259cae147c752420b844a4dec35c41339bc6082c7524105806e0d3c06d84fe81b3036404d818300dd036606c810525460b9c0828213081204cc1b287491f7a017c226835706fe1d4c3f4437f86ca04bc46381d486af0414109813306ca3ef402f82e708121d2404d811101b616a416b95552b7e0fba173c10505ce4a8a192d36728dd0b9e09981050426102495081650b521fa432295510ea5059610983651f7a017c18282e7081229fc088414188121432085c0a322d1041606c813300a60c140a0809b02162d94082802d005e165c40b8a38820b20642ad867d060a194c0b2810d020a56049bc8325089612a43819360864b15bc01b41658ba6194c99a8fbd0d321f0444b410b8266050438e8305013651cc0858fbd064a0cf431d84c503a2059412088110c46047428a852714210cf647a8324866f063c11881d581360fbc0ea42e38e0e50bc171432b805e1164ab8432595264cd2128c30506b2026c7de874928460942173c67707d208c41ac42d1803a04c47e888c707dd09461ae8b5904a1096e35284a88467196432e8356843315dc33a8a0d0d3a0f420acc3bf0d3a1aea0a0c09b06ca01ba002c01306fe0014109837d0812252a002c09b00260dfc002806f120e0df411981411d660b4412e893918d9050604d801306fe01bc0a082330136004c1bf800500de241c1be82e7043224e412e806f04b6070c1fd878b0eea56840ac42e78136004c1bf800500de2c1a119c09b00260dfc11942d19b3e2d546a481c30ee649fa12dcaab15ce3c24444407180e2227c480420b968e34fc6c983c71cf104a6094825b03862f4a002c00504160492002c20b060e0ecc42a8013000a086410992f905a21e92002c24d107a001216ec039286d096e58281291739086604d806f00260dfc08c420b860e2154349801306fa194c10c82dd04160bcc12d873f000a122c02b82550b9229ec2e186b716390b7604d83b3060e0864307887500de004c1bf8f7b2822046210cc8550432152c49c421981360c1c1d9821910aa004c16e82e7049222bc19542e780260df404d8307076621548d883ad236a182c49842dd80260df41bf894a84b709c4105830701360e4c17386cc846701bc19e421984661e0c43a415985ba3512012c0251555004e4bd80130776026c0ac8333061505660ac821900260cb412d8153066e16a448d940f0e49096e009832d064a0cdc97c825a864b004c0ac832d0432041c08083250d4a1a643298a1f04ae08bc3928679080a55c425a415992f6004c35282190216056210cc219079a0cce10985a90c8e0cca1e6c97b066d0996889924a843325ec0098219065a099402f8337076f4be410e825a866f026c00983bb06150996009832d0b5a0eec04d897b06150866009869f0432026c1dd8a1f0615056604d83b307da01bc483815911ea137a114c22918cd06fe2fb8ebe80f717dc74d40719b1e37741e08d3a8027099418386930ca62154009807100f610ec21c83370066026c1d681bf0ab213dc2a64355a5d23d3c654407b866e099442a801300e2026c03d81bf80660c1c1d68559099a221203dc26510aa004c1aa8071037e1eac3ee809b00f619bc1c8c06f0b810cde1328855002601c40198307013612541d6407b90aa54dc01a834f060e1a4c329935f086613ec03a891900f61a9a197c23d0c3909961328a550c7a1a1c132856b0026082c8f88a55061218f43248355066e0bcc49c81e70e4a09440a994c084cb026c132832f1e261a1c31b88d70ab20e44495944102b630341db85f91892318c6298c030ac62af21dbcd911d763a8c14a8e90872351040ad85f70bf6301462b8c4d052a31aa1aac2112045096e12d87cf04ad0cbe04d832f04260c2a19bc355136a00ac46d432f865e0c243238013066e041c080809b04ca16a4099890706aa0e42130c8e304c22612185c06f0231099604d83ed0026042c8f883310406192431e830b0266099448381590ba61f5a132c4df0d3a1a220acc1d1104d04ce04d806e825306ec0dc8dda815b05645a64025967e070458240138136073c01288550c4602b400982650266073c2be8129121627f496a896d22e6262a094c83710a621a441d882d052a2132009c133011e02448228013079a20b2012c02512f6252a012c97b076e0cdc19881290422192431e830b118610bca7f8024876f043408283b70406225c3f28022876f043419786490046230a1d6c18912310dee50c8b0286f3104c5a843779d5e15947404355936a15640b98036866b509474a43018ea628045308507144908a62fc8ebe83bf15fc2a741dd8bee2d1a056d01b043a014419b409b86ee53dc05683b725920c0404d833682f710ec280414193d63aba056c377014e0dec11480ad0cfa0c1410b800714060ddc1db865302f60de458786cb29ee077426b89c725620efc1eb835503be00bc0a092bf06690de605682290cfa0ddc18294f7046a))))) (q (q (q (ReplayFast.packedGroup 6 0xda219c895075d10c67158e330bfe38ba183c13b154e0c1c0dd8dd6866b0cd429a8e7a828f05140a3907a86bf0a441af4421a8da2532204c40908ea120c83b441983c2001410f44139042171a19ac5350669102e54f8b26881347b423e9074880b4fc419143f38d3a47821f8c031003a087a1f7c05325350b9e0178471007602540498a8b1502289417389d884c3098454543eb9f3a508c15343d7877e1e121e8c559093255021e6c8a7006e17949ba80ec8783191447d87e486ff19f41bf40ed862203b2118c2310781077e1a58aa303bd08c61189410878f4be4aaf8aec846308541e341df85ee3f3c30a9527046256fc0ef94f8878f08d44bb88a72ad62c321e0ca5d1f9e195410a867d161a229c098952706b5094634891b5056e09421dbc1b917790eb697285a900c217921c9c6810ac6383a1c1c44d08aa229a0d0d2ef034107f65f080fb1cbd02fe05f80950122173454186950d3a1a7c21081fd16f5028e00180a3051a45c21bfc3112ad1058e0b185d286fb212c15343778e8a278425442db8cee0b6a196c32d006d0d9e9bc870a86cb0ddc760405d80ba087a1acc30f06cd03b626580ec86af274c3d0434b962e030a16ec55b00910b6e1f2913882b701bc00a800502b508cea4282dd1af1056e2fb815b06ae08cc2ad87e7284e19449658d4728ba36743418ac5121a2014077859d1f86178c741834509763a72119c3570fce0d2c1dc815b0e1e0f6ca3b8233100a1d8c16d8359260e510c554434b86ae056c387862f04660d2c40242338d062574119434b86ae1f9c3b1877505b60d649838ac51552296c0f99443069652121abc3650ab61f9c2fd8c5706ae03bc1be43658bf6514461b43578bf624fc5fc415b8bee00143f3835702b64b4c40287750ec60d644819307158a03bc0f9948504ba56841b294270ab6362c1becfc3289d0d96317854b1add0d6636583b91a6e147468e9427068a135c67a90d11a590d5e5e885271755056e00292d3100a1d8c1ac8b5d06ca16641ab85fb0bee33740ad8125189a0f3c2b04359a5a620143b18b5d06b20d96a13859919ba056c4818b5e86b34b4c402876310060d5c2cc8cdd02b6240c54d8b5e86af17ec2fb8c04869f01746be810e86970efc6c0433f900a203c3b187750f2201da19ec93f1a650cde07d83230b463bc2199c62f12b90cc61c18544865f0bdc948432d805a0fc2194c03316310c9e35285aa8047130c0114309800a33f2183c3f51431078e2c681e285c71cf4a1e42dd84de212a168c091012a154215bc64f0d221b8c26091b5122e2522142c431162509ae8ba8a4c826f4d4409b426586d61e12128c4bf089e2b540edc457089e076a0ebc1d70a22149c70541d783ae387a116c4bf0cfa04bca6042138c9e16a431f86a6842312fc7e1808102c62b5408742038aee207a0efc36d0832055c97b41d78a2a39ca0eac5772945063e0c7852728f9063e65d85151941060e33a950127f9059609c816882872d5c5f9890317c90506538938a826710cc0884125850a315a083c98d0b6104060808107006d04469608f1e821b1a3c0f6827c81e3191c15b40d981de039a036c1c101e1004e7528bdb0382378a002c09b002601b4349885507660c1c002818306ca08d460893351e1e2fb406d820304220d2c19682dc800b0014088806d80260ca400981250cf2026c0368365060a08d41ac813301b2043448f862281b301b41b28305002608d46089351026604940c7818301b2026c08680931156238c4c289b110c629140e581b902ee4b7c545410d80260c1404d867906ca08d41ac8c1115e604c443d810d12ba0942086c10d0c8504ce04d8013024a19e4036830506ca08d41ac8af3031e060c06c8fbd10f622ac47189851516072c477406d800a01b4009412580260ca4009809b024a04cc0a08005060a19ec11a83590c460fbc16a814303ae1f1459a4143860a304433d8359026a2e4423084cf0d4a077a0a0c125002603643398143046a287c0a081d70f8a18348678b348287004c339809b0f66183422f85be8283004c09980d902862572099c1250026026c0a08133000a0c1433d8235093e075c3e2862307de275c16a85d082830494009809b02660014182867b046a30441ac95330c46036c19e850c82671d74009412580260d94002806d81361ecc15083ea8027004c999801329860012009c01310aa0ecc0928f0f0422080c32983070d2601b42f28365266a19f458781830f820b74a1789bd0ab201d4353406d824a0d940098183129e0ecc787821104064cd4183885505ba1fdc2ac856d01ba01b424a8884824b004c002811190aa01ce15080c28027194c092800503060c1409981d502220504101821100e60cdc002830506ca0cc4108867d0136194c4c0826b00261a547e89347065d01ce34c86a50f820cac0394141800a19f418283650ca63ef478782510d321a94116823105c605044c0850b02c90446002830506ca026c10985a92abe0ccc2c7837f05a204420eac72502670494002813303060cfa0b2c05f07e505060ea80048267084c2044125824a1b0c0998a55127218f4184827c8267036408c813301b2050488e87e882830594951413381b204cc33a834f064e0504080811901b2026c10987e91102023c3ff895511c6261413289b08283049406c8141023104ce0998724864f) (ReplayFast.packedGroup 6 0x46fc4b989ad03a2464c15683f50822100c7a4921724360e341c081b507a61aac913409f807245b402181c72122092c90b809f244e0ad41af409f838e42441259217019200e48b68043013e1bcc04e827f050613da04fc1c72122092c01d809f016e083c90b80c3059e504c90740b78946185c08e80391f4202dc7e189e10336487c27492231fc6160205bc00500c205c422c803523563e240c3409f868e071c848824b242e032401c916d008646fc06a809f04fe083c100809d023a1bec9d282df016e0abc0be920f071a552c134409f807245b48df81c72122092c90b80c9000a01840218145013e1bdc38687db1ec613443ac85990205071e01c916d0086051406f41a3807245b4ac2871327c61c8a0c9c03922da064406a81451af607120bfc9bf007245b439086fd02fe485c37a82c7071d05fe01c916d01aa068c390817f0a6626fc0f19227028a033c0e38499243a00e48b680d5028a064c6bd85830e12488c3ce8579259a139c90f84b32711078e0a282c905aa485c0c1921a832700e48b681932122032c0a6c14d038b126490e4193836e00e40b3919322da03540a282d7243a35ec38487112b46217c90f84e70e89060e0678f56820700542f34041808229da080c56b243d03862c691ae81bf25fc0628f0c81bb186490b40398072038406e921d01be42442408101023a54541aa804112961c940778145000a01f465e86e70dde1c449d28103290e060c0c9410389ce051409794bd1e7e040a0c9d51905ee485c2fd80cd05c9060e17d8b75260d040601c80dd01c2252c3928fa30b5a4b94a4f922525f2191c31c81e30d9d037e01c80e112961c9406e815301be08e497240df830600e406e80e11296054c96491dd020215740028cbd0e4a0474a8a80df2a3e521c11182fb06820f24a8c83b11195037e01c8051000a037c08b418381ba057690e815188fe4892080c94b0e4a487491192b918b2160ca8f92e506aa056c70e84431c9d03869708039234e05e206ec0dd00be00e428d40dd82a2487c01c81451f4200c4015803301c2036c06e8171232646fc0d5815d09ce0dfc42f871327564b149f187370472140c0c185010aba19bca43894b2a2a040465e830921224b248ee84a5222e266c0c980c729920712184c6ed028a11ec4bf81eb894a445a0aec0db2326054490f84ed0ad6066a0a8c05f00723e847d18b5302a2037c950858d235e541c336872482a30014462410382a2464a01ccfa11f4605740118039243e07ac02f84d908a24a844f0846b09ae0134184825705ae040c12992250c3215ba0f5cfa11f46105431d8649097e28da01cc0230a6a00e48ee84d1028a129424c8451222e488421581eb09d6424423d831b023a0f54273857f244513ae0a982d6863711ec18d41eb89324884228803923ba13448c9856b03d5054642f91be8073051401c84a50932445c91081cd25920544848919308f613b418dc56712fd00e60a2921d082a46d425f857900724d5491191bf232613ac18d895082bb008c0ae8535a43a14948da92bd243e11cc0cd84e90af2488a0aec0230aa2040c084855b09a2126422892210a6a05740a991dd0ac24a842358617244a15be01d8b348ac3487c2b0856b88f248922b0d193243e07ae276842b028a04741ea81eb244614cc2be45518ab6560429ac69f1f423e8c9294145827605140e691dc84b3044c08780e109b9052e4218258828b051429a814b22d914d60a790910276014406d852d800a043a0a2c1452325146e00281168a17121491243818fe20e0413f828323f213de7be920e898b3cf479d86a689871834a33437b8bae252a183c6710c9a1a448e4858d08aa0e0c32585b10dd62582114c30706f506fe0df8eab1cba146c71541bf837e03e411444578e561cbc976878f08ae0c8a25ac26f054d09f62b980c3031209bc50a41bf837e3ad20d0c0f310ba06ec0d0423186d629a20efc36b069608c40ef420b8d962c5c13e820b03c2212c6bc449f959a056c53542bd8cb21d3c8e7410b800a0af2051c0a30215120e22d8483048a092c36f9209244a25e493a4483a17a16cc85d44618a6615ea0d7c0d50a6e06ba22bc28f07f9113ea33806e8683198c1a09509263d0ea617d83c929890cde1818763066d066e22b819b0752307a1fbc0f3037655da0cdc19b1b461b2c1fb419b8752307c0cd8e0b0d860fde88781231c050ea62fc8e068337113c7028483033609b4684844f0cc2443c70183a91c12014c5d18683100a1d8c19180ef01f6039c6f743a9833609b43ea419b889e19840cd86af10421e441fd8ba3038238020cdc4611ab20efc1e48d09093e0fdc999830d0d52113c7048053102a10ec5d188050e52066c1da828f183d066e2ae8319075205bc1fc819b078637ba24fc3c91a12113c33093331c12014c5d18e531c0111862278661078a127c23086ae893f113c70284838bfe381a230c82100ee2e8a22fc3850a89115e0028c9c889f48cc551941103e634243c3844f0c1a382c2fe8005193a09b46d191270e49113e0028c9d089e382400a8457221e380ca338ac51a11115e70381f32822115a227ce07089e115e2fb8e02889f56c470591271b4619b40028c9d0b1a00fca3385d1183e342411082fb25c61dbc3b1944703e607e4a088e0280ef1e443b5877d00ed10ee34192d30cb238b210dc21b040e)) (q (ReplayFast.packedGroup 6 0x46fa027c041009e139c4f0404f80864244912804f2326129488b8485007245b4912803b008642440a2897f0dce1c447ac814b2435013e02092a113c2489401d842f007245b40219091007a01e4910808d028a3ce42428efb24464b8415684ad009e486c0da80651376485c066938080cb486c911804108d6489ca4486bf0d5616340348e3302b61a02027d2250076052c021c0410012477401c804313c24a8402a82d70cf2055c9ff8b530472489443285d0808700e48b6921d09aa48944bd847f251600546fd4041808600248ee804100f2488490f842b007245b40a292b5212200f418d847b222e02bc252879711fa4872021c00923ba010490f80790072139c274922303a207342bc857f1fc62a0c18083e1008604ac16d84972a36154a021c079270e3eb47ae4041a43e464c276919300f2488490f80430081012e1d193e4808700e48b680d300f2488421584ab001247740a28fa10f3e1e8ca2c92c5091e2f7c19d885f1eb20ce491191bf24360244423918901d63e047b483a3081a1acc08640418ad624ea004c04b00f24884021921d001212b40d4808d007245b4020909100ca46fc033853326d2013a033c03922da01e491080090086487403291bf011a12b40d4804b00824244214804f00ce06041cc40679f42139c2748fad243e4af4237843913ee3d22032c0d5032214dc2b89199126d012e15687892449010e02191930012012c0d181ea8097139c27880648087012c021850b2121010e021807924420024256803922da160c033806b035e46fa035c0550012157403c8fa11f460244071806b243e10bc4f0846b006e230427a896b073501ae2b5804a80cf139c274806593c2487a025c0090086160c5d24043807245b40cb81ea801306dc03c9221007245b491180090956487c0258043212200f453b86e70e22019490e8f39085e464c2d3958480cb06dc911807924420024255921f009600e48b68043212200f453b86e90f2e13542148444808706dc911807924420024255921f009600e48b68043243a135402784f91dbe4af4345803326fa48946fd80530271013e01c916d09aa06dc0a2919302ce034c24590c7222d012e01c850b21220574021c0b705ad0026004850b2122488c0db8039008602e490e404382a200260049227013a486c0d380792442023401c916d0086424401e80cb00ce0192021c009244e027490d804b009e010c033c9e90571013e911806b243e019c8c984f9007245b479c92bd243a4df426a89b68097033c06e40438012489c04e921b034e01e4910808d1e421ea49d287330086445c047804f26f209fc06182c905c2485a021c1a7007245b40a2819703060372004c09d2436069c91181b700f24884046803922da05142fe82c10012487402591170086031c0cb80c500ca424416b81671e72487c035842b0b9e3d7c24187330306485a032c065013d031601c916d0096445c0cb80c70012487404e921b0582069c911807924420234062909100ca11ec9e8921f07423ce48c940c58072002490e9223036e02e602a821d02ce3ce4080409fa6da29da025c009094a4872004c03922da135404f80670012464c0a88079244210a401c916d0096051422287950f361e4c212848d01fa14cc0c89369237d027e0a880792442023404e921b034e0b040209091007245b426a8441013e031c0679117242e489412584a723f216b42728876813f01e4910808d034e0b04214803922da135402593d10f321112020c0650902032c9b68040813b01e4910803922da027490e804b09aa10a404f90910902010406f86e8813f00e48b6809d243a13540a2809f244e3b2c42391170122431c06a91be813f00e48b6809d243a012c439920f036e0aec04f88430122023c8df8849222e208c409409fa41e01e491085f10bfa00e48b6921d09aa489423f88af09ca37e204ed22310e6483c0db8079244200e404e909105ae059c79c921f0856489401d8479108e210c913918924321b7c3038fea813b142c065803922da00f44398a770dd24f8c2529117032e0274297809f244902de79c816680f301e424e911680f300e48b6814500f247740649223016e46fc24c921d09aa12448c980d3218d02de03c91dd007245b40cb80b70e1a064a05bc73702fd01e601c916d016e42440628079017246fa03cc0b72122051407f921f08f625fc37687bb0dd21e5c373879d090e01e4911803922da152424c8579243a139c26a842727123d4c29884490966176c15e40ff890e02dc03c9223212203fc13a91be81ff031401c916d017306540a640b7817202dc96d40b9838a487c07f919308e602e491240ff807245b40a28157043a007402a8135243a3f3443f40b9a43e109c01c916d09aa01ac0218087028a034c276810327123d4c05c86df2a6a03fc00b89e90e261c6c17f920f0f2e1efc0ec8449096214c2081c4d500861e7c06fc7970889032601c916d0086051406381a9032e160c39a40b7807245b424c921d09aa10dc235889d0e8a131c05b80c9064101e684880c500f10326911803922da487426a93ff0e9a47244a583551f5e056c6fd8e4f0902160c848815723b902de299803922da051427c8549232646fc0d588e480f34884848803922da00f40a28fa11f46127424d8499222e4874240807901be1b9c3748197032a1dfc38893e323ba) (q (ReplayFast.packedGroup 6 0x369c5d3807710420324531876681971a34064c319071a1a04712822300a6332c0778f410ab63f0c51040c78a0e147c0cd8387162103160028ca28173014c05c8da71c2e1a0432b8ba703823e0a05cd43d14f209bc4d640af8d96048a055c521007102960578cd7007e1b2c052812319a2056c1b58544809f00fc0528331159500fe3f388a1009e334c01f80a4809f013c0558cd10bba3282055c01519ae0294032c20f0e71013e0578cd700de16bc05780ab19ae3394401929910161f8c66c8c8f014a1f9c2ff87471882019494d8221013a0efc014804f0cfa14ea057c6c70d0a328465d8517234e2b2a055d22d11e602965b98be8813f1964202409d813e363404e80391aba148c2848af10de235d204fc09d1aad00662ad8018813b02746c68d5d013e2bc428b94651ae9027e04e91a71b1902760558d5d0a2a049c6ba407d9dea403c23b900480f300540df4073a3e647bc23b907a80d700a49c1406995962b1c561806928ca2b42034c527159501861ee815a80b354ec2d4404f861a0502014c04f00d21a7c002806b00e6007c186943700b21524014405980d601a434f804f00e61564361817300c212a430d80c327a60164a6c8cb280e7156403486c302e6013c34f8073078e1b1c365830a80d70014030804f00d201ac03a406180c2156403486c302e6112c22884530d3e013c3658073006e1b1c061827300f10186030855900d21a7c3618173009e01cc1e386c70d96030c03cccb3061501862ac80690d3e1b0c0b9804f00e60f1c030841907a211641cd83a5086a01e414240618f06007c030805528da095203cc069009e1b0c36586c70d3601e42bf407380620bba035c0690d861b2c34f869b009e00a42ac81730afe131c24a89a7112a4a7c33e891880d303140398069009e1a442ac806b014a00844d3809d0172027ca0080af00fa0f8c42740b983c2019a039c0c5009e029404e80690d221564035802101721944a13843f06ce03a403981e50afe2324337830a818b01a402786910ab201ac052802100520f0c05cce6f272a12a2052c559014a0b4499483c6814b013c034820500ce19542ac864f280208540528649098e151c2b692bd075e05cc9e3866906a61ad403782e6814b195403482150ab255bc44a83c7030a0292034c55900d2193c2d485ad2abe191432386390b2255bc083818509323d7204ec559013901a62ac80690542030c04ec01b0dc60caa034c55902e6182c02780690ab202740b980b90c3a030c169825304aa4f4c254893107120dc418540b98ab2500431a83d909a502de01189ce813b01a4348855900d6025424a80290a9202bc04e801f06263b94219899710d902be01480950c7a02961d7860b014a265c30e409d8ab201a4348806b0052152404f8095013a0296061860b2a25027e3518635259d0276a1786910ab201ac014843d009e5004325830d00fb4bd418540798e0e0c2a035c653275d01a6027806704e6024c0614067884209da027c559076a1a4402786a71f220484154854b05e618d41da82a90c02211c30e404f8ab20ed4034869b0d8605cc03380a500d6061403c886f0546013c32a821a809f00141da80790d3601a42ac86c302e6019c027886f05460294035857f030a1a4446b89e5076a21bc151820100fa1b2c361889119660e4203ecb8f02c501e62ac86c302e6152a035c3b51eba19243dc856c80d3013c1da85590d221524034806b0d4d01a61da863500d24e2a035c2f300d6125404a89e5076a0aac3ad80a504e200da035c04f092a15241da8031003a0c541d5806990e64b3a027c04f0ab24ca4168854d0c66133403380a50659019e2ac83b50d223bdc25a80c2809f001401440418aee456a01ec05724ed00d632c81c90b79008601a8021043d00e601e804100ce013c01e8389297630c401c8688809f2ec41fa804f000a32bc58d81cf022603cc39d40678d8e00f2027c067009e36d401e80692666345a034c069000a32bc01e826d03e6167c39c8e4880d300f4a5d8a63186100f6727803d00d2056c724406980d2393c00a8005195e00f468b8ac503e6297403740699c9e00f468b865d297630c40028caf00d6392432780691ad62ec400a8ac5121a1a0c0f988050eea26946da92cb0ab238fc0bb8ad31efd01ae727803d02b501a6a5d8c31041e00f472794bb186208cc037403d807a019e72894bb186223cc917403d807a35ac7268e4f00a627bc32b92d31016200c91787e32532019c725858b0bfe31042dd855d08b601a47e983c680d338d44898df280cf193c02992d3061a52ec61883b50d2627bc33d9411239216343028207137a0eb42678e3501a238fa01ec03d009e36d47268e4f00a6019c7288d970bd60192033c9ef069501961e283ee809f1b2ca5d8c31024648ba021c2f5077219dc58b820b06f901063468db4807b001465740398c7249f4917400980864244027921d090200240a28039009e3f348b6921d09aa2c240218169025a01e49108041244612b42149091007a1114032879480830024027921d00864244020803922da051427c84f302d2138426a84811611002602180410012477401c92bd005e00cc0348067244615fc0e881cd05e20592034c04f02b9019e01c916d0086424401e814500fa01e491084ad00824af4019804f243a10a437380658f2612341b785330312) (ReplayFast.packedGroup 6 0x12fc960804d006608d409883610ab60dfc1ff802b09c603c40258083030a1fe425283ea810700ac026818b1966030a019c02f009a156c05b86510c863bdc412402f80ae12fc34b839d0122020c0178033012a029c11f809112ee020a04ac241121d020e348863f0d1e19f4041857d29661412048c4690092024401d87af0e050246348868f0afa12fc02b8697073a18fc05b867d13ce08040824049816e56a402493852b1e12fc32885c529510126ac7865100924afc34b93a280af015c09784bf0a4a3b3c22980be80af015c026816a809719f409880ed00960d8202bc04d097e194433e809100ae174c03a80b71472165c0f694348123015c25f8227009a025202bc057019602dc0868a39009a01d40878091016e043451c80cb0b2a2baa087c16b0b2d032e05b810d012219f432880ca821b024405f84bf0d2e137205fc04d079602dc33e84bf0a02481421792bf270a007625f8651003a06b2048c09100be043a04ac693021902468da80910ab6164a048c1310a5901d603a820f009a0f2c048813103b616b2048c0b700ea08e451c40818d1a02dc33e84bf0ca20244040812f0b9a02fc1ba835d0d2a07a4158408181223f0c25f8081012a043e002801d021d02de05b8524821b0bcc10e85de816f1294187830d060a0c4402684bf0ab602dc20082e9027e209202bc057009a0afa04acf1701231a7454340258252009200ec10d0262007433e8a270652572c048824b04920252048c10d012204c4188867d06b5024600284a50cfa00cc015801d00620414194810d0122044c095825112ba15f2095c02b006246ac02682a7059a030a086c091000a044c26d82d7000a044c108802b046a1e92083c147020d0256265831106fe029c2e24091806200ac01989cb02e20244a08832881230c4400e802b006202441b894a90482029a048c64f070616942f2403586961554200835300760254017809301221b0c27386a906724cc426192bf129604ec0978371233e474c921927124da259c1308b93085612ac38987190e3651643e987a7091e182423385f30069037601d808f012602440d88a0b1179028e1ef836b217d014612281cd0d96090402892d70146551419781d307be549a051d43b084501461238051048a1b2c0e6842280ab127c7958f2d0d4d014602894f104760b4c7e74051845e0144352814900aa0ee41d8875f048a001412080a280ab139402a8a1c814750441dc93d30d1a127c05188cc80a30914123800500a24b241f986cb08460c9c16b80dc820f41740a791908207116402d82aa820317dc73e40eb800a32fa04fc71d01d603bc0029473002a09ac0c785f701fe02ec0f983230ed6203c96981d701fa02ec13181f3013e0d5a07ec0fd023903ae07585270a22066a075c0e704d617dc07540ff80ee03f629380eba66e01da074c1630649039638b8ece81c700141c540e180a61a0a06fc0290ab6058c07384510649037612c84e481ab17dc03b4073881201ca05fc375017d0066200801881a70dc41ac40d186da1b5a066c5ed0315032e264817a819324f411240c781e65152062d0851f8501d634a8122802302e403b8011266601d4062820f076a0bcc57a40c58f9a11042288455089a063418686930c9e00a403583c70192031406380e11545031e063812b12950316067880325322014181876300a603bc3808ef124e237cc6fc80c51be1031e32780530876200c94c8b0b0cb2032406385ff1c3614746fc40c780621ab42ae83f925720f3203ac0770172004418680c70b1a163c01485ad2abe01ac9408075049208f414f959509524da435287f680eb01d430e937904b60d32063d2e500ed004699980a1002247242d681f30196031c61540cb802a10ec40287632852358c2fc8bfe802300442d281f326660284a2980c90196031c00a89430bf2358a063d3330f19004697c9333014209ec18c941114ba0ef422880c9018e0b6425284a30426185c0728371019600443ab80530861032e1a48c2a819338cc70f851d1bf9031e0638ba9171a2eb45c0865f078a005437040c7818e1edc585865f078a0cfc9db80cf0861031e6d68da50a3a3682050d2f9041e4a0405084a505d102e603b81bd00ca02bc0378d1280ef02e403b8da7019237d40638e16817303241aa4077819237d405c8c2500ee357c34080cb1a1e0c3401480cd1c1e03447128053019e205440294e50bf21d8c18187c3076614e46518f41095e0c8c77881f7088d034606587bc819f014c96940cd80ee357c01483931c2d032e03b8d5f1c2e032c014839281971a0405c8c2527760a3c00294c9194503265d38e1700ee357c01480cd1a1e03246d380cb0d01033606693331c49033603b8d5f0192369c340805325a620343ec80291c1e385c27e92b6819301dca138d5e817303246d380b908be389205cc68100ee357c0648da7002a4b4c40287630136328c05c8d0f260e509c7a040c981720fd4064806f1c49032605c8d0f00ee03246af40cb87261f42064c3b50d26235c340800505e6011465185fd04da07cc25382aa81734ccc34080771abe389432b80530d0602e44028803077e1f0c94c938d02de385c71186810052383c1c9853d018b17a49bb4077818a03243408ba70196369c1e280770f92208458880cf1a1e033436e40cf8d8e1a042e68e170b8e066a066c6810196)))) (q (q (ReplayFast.packedGroup 6 0x505c494405b8eea1d8c044808b000a016c8be874111d9016e0028019011a022c478892f288e07cc2d682a1002a07bc24c9250809f3dac4b4404181120234020404d9ee621e2020c8ff1ed6242201ec7e722fa25f2003c599003202240458061117645f4458821706c6280c00384191e7e471201bc87d135200dc2fc88be806f001447b808b011200f4315895b00522664020898f006e006400e899d0a22265201ec99d03e600f44d085f7135100f600c851d0176263a01bc06f0033006403a805b107e001447b804d010200dc39592ed10ba4ccc4994037803201d402d883f000a23dc043804d01e602240cf4019803200dc01e8005116100f601b804d0032020403a80870632233c0e0804f105e073c07981a1116a0dcc0448087221246cc01e915e809f013400c8037119e3ddc397878f038202041c4804f116a46b454188e880b7469c04040378102469c01b85f910b500de002804d010206e402d80a5006e4ccc39788ed0f1e46b49e3892880b701340dc80810112021c07981990e561cbc976878f10ba0c8c02d828f2949016e9998940809f4ccc040404d8032029c4354019816e0062020c089011a021c4dc4019809a29940268041010201d4044808d00b62674517804f0072006439587270ee24bec2a0853d0a7e44ec507855d0c4218a4337801d09fe250408d8fc48033013402d8089010e01040cf80ef009e00e400c8a4f0bee2962027ca2f00ea26740408089011a021c2688f6b097203443e58a2d0e6206e47b9819f10a20acc027405b9126013602688ad114601044478089011a3e943e387ef0102022c082404d80ea01040408085011202340438005009a29244d989291eee070439587270e5e28b497692fb01961e3c25b84b9097614f41da8a0514521574337801d25fe13fc4ab936903424c1ca2383fd10ce03bc0f982d91f9a04b4155842f00b60092026c00500820204044808d009a3ddc39392fb1f4a28fc2fb806514650136026804100ea0224046808711ee26647d287cb0e623dcc4c78081012a0b2a020c0810d8e024405b804113120ed40408a6527be28142838685145102de9e380808083024403a838d008222b40028871112602dc05f888701ee20ac076850704322232076c991010102fe020800501da21c2020c041017e001405280ed959e02da05fc0410112021c00280a5281a00e2020c0bf0112021c0458f7713b61c9c9fd917d072a0efc0488081008200144944041800a1b0402088ed120a21042898068817f01d4044808710fa001407a404d8d3e0eec1da804d021a03b443c80bf111a1df420940ed810201d4044808b1eee1c9c94c93fb1fb2259417594490a2603b44208838821b020403a808910fa23dc4ad899522fa1dec3be872f1042031c17589e3107e210407640f591ee45f43bd872f1ee6263c567819e807f001401f409180ea0224045809101ea04344be89a91fb21dec3978f7714b10436048808100ea0224045810d021e1b1c088895b11ee0e54ad0836901d90446044808b1fb20484478410f821a02448be810f0bee25ba087c081012204348be807512b603d4042808d011602747bb872d0e5e1fbc3c78f3714ae215c183892e821b0204046808b0ef21fbc082cf370e9a215a07ac089011a022c43c88a3017e1de43f785f71e6e226442b94112b6607cc3158870817f01d4044808b10f23f6443e4091876a020404a855911ad020603a89af1152297c7bb872725f6020452180f5012102064548075135e297c7bb872727f602fc04040f581120234a168f6b1f4a288c4ff802f152903c607b803881db24cc1e2892e81bb3dac4f940d181120234045899d145e027401c8d831fb1032e044808b27f6032c4cc8a491fb225a2065d3fb25f60224046808b1f4a14fc7cf8988812b4dd438240838112021c7b9819f01ea01a203ac68d012a023404480830d1a290c03a89ff1ed61f2c39880871ee622a205fd17d012901d6041868d017e21845218089011a021c3aa892301962a544548075033a28b439384bb25f64fec511853d22fa19d42ae946b130501d603a80830d1a290c044808d036e0c5c34680cb152a02fc430875512461f2c3be917d083a260a065c08300ea1a3405f88610eaa248c5218089011a3e943e5877d22fa509c4c140bf80ea1a3428f89ff017e144c51140bf800a01d4041868d1486248c0438651017e2a5401788a903420fdc4a982e3130502fe044808d1f4a1f2c39880c7115102de7dc917c81071a3404140a78bf2228a041c8a90106025600289228107020c048c8e10bf22a22041c083068a27fa041c089010e3dcc39393fb22fa0206014898280eb1a3452f405786da034402540518f663aa2024c13b00920ec40e688ca80930bdc09d94f9009204ec028404980920bdc3d88c9b11f23f3a024c2f70d96187402482372b7e1854025c54505ee0f7c06e834a809304ec80d813b05ee014412940379eee21c2019c20f0da900be328804d0ab61fe2012c037112a56da00ec01d0092015c03a8081016e19f425f865100660094088800502c500960e7804b049a1c5401780530049012e80d80a680670074024809b00661a540e682308067012402b8075016e19f425f8651147204cc2a18fcc805f3fa41268702803b015c10680b7005e00cc015804b003a1492025c0b7005e28e4328867d00ae) (q (ReplayFast.packedGroup 6 0x1f9c5d583371bf2022e00e809e81130a5c57f818c8107020c0438e5f0d8200e40448b210a261a1471d4089810e4ea472f4083809649cc04480050fce16640438eaf1bd22f846a281c10d86240c4e183370ec21e2c1fd83bf0f6628ac0df8e9b010625d2044c599010e4ccc2e04087810e047402bc52100ad021e00b800a810b005c03740838b12162c75c404b8cea19ac3924019a1ee00641409122802f012c3628123002d020605e855b2166114407440178096005c01a88a500e9005e04086c507b61ae4a35804b0c9e0ec400b80cd1241020633a809e80ff39bc081404b8096056c03f811d0cfe0054040835501fa12fc20a93ff25421bfc372815306850206025815b279d01fe03f87b307b60ccc452895c80ff005c40f83df0f5a4b340514017802e027a03ac8d31f9d01ae36391a728ca4bd431d913d02f1019e0758bbf00ce38e407d806b1b8a39b428f851d165606fc9e389911cfe33bc6934067820239d40338a1b27920f0489e406b8d1a027c0df4067987e17e473e4065aa32495c6db8db900ca302a01ac6c32662026401a872480af149c01c405181c21964033809f00d60f7c3fe803500a214ac02b80e10cb219fc0568b4b003a1e02028c0510bee3a82035c06b013d019e04f806700d701ac093806b003a014c96980750a4e124c03b407580fe3a9a035c05325a6525a033c03500ce01ac01c8521023901ae01a805325a6147429387f280cf00d4548801d006a038432c806700d62574750406b8d86001434785fb18aa1ecc1f28a4a80cf43ec468401783aa261a000c001002d018e75e8bdb1d4a0a546c940618bf234b202cc059037606e46e5405995fa0704599404f8d524f1c01b404b87ba0dac02540479c82011c5e3404da99e31242fc8e90808f147407d8aee80873a2428e8e42807b1a0c4028763007a010606c8322807b1a0c402876328522e0c6b480fb0a3a0c8c0b693f0806f385401e80371d3e1bc4734850f1d1900f659b85291d1900de2938e8c803343dc20382872405003ea3b827c801b2d440ee837901f2252a003c64905f20c7c07785d3044e2252000c0010bee00042fd8a5911ba006400383f500de027c28e801d13f1000600c800707ea01bc0068001151e033c402872914b23ddc451400d8002006400383f500de00343f68807019e29d404f8019024e27742908a04801b006400383f500de00040068857010a0224046808b001e161c30f86250c4e038440287630eea1f0c01b864f282202540f980590caa14fc4cf8397063a00f4014820911e100f60028908806f001c044808d011629d4592896f005228cc7b5854113e64dfc509400f8032001c1fa806f0002003442b808d011617d42fe800f14ea00dc40280ce806f001c044808d01161dd43e18fd912de00a45198fa5149d003e00c800707ea113a006c019000e023404586591e6e0384402872914ca3ddc45640018002006400383f5001701bc01a809e8003002c42b8001100a1fac3ba80050032001c1fa806f011a022c537804f0b160f9453685f4801702144ae40018032001c1fa806f01c2196404f88570016000418680c10d1e00644a38575279d002e33f85d706f60adc9e74001806e006400383f500de19dc0f3800108da0fa409b400183ce010400c800707ea01bc070865910ae027c19c800b04f21d0c00092db19064fd2000c27f001a00040598089011a46f48e181ff0455002e00c800707ea01bc070865910ae027c32d8339015202d405880b3011202341f486131ece00f48e1800b2306003c27c91da8083006400383f500de038432c8857013e19dc01b81e103ce54e49da93e5053a04dc2ec803da5b6011c9fa4037803200548e38019000e0fd40378015013e19dc046808b26a24d4c51392db24a1001e00c8007007a005401b804300c6251201bc019000e00dc0ad85f7019e2a3c3fe80408087006400380cf00a600f401b8a750ffa010a01ec019002a00dc97c86cb024600f4046808b0caa4e0c033925080871a0c32c88568083473c42b403d8032001c02080cf000a010c49480370112022c1ee898922fa18ac3bb81f325da2974456957b007a28140fc834511d1010601b80410d960234043808b02464be4026806722421274928404d802a0062020c01902b6001c0204043803200dc101809e807b006400380cf00a600dc01e8a750cb6080c5094041928a197400a803d8d060062003c037100a010c01e80050eea010432883450aae001ca00804e800f1dd400c800702b501063ba872900820184026896322fa23fa026c01902b61dd43948089011601344788871010617ec1ca836d07ae22c2026c7750e520224043917d00990186030801880830224043891513e63dcc44c403d900a1f0c00c8089011a001401e804107ba056c06e8a32807b20143ba8005003201ac01e815a80d7509c027403d8eea17dc1ee803c809f46a448a40418f861dd4044808d008201ac8be804e800f17ec003406b8f861dd44b1917d0081010e02186cb0c9e4c0c00c805b002a023404384a7227d016e332806a808720143e1872901120234043805b00ea1b2c04e800511e202041dc804313123e944b493df282901d600288050eea45f43948089010e022c438819d072a06dc1df841f116217e401e405b815e016c3ba8075010322ec2fc897c80eb00148be808911da) (ReplayFast.packedGroup 6 0x149c05240218a52000200fc443000100462cd8031003e008c28c80e50049002e002800b007600445b480a5009e00dc0108c731002519465c401180164ccc005804f007a00ec005803700222f145bb8aa105f60f241d4883301de00ac0628bba802300f400580111a522b7c28994651a45004601e801100b200dc01d800b26b2099ca3286c8807b469c005403b8016004401d91a715f900ee008800b1b96144ca328dbe80434ccc005c0110016372c6e88011000a323428e806500de373c00a85f90bee303c6e6801d00761e1c05d817503e600f2005c011000a00840528bc51d1601bc028800b006e0cfc04e804301560002021ce89000a00ec4e6400b8022002c4e4403b95fe016c06f845101ce04241b340218042275474d85f915fe313a010c5270001004601080110076311c2fd8e851462077a01dc021146200443a58264804300ec010809f000a010c3f385f70bf233240578be68087004402a8043003a013401d8021002e00dc32b801100a6001401e81f30101010e01d8021008617dc2fc8047015e14746174047807600840088053008e35fa02ac0110cfa0dac422404785fa011a022d267217211dc935403ba6660042015c0f301ee2eba010c02b13a90046010868d00760044010815b1c821474742401180420044022815b1a56005400b8037158a4b4c02f81f3100a52143ba942704ba015202fcc49002e00dc56292d3100a0a243ba942700ab56846bf404580421a3401dce930d1a01ea010c0210d1a00ae0578bc08043005c00880af002a028c0308bf4802300143468ccd02b633240578b7317cd00261a9834a800700ac01086a10d461a6c000800302c22f5c262847908fe3ccc0088f30800700ec0158021001219343288653049a122c5358045048e24c400486a305561a84327869b0c9a13147918f271e62000c2d0828d18c1011601086510ca60584089403b8ca200d602b800080573f9c000802b08f23f82015c001002201da010c62d0ca21934392863300560004010847b007600d4280403b97ae1944326894b0e4a13e479981551fc1008601d80211d9100ee000811b00760214774403b8c9e18b432686510c661c945eb850100be3b1a015c62d0c9a1944319802b09f61c92015c001005600d603c80118012193c3518651085e106c737807f00222f5c791402b8c5a19343288633004213fc39240218042002476e86a30c9a1944329802b09ce105c76380db022a402c76182ab1da20a34466402b8c9a194428640219dc2193432881551d8e105c27387248023000432880571f4d002630c8021001209141218ee0801300ac004846f00560044000864f0c9a00d445b82f3037e178462e403580aa00d401080151de900d60158021001219340df846f008900ae318862d0ba21af400480210d42091411e8ef91dea3b441bb8015004200243a28eef0c9e193445982991dd23b642d085f11d71008601086a100120ddc04b807c80430004010847b201d0086242800080230004004864f0c6218b4328865304fe0044010824b1cde08f49068471007500460048011005600d44f0807d1dd20004042c47f1de901f6004803513c2000403cc4850902401201ac02b000200d4252803b80fa00ec37c8eea807711d423e8ee8806b3c7478a847d1d8500ae122824f005618b431885d50c9a00ec7f3402b848a0024318862d1e2211ba008c01104fe00d4015807880ef11fc7ef402b800201dc015847f1ff901e601a900f00ef0b0c0048c65257900d6000803508fa11dc0159004806b00d477a8055849e3f9a01ac479000100ae1618651073609da008c0970002002435086310c5a19341bb8011005611f401a82450baa00ee00a8055037d00d676c82871da100ae7cc82871f8d00467ca82871f7d002617b864f0c9a0024179830a8013002435086350d461a6c3288653046a52a4305801b005600ec41a81170989002632786510ca60bcc0048093011e00ec09f80771f323f1c78e8087050e172c46f88eb11b217fc8104009806a004432682ed049e1fd47f38fe1001216dc03c40358022193401a8077037e02147d882ed0fea403c2dc861920410216008864d006a01dc0df82ed0fea015630c88b6806b004401a82f7010a194432682f30d42193c351869b0ca6022402980e304ae0fc4805805481133e641248fe6810b004401a82f709ce1a84351869b0ca2194c0f9825719f2014c20b8113098900d617b803505e61934327830a80ef0bcc327864d0ca600ec09f959f1f31017e02f8b52808b3b5477585b91df100d600886352951004611e82c505e6090c01a8011047500d6016860a80233e3c7f380531f4d0006000874d002100060428077000217dc71440018112000422f80108003004403580770216023401a8089002201ac02280770bfa17dc68889d1000236aa01ac0351c62021406a408da6660042044c01100d61b72000c3c905f6197c2c4901d04da206c40e882103f607d42cf87630ff61dc43f087910b764c1c06b8fc907f610b409e84ef034a0002042c06b002100d69e380118122023403b80850672001401a80890bf200445f2408980221f9a042c08900ee0054042806f013602e432e8683100a1d8c04a85f90fce028e53e8ac4812b2f940a19447260e30740f980ef216502460468aff00ed0236044815b000a014440282a50bee))) (q (ReplayFast.packedGroup 6 0x7600e8038800b0094004806b1d4e00e400f8005266601c41f6926324f20e242318b41004e45e2010c55b004653ec358401b80362cc40218b408037006c0108e7280535194004402781e20292012c68d0011006600c9511168100662b48563164d003e0358009801e0264004401180320042004c00f15fe00242324023824e5194007400780461d34003401180160042011c451001d001e0118451000d008e363868500d600340118339000a469c16b8025004e00a40158b2916921b6c0348b0116720bec2b2834129924eec11093b2805700ac56380a48057199c00682fb003600c47358e7b0792070c25e85b5094100a60338eb71d42336c5a18ddf0aca0bec08f8e3c804f004c033800d004e2d3c2898eac804f010c6eb80a516764d645e74023a666008a012c385046d008e01191a7004a1b1c342806b004e34942898ae2804f004c011402580d6004c6994023a66634d4363868500ce469c2898ae4800f00ec0098006800311dc000401d8a46000200dc5170001005e22e80008017155c00540098bf2002200ac0730001003600680150c2253bc1f38675053600a42bc401581861b0c00b8a530029005e0028aff076a0aa2006d3c7001200342fc801701321192006c0a10019005600485f90045003e004800d8bee001a004ca41000200340158033001200b400e850f004d0036019800d005e0094520802b038200143f3804101de039c00b4009805600340178009002a1f4401a803700120054006802f0fa215740149165003605bc0364007801e001a01dc00f037d00de0078364806b003c80c4033801e2f82017c00f1bd100b60078d448057003c7574027801e3a02012c00f18d1008e00788e28037003c6cd4015801e3b02006c00f002a366c011800b0036026c3f38be1004a003c011800b1d5e002400d809b0fce00546cd8ec1052a00340fe8d4506da00743c28e81077e1902012c1772aee0e7c4ac40238d22006c1dc86cb0ab200aa00dc00f0232003c00287e7013207f472f8be1002a366c0048ec11d5e141c740801b1a8a00dc33182950016131c2ac803c8037003c54581de802b003c757800f284e4a0c72f4009801e00246f48a8b00e9003600783f70019004e2ee800080130054004800f1d5e003c5f080050fce004c0fe81c100360104634401b801e00143f38be100260fd4041800703fa351472f89030ed21cbc9a5809722f60b6401989c2802f003c08c4015801e3abc0078d9b000a1f9c5f081c10026397c025957b15ae299c2838763001605bc740878b1e9615dc0ac83fa8027026400780070c06003c757800f000e0fd4041802f001e010c740400f806a004c05d801b006a008c00780150b36034c07f40158036009400a8017001e226c4d181c114a1009600b81d0802b008c1b8805323cd004e012801500a220143b18729004a014c00b800f03e6004c002802701de0d3c02e832306e207845b68c9117d600fc921828b2695009e01a8025001e4ffc07f4025813200d200cc4c10015005e00b83dd0045005e012800b0046004c02888050ec60064016832f000a0dac0248017006a003c55a8cdd074e097c16e80ef0afe009c24c8970805b001400781f3156a50a466e402580460dac0098017004a4f4c17b80190f6214cc01a800f0002006c16e83350af611bc2528044804b00b4009800f003200945ad402d8a66008c02888050f860dac0098017006a003c012804900322adc6018c53124e08b461e4025804a006600c81df00450096011836b05ee14cc00b8035001e006c11683350af64954148912e8037003c9e7401980460dac0098035000a003c01680930036023c200821f11aa0bdc00c40138046022c01a400f8002015c0ad808b001d00462a6800a801f00042cc85fb0a4e0492003c03b000e00340078d93004a2f6a003c1190022002c026800f000e018c69f4007800e378c1dc804d008e00442bd800b1d4a3af473c856506da3f940098e570d96135a009c00f1b26004c01d4011800e378c3488010808f011c69f804d001e018c00584c71b263af41e7866300760d542ab8fe301de00f2023c0071bc60db42a28118802706cc5ed40118ab204641dc8010801f00a40038de314e6003c08c40078232011c026800707ea3af436c801304ce34fc00e8354809b3ae402385f918c200bc1aa40479cf23a94021c50f0001001e01494d71d7a364c01d83f5000e004c24440118d9600aa003cea517b603ec72b80ef0382001c3b487d91fc6002c9ff8e790abe1612003cbdb01f6395c0778fe317b603ec72b81c10016001c6c9817728523fb40f98ebd005e39e4493855f09761f2c98887910efa025c1fe8a3b1efd001e5ed80fb1cae03cc5a38a73000e0042020c29308ae4d2a012c2fd01e60c7c3b4872f1d4a0fdc0dd80c7001605bc2ac80251e963af408c84891bc60d14064403d92b2097c0b7876129da153a01dc00519bd00de6a28d9b079e3b02018c35100d60d4401b8dc9004601444028763000a322c0188afb017a07cc02040378da20002018c13b03e20002001c0031f1100ae00186a6804b3a942898e78801f0ee41ec800e804700d404c801580de009401a815b004600042938fe301de005419e40258002015c2ad8023000200947e180ef0016056c00b94270a4e02747538bcd1f3605dc4ac402582b603fa011c0010136) (q (ReplayFast.packedGroup 3 0x8c005800d08c2003c0138025005e000c00b801325190006006800f0016007c0118001002a0094009802e801700c4008800b280d00c6011800d0afd00062308015004e000c94692870002435a00fc01f0ab6137c015c63b0055006e41e801a805b058400d401f8036057c00f4027804e00c401683b68007157c2b48002804b00941144031804a102a017c025081d00b60128a9e801322e4004402ba6560022013c0250061007e01281ca803b1b1c004401b92f60022001c00900d63a9c00180130e9a3ab2001c0030046006c002d1a70011000e004800500d63a9c01c801f0d8e17ec62d8003003a2d041c484a324d1) (ReplayFast.packedGroup 2 0x14000802902f1000600e800900560004001802d1d9d000e000802b00360b5c2704001800a0084007802300160034230801f17220004001800723ee041c00c400f804611bc002802300160034230801f0002000c24c800723ee47d429b91b88007)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37226 : (runProg 6 (evenMask 217) (s37226,get4 s37226 0) p37226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 52] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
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
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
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
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h78 h79 h84 h102 h104 h108 h116 h117 h120
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u103 := (R u120 (R u104 (R u102 Z2059 102) 104) 120)
  have u100 := (R u120 (R u104 (R u102 Z2068 102) 104) 120)
  have u112 := (R u120 (R u104 (R u102 Z2070 102) 104) 120)
  have u72 := (R u120 (R u104 (R u102 Z2072 102) 104) 120)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s37226 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3854,Z6608,(R u1 Z4 1)⟩,⟨(R u84 Z891 84),Z4584,(R Z7510 u116 116),(R u84 Z891 84)⟩,⟨Z1634,Z5227,Z1634,Z1634⟩,⟨Z2839,(R (R Z5673 u100 100) u112 112),Z2839,Z2839⟩⟩,⟨⟨(R u84 Z181 84),(R (R Z4074 u78 78) u100 100),Z6795,(R u84 Z181 84)⟩,⟨Z1077,Z4704,Z7797,Z1077⟩,⟨(R u44 Z1833 44),Z5334,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u44 Z3079 44),(R Z5812 u117 117),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z469,Z4276,Z6923,Z469⟩,⟨(R u57 Z1248 57),Z4832,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2239 u108 108),Z5437,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3385,Z6034,Z3385,Z3385⟩⟩,⟨⟨Z623,Z4414,Z7179,Z623⟩,⟨Z1436,(R (R Z4967 u78 78) u100 100),Z1436,Z1436⟩,⟨(R (R Z2453 u79 79) u103 103),Z5561,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3608,Z6328,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3886,(R Z6710 u116 116),(R u65 Z23 65)⟩,⟨Z917,Z4614,(R Z7591 u28 28),Z917⟩,⟨Z1657,(R Z5250 u100 100),Z1657,Z1657⟩,⟨(R u57 Z2940 57),(R Z5693 u100 100),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4106 u78 78) u117 117),Z6820,(R Z270 u38 38)⟩,⟨Z1119,(R Z4743 u78 78),Z1119,Z1119⟩,⟨(R u102 Z1959 102),(R (R Z5356 u100 100) u112 112),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u126 Z3205 126),(R Z5838 u112 112),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z514,Z4306,(R Z6980 u116 116),Z514⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z4864 u117 117),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u44 Z2256 44),Z5472,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3445,Z6108,Z3445,Z3445⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4447,Z7258,(R (R Z678 u30 30) u46 46)⟩,⟨Z1485,(R (R Z4992 u78 78) u100 100),Z1485,Z1485⟩,⟨Z2576,(R Z5588 u100 100),Z2576,Z2576⟩,⟨Z3645,(R Z6410 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4000,Z6733,(R u1 Z39 1)⟩,⟨(R u84 Z999 84),(R Z4636 u117 117),(R Z7645 u28 28),(R u84 Z999 84)⟩,⟨Z1712,(R Z5281 u117 117),Z1712,Z1712⟩,⟨(R u121 Z2959 121),Z5762,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u71 Z328 71),Z4204,Z6850,(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),Z4786,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2115 121),(R Z5386 u117 117),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3291 126),(R Z5871 u117 117),(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u44 Z550 44),(R Z4343 u112 112),Z7037,(R u44 Z550 44)⟩,⟨(R Z1363 u28 28),(R Z4888 u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2321 u61 61),Z5498,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3498,Z6172,Z3498,Z3498⟩⟩,⟨⟨Z774,(R Z4484 u100 100),Z7323,Z774⟩,⟨Z1554,(R (R Z5025 u78 78) u117 117),Z1554,Z1554⟩,⟨Z2651,(R Z5618 u112 112),Z2651,Z2651⟩,⟨Z3733,Z6468,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4043,Z6764,(R u65 Z71 65)⟩,⟨Z1032,(R Z4668 u112 112),(R Z7738 u28 28),Z1032⟩,⟨Z1788,Z5301,Z1788,Z1788⟩,⟨(R u57 Z3030 57),(R Z5785 u117 117),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u65 Z422 65),Z4247,Z6888,(R u65 Z422 65)⟩,⟨(R Z1206 u56 56),(R Z4806 u112 112),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2186 u108 108),Z5407,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3333,(R Z5990 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z586,Z4382,Z7073,Z586⟩,⟨Z1393,(R Z4937 u78 78),Z1393,Z1393⟩,⟨Z2403,(R Z5527 u100 100),Z2403,Z2403⟩,⟨Z3563,Z6244,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z843 65),Z4554,(R Z7446 u28 28),(R u65 Z843 65)⟩,⟨Z1588,(R (R Z5052 u78 78) u117 117),Z1588,Z1588⟩,⟨Z2680,(R Z5639 u117 117),Z2680,Z2680⟩,⟨Z3787,(R Z6542 u28 28),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3861,Z6628,(R u1 Z9 1)⟩,⟨Z899,Z4590,(R (R Z7529 u28 28) u116 116),Z899⟩,⟨Z1639,(R Z5235 u100 100),Z1639,Z1639⟩,⟨(R Z2849 u56 56),(R Z5678 u100 100),(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4084 u78 78),Z6800,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u54 Z1083 54),(R Z4715 u117 117),(R Z7821 u116 116),(R u54 Z1083 54)⟩,⟨Z1885,Z5342,Z1885,Z1885⟩,⟨(R Z3120 u108 108),(R (R Z5819 u112 112) u117 117),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z481,Z4283,(R Z6936 u28 28),Z481⟩,⟨(R u121 Z1270 121),(R Z4839 u100 100),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u44 Z2244 44),(R Z5445 u100 100),(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3412,Z6050,Z3412,Z3412⟩⟩,⟨⟨(R (R Z647 u78 78) u79 79),Z4419,Z7190,(R (R Z647 u78 78) u79 79)⟩,⟨(R u84 Z1440 84),(R (R Z4975 u78 78) u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2509 57),(R Z5566 u112 112),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,Z6352,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3974 u78 78),Z6715,(R u65 Z27 65)⟩,⟨(R Z942 u20 20),Z4619,Z7598,(R Z942 u20 20)⟩,⟨(R u1 Z1666 1),(R (R Z5254 u100 100) u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2947 57),(R (R Z5698 u100 100) u117 117),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4115 u78 78),(R Z6829 u28 28),(R u7 Z302 7)⟩,⟨(R Z1127 u118 118),(R (R Z4747 u78 78) u117 117),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R u102 Z1975 102) u118 118),(R Z5361 u100 100),(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨Z3211,(R (R Z5843 u112 112) u117 117),Z3211,Z3211⟩⟩,⟨⟨Z519,Z4311,(R Z6990 u116 116),Z519⟩,⟨Z1326,Z4870,Z1326,Z1326⟩,⟨(R u44 Z2260 44),(R Z5481 u112 112),(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3452,Z6128,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z714 7),(R Z4455 u117 117),(R Z7276 u116 116),(R u7 Z714 7)⟩,⟨Z1496,(R (R Z4997 u78 78) u100 100),Z1496,Z1496⟩,⟨(R (R Z2608 u116 116) u118 118),(R Z5593 u100 100),(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩,⟨Z3661,Z6422,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4012,Z6745,(R u1 Z43 1)⟩,⟨(R u84 Z1007 84),Z4647,Z7654,(R u84 Z1007 84)⟩,⟨Z1736,Z5286,Z1736,Z1736⟩,⟨(R u121 Z2963 121),(R Z5768 u112 112),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4221,Z6857,(R u7 Z337 7)⟩,⟨(R u71 Z1165 71),Z4791,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2123 121),Z5391,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),Z5962,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z557,Z4350,Z7044,Z557⟩,⟨Z1373,Z4893,Z1373,Z1373⟩,⟨Z2336,Z5508,Z2336,Z2336⟩,⟨Z3505,Z6192,Z3505,Z3505⟩⟩,⟨⟨Z783,(R Z4492 u100 100),(R Z7343 u28 28),Z783⟩,⟨Z1560,(R (R Z5032 u78 78) u117 117),Z1560,Z1560⟩,⟨Z2657,Z5623,Z2657,Z2657⟩,⟨Z3739,(R Z6488 u116 116),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4048,(R Z6769 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1044,Z4675,(R (R Z7746 u28 28) u116 116),Z1044⟩,⟨Z1805,(R Z5308 u117 117),Z1805,Z1805⟩,⟨(R u57 Z3034 57),Z5795,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4251,Z6892,(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),Z4812,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u44 Z2194 44),(R Z5414 u117 117),(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3352,Z5998,Z3352,Z3352⟩⟩,⟨⟨(R Z596 u108 108),Z4391,Z7083,(R Z596 u108 108)⟩,⟨Z1424,(R Z4944 u78 78),Z1424,Z1424⟩,⟨Z2413,Z5543,Z2413,Z2413⟩,⟨Z3569,Z6260,Z3569,Z3569⟩⟩,⟨⟨(R u65 Z851 65),(R Z4561 u112 112),Z7454,(R u65 Z851 65)⟩,⟨Z1597,(R Z5201 u112 112),Z1597,Z1597⟩,⟨(R u54 Z2722 54),(R Z5648 u117 117),(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3800,(R (R Z6564 u28 28) u116 116),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3866,(R Z6648 u116 116),(R u1 Z15 1)⟩,⟨(R u84 Z904 84),(R Z4596 u112 112),Z7569,(R u84 Z904 84)⟩,⟨Z1646,(R Z5240 u112 112),Z1646,Z1646⟩,⟨(R u120 Z2860 120),(R Z5682 u100 100),(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4092 u78 78),(R Z6808 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1092 54),(R Z4720 u117 117),(R Z7842 u116 116),(R u54 Z1092 54)⟩,⟨(R Z1895 u38 38),Z5346,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z5824 u117 117),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4288 u112 112),(R Z6949 u28 28),(R Z488 u78 78)⟩,⟨(R u121 Z1277 121),(R Z4843 u100 100),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2248 44),(R (R Z5450 u100 100) u117 117),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3422,Z6066,Z3422,Z3422⟩⟩,⟨⟨Z653,Z4432,(R Z7200 u116 116),Z653⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4982 u78 78),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),(R Z5573 u117 117),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3619,(R Z6364 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3984,Z6719,(R u65 Z31 65)⟩,⟨(R u84 Z948 84),(R Z4624 u112 112),Z7612,(R u84 Z948 84)⟩,⟨(R u65 Z1692 65),(R Z5270 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 Z2951 121),(R (R Z5704 u100 100) u117 117),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4191,(R Z6839 u28 28),(R u7 Z308 7)⟩,⟨(R u7 Z1135 7),Z4774,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1995 7),Z5376,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z5849 u112 112) u117 117),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z535,Z4316,(R (R Z6999 u28 28) u116 116),Z535⟩,⟨Z1337,Z4875,Z1337,Z1337⟩,⟨(R u44 Z2266 44),Z5487,(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3458,Z6138,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z722 7),Z4464,Z7296,(R u7 Z722 7)⟩,⟨(R u126 Z1530 126),(R (R Z5014 u78 78) u112 112),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2617,Z5608,Z2617,Z2617⟩,⟨Z3668,(R Z6442 u116 116),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4023 u112 112),Z6752,(R u65 Z63 65)⟩,⟨(R u84 Z1017 84),(R Z4652 u112 112),(R Z7676 u116 116),(R u84 Z1017 84)⟩,⟨(R u102 Z1755 102),Z5291,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z5773 u112 112),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z387,(R Z4228 u112 112),(R Z6867 u116 116),Z387⟩,⟨(R u71 Z1172 71),Z4797,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2136,(R Z5397 u112 112),Z2136,Z2136⟩,⟨Z3319,Z5974,Z3319,Z3319⟩⟩,⟨⟨Z573,Z4362,Z7057,Z573⟩,⟨Z1379,(R Z4899 u117 117),Z1379,Z1379⟩,⟨Z2345,Z5515,Z2345,Z2345⟩,⟨Z3521,Z6206,Z3521,Z3521⟩⟩,⟨⟨(R (R (R (R Z808 u72 72) u78 78) u79 79) u112 112),(R (R Z4497 u100 100) u117 117),(R Z7359 u28 28),(R (R (R (R Z808 u72 72) u78 78) u79 79) u112 112)⟩,⟨Z1574,(R (R (R Z5038 u78 78) u112 112) u117 117),Z1574,Z1574⟩,⟨(R Z2661 u116 116),Z5630,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3754,Z6508,Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4059 u78 78),Z6776,(R u71 (R u65 Z126 65) 71)⟩,⟨Z1054,(R Z4680 u117 117),(R (R Z7757 u28 28) u116 116),Z1054⟩,⟨(R Z1817 u103 103),Z5317,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u121 Z3048 121),(R Z5800 u112 112),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z446,Z4259,Z6898,Z446⟩,⟨(R u84 Z1219 84),(R Z4819 u112 112),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2207,(R Z5424 u112 112),Z2207,Z2207⟩,⟨Z3359,Z6008,Z3359,Z3359⟩⟩,⟨⟨Z602,Z4400,Z7107,Z602⟩,⟨(R u84 Z1428 84),(R Z4950 u78 78),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2425,Z5549,Z2425,Z2425⟩,⟨Z3575,Z6284,Z3575,Z3575⟩⟩,⟨⟨Z859,Z4566,Z7471,Z859⟩,⟨(R Z1604 u79 79),Z5209,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2735,(R Z5664 u100 100),Z2735,Z2735⟩,⟨Z3823,Z6576,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,(R Z6668 u116 116),(R u65 Z19 65)⟩,⟨Z908,Z4603,Z7587,Z908⟩,⟨Z1653,Z5245,Z1653,Z1653⟩,⟨(R u120 (R u104 Z2914 104) 120),(R (R Z5688 u100 100) u112 112),(R u120 (R u104 Z2914 104) 120),(R u120 (R u104 Z2914 104) 120)⟩⟩,⟨⟨Z259,(R Z4099 u78 78),Z6815,Z259⟩,⟨Z1105,(R Z4735 u78 78),Z1105,Z1105⟩,⟨(R u104 (R u102 Z1951 102) 104),Z5351,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u126 Z3199 126),Z5831,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R Z492 u78 78),Z4295,Z6962,(R Z492 u78 78)⟩,⟨Z1288,Z4859,Z1288,Z1288⟩,⟨(R u44 Z2252 44),Z5467,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3428,Z6080,Z3428,Z3428⟩⟩,⟨⟨(R Z673 u30 30),Z4439,Z7224,(R Z673 u30 30)⟩,⟨Z1474,(R Z4986 u78 78),Z1474,Z1474⟩,⟨Z2560,Z5580,Z2560,Z2560⟩,⟨Z3635,(R Z6394 u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3995,Z6724,Z35⟩,⟨Z958,Z4631,(R Z7633 u28 28),Z958⟩,⟨(R u65 Z1700 65),Z5275,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2955 121),Z5756,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4197,(R Z6845 u28 28),(R u7 Z315 7)⟩,⟨(R u7 Z1143 7),Z4779,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),Z5382,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3259,(R Z5858 u117 117),Z3259,Z3259⟩⟩,⟨⟨(R Z545 u79 79),Z4332,Z7016,(R Z545 u79 79)⟩,⟨Z1341,(R Z4883 u112 112),Z1341,Z1341⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z5492 u112 112),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3472,Z6160,Z3472,Z3472⟩⟩,⟨⟨Z770,(R Z4474 u100 100),(R Z7305 u116 116),Z770⟩,⟨(R u126 Z1541 126),(R Z5020 u78 78),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2632,(R Z5613 u117 117),Z2632,Z2632⟩,⟨Z3725,(R Z6456 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4032,Z6758,(R u65 Z67 65)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z4659 u112 112) u117 117),(R Z7696 u28 28),(R (R u84 Z1021 84) u116 116)⟩,⟨(R Z1762 u100 100),(R Z5296 u112 112),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u57 Z3020 57),Z5778,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4236,Z6884,(R u1 Z398 1)⟩,⟨Z1182,(R Z4801 u100 100),Z1182,Z1182⟩,⟨Z2171,(R Z5402 u112 112),Z2171,Z2171⟩,⟨Z3323,Z5982,Z3323,Z3323⟩⟩,⟨⟨Z578,Z4368,Z7062,Z578⟩,⟨Z1389,(R Z4929 u78 78),Z1389,Z1389⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z5523 u100 100),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3546,(R Z6226 u116 116),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z817 1),(R Z4508 u100 100),Z7370,(R u1 Z817 1)⟩,⟨Z1581,(R (R Z5043 u78 78) u117 117),Z1581,Z1581⟩,⟨Z2665,(R (R Z5634 u112 112) u117 117),Z2665,Z2665⟩,⟨Z3762,(R Z6528 u116 116),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z163,(R Z4067 u78 78),Z6790,Z163⟩,⟨(R Z1073 u117 117),(R Z4695 u117 117),(R Z7774 u116 116),(R Z1073 u117 117)⟩,⟨(R u44 Z1826 44),(R Z5323 u117 117),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨(R u121 Z3058 121),Z5805,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z457,Z4264,Z6910,Z457⟩,⟨Z1235,Z4828,Z1235,Z1235⟩,⟨Z2233,Z5430,Z2233,Z2233⟩,⟨Z3376,Z6026,Z3376,Z3376⟩⟩,⟨⟨Z615,(R Z4405 u117 117),(R Z7143 u116 116),Z615⟩,⟨Z1432,(R (R Z4959 u78 78) u112 112),Z1432,Z1432⟩,⟨(R (R (R Z2449 u79 79) u103 103) u112 112),(R Z5555 u117 117),(R (R (R Z2449 u79 79) u103 103) u112 112),(R (R (R Z2449 u79 79) u103 103) u112 112)⟩,⟨Z3594,Z6304,Z3594,Z3594⟩⟩,⟨⟨Z882,(R Z4575 u117 117),(R Z7491 u28 28),Z882⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5218 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2781 54) 62),(R (R Z5668 u100 100) u117 117),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3833,(R Z6596 u116 116),Z3833,Z3833⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,Z6620,(R u1 Z5 1)⟩,⟨(R u84 Z892 84),Z4586,(R Z7512 u28 28),(R u84 Z892 84)⟩,⟨Z1635,Z5229,Z1635,Z1635⟩,⟨Z2840,(R Z5674 u100 100),Z2840,Z2840⟩⟩,⟨⟨(R (R Z189 u72 72) u100 100),(R (R Z4076 u78 78) u100 100),(R Z6796 u28 28),(R (R Z189 u72 72) u100 100)⟩,⟨Z1079,Z4706,(R Z7801 u116 116),Z1079⟩,⟨Z1834,(R Z5336 u117 117),Z1834,Z1834⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z5813 u117 117),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z470,Z4278,Z6925,Z470⟩,⟨(R u57 Z1253 57),Z4833,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2240 u108 108),(R Z5439 u117 117),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3386,Z6040,Z3386,Z3386⟩⟩,⟨⟨Z625,Z4415,Z7182,Z625⟩,⟨(R u84 Z1437 84),(R Z4971 u78 78),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u44 Z2461 44),(R Z5562 u117 117),(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3609,Z6340,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z3898 u78 78),(R Z6712 u116 116),(R u65 Z24 65)⟩,⟨(R Z938 u20 20),Z4615,(R Z7594 u28 28),(R Z938 u20 20)⟩,⟨Z1658,(R (R Z5251 u100 100) u112 112),Z1658,Z1658⟩,⟨(R u57 Z2941 57),(R (R Z5694 u100 100) u117 117),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R Z271 u38 38),(R (R Z4107 u78 78) u117 117),Z6822,(R Z271 u38 38)⟩,⟨(R Z1124 u118 118),(R (R Z4744 u78 78) u112 112),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5357 u100 100),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u126 Z3206 126),(R (R Z5839 u112 112) u117 117),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z515,Z4307,(R Z6982 u28 28),Z515⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4866,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2257 44),Z5473,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3446,Z6114,Z3446,Z3446⟩⟩,⟨⟨(R u7 Z707 7),Z4448,Z7262,(R u7 Z707 7)⟩,⟨Z1487,(R (R Z4993 u78 78) u100 100),Z1487,Z1487⟩,⟨(R u54 Z2579 54),(R Z5589 u100 100),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3647,(R Z6412 u28 28),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4002 u100 100),Z6735,(R u1 Z40 1)⟩,⟨(R u84 Z1001 84),Z4643,(R (R Z7650 u28 28) u116 116),(R u84 Z1001 84)⟩,⟨Z1726,Z5283,Z1726,Z1726⟩,⟨(R u121 Z2960 121),(R Z5764 u117 117),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103),(R Z4206 u100 100),Z6853,(R (R (R (R u71 Z333 71) u72 72) u79 79) u103 103)⟩,⟨(R u71 Z1158 71),(R Z4787 u100 100),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2117 121),Z5388,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z5954,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨Z551,(R Z4344 u112 112),Z7038,Z551⟩,⟨(R Z1364 u28 28),Z4889,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2325,(R Z5499 u117 117),Z2325,Z2325⟩,⟨Z3500,Z6176,Z3500,Z3500⟩⟩,⟨⟨Z777,(R (R Z4486 u100 100) u112 112),Z7326,Z777⟩,⟨Z1555,(R Z5027 u78 78),Z1555,Z1555⟩,⟨Z2652,Z5619,Z2652,Z2652⟩,⟨Z3735,Z6472,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z88,Z4044,Z6766,Z88⟩,⟨Z1034,(R Z4670 u112 112),(R (R Z7739 u28 28) u116 116),Z1034⟩,⟨Z1789,Z5302,Z1789,Z1789⟩,⟨(R u57 Z3031 57),Z5788,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u65 Z424 65),Z4248,Z6889,(R u65 Z424 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z4807,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2187,(R Z5408 u117 117),Z2187,Z2187⟩,⟨Z3337,(R Z5992 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z589,Z4383,Z7075,Z589⟩,⟨Z1421,(R Z4938 u78 78),Z1421,Z1421⟩,⟨Z2404,(R (R Z5528 u100 100) u117 117),Z2404,Z2404⟩,⟨Z3564,Z6248,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z845 65),Z4556,(R Z7447 u28 28),(R u65 Z845 65)⟩,⟨Z1590,(R Z5056 u78 78),Z1590,Z1590⟩,⟨(R (R Z2689 u20 20) u56 56),Z5641,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,⟨Z3789,(R Z6548 u28 28),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3862,Z6632,(R u1 Z12 1)⟩,⟨(R u84 Z901 84),Z4592,(R Z7537 u116 116),(R u84 Z901 84)⟩,⟨Z1640,Z5237,Z1640,Z1640⟩,⟨(R Z2850 u56 56),(R Z5679 u100 100),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4086 u78 78),Z6803,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1086 54),(R Z4716 u117 117),Z7822,(R u54 Z1086 54)⟩,⟨Z1888,Z5343,Z1888,Z1888⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z5821 u112 112),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z482,Z4284,Z6937,Z482⟩,⟨(R u121 Z1271 121),(R Z4840 u100 100),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u44 Z2245 44),(R Z5446 u100 100),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3413,Z6052,Z3413,Z3413⟩⟩,⟨⟨(R (R Z649 u78 78) u79 79),Z4420,(R Z7192 u28 28),(R (R Z649 u78 78) u79 79)⟩,⟨Z1443,(R Z4977 u78 78),Z1443,Z1443⟩,⟨(R u57 Z2518 57),(R (R Z5568 u112 112) u117 117),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z6356,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3975 u78 78),Z6716,(R u65 Z28 65)⟩,⟨Z943,Z4620,Z7599,Z943⟩,⟨(R u1 Z1672 1),(R Z5256 u100 100),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5700 u100 100),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4116 u78 78),Z6830,(R u7 Z304 7)⟩,⟨(R Z1128 u118 118),(R Z4749 u78 78),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1990 7),Z5373,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3231,(R Z5845 u112 112),Z3231,Z3231⟩⟩,⟨⟨Z522,Z4312,(R Z6992 u28 28),Z522⟩,⟨Z1328,Z4871,Z1328,Z1328⟩,⟨(R u44 Z2261 44),Z5482,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3454,(R Z6130 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u7 Z716 7),(R Z4456 u117 117),(R Z7290 u116 116),(R u7 Z716 7)⟩,⟨Z1497,(R (R (R Z4998 u78 78) u100 100) u117 117),Z1497,Z1497⟩,⟨(R Z2611 u118 118),(R (R Z5594 u100 100) u117 117),(R Z2611 u118 118),(R Z2611 u118 118)⟩,⟨Z3663,Z6424,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4014,(R Z6746 u116 116),(R u1 Z44 1)⟩,⟨(R u84 Z1008 84),Z4648,(R Z7658 u116 116),(R u84 Z1008 84)⟩,⟨(R u102 Z1743 102),Z5287,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨(R u121 Z2964 121),(R Z5769 u112 112),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z339 7),Z4222,(R Z6861 u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z4792 u112 112),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2125 121),(R Z5393 u117 117),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 (R u120 Z3305 120) 126),Z5964,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u44 Z559 44),Z4352,Z7053,(R u44 Z559 44)⟩,⟨Z1375,(R Z4894 u117 117),Z1375,Z1375⟩,⟨Z2339,(R Z5509 u100 100),Z2339,Z2339⟩,⟨Z3506,(R Z6196 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R (R (R Z805 u72 72) u78 78) u79 79),(R Z4494 u100 100),(R Z7353 u28 28),(R (R (R Z805 u72 72) u78 78) u79 79)⟩,⟨Z1564,(R Z5034 u78 78),Z1564,Z1564⟩,⟨Z2658,(R Z5625 u112 112),Z2658,Z2658⟩,⟨Z3741,Z6492,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4055 u78 78),Z6770,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1046,Z4676,(R Z7751 u28 28),Z1046⟩,⟨(R (R Z1813 u100 100) u103 103),(R Z5309 u117 117),(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u121 Z3045 121),(R Z5796 u112 112),(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R u65 Z431 65),Z4252,Z6893,(R u65 Z431 65)⟩,⟨(R u84 Z1213 84),Z4813,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u44 Z2196 44),Z5417,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3353,Z6002,Z3353,Z3353⟩⟩,⟨⟨(R Z597 u108 108),Z4392,Z7084,(R Z597 u108 108)⟩,⟨(R u84 Z1425 84),(R (R Z4945 u78 78) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2415,(R Z5544 u112 112),Z2415,Z2415⟩,⟨Z3570,Z6264,Z3570,Z3570⟩⟩,⟨⟨(R u65 Z853 65),(R Z4562 u112 112),Z7458,(R u65 Z853 65)⟩,⟨(R Z1600 u79 79),Z5202,(R Z1600 u79 79),(R Z1600 u79 79)⟩,⟨(R u54 Z2723 54),(R Z5649 u117 117),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3803,(R Z6568 u28 28),Z3803,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3868,Z6650,(R u1 Z16 1)⟩,⟨(R u84 Z905 84),Z4599,Z7571,(R u84 Z905 84)⟩,⟨Z1649,Z5241,Z1649,Z1649⟩,⟨Z2869,(R Z5685 u100 100),Z2869,Z2869⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4095 u78 78) u112 112),Z6809,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u54 Z1095 54),Z4730,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1897,Z5347,Z1897,Z1897⟩,⟨(R u126 (R u121 Z3157 121) 126),Z5826,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R Z489 u78 78),Z4290,Z6950,(R Z489 u78 78)⟩,⟨(R u121 Z1279 121),(R Z4844 u100 100),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u44 Z2249 44),(R Z5452 u100 100),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3424,Z6068,Z3424,Z3424⟩⟩,⟨⟨Z654,Z4434,(R Z7217 u28 28),Z654⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z4983 u78 78),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2547 121),Z5575,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3620,Z6368,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3986,Z6720,(R u65 Z32 65)⟩,⟨(R u84 Z950 84),Z4627,(R Z7616 u116 116),(R u84 Z950 84)⟩,⟨(R u65 Z1694 65),Z5271,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 Z2952 121),(R Z5707 u100 100),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z309 7),Z4192,(R Z6840 u28 28),(R u7 Z309 7)⟩,⟨(R u7 Z1137 7),Z4775,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1996 7),(R Z5378 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3256,(R Z5852 u112 112),Z3256,Z3256⟩⟩,⟨⟨(R Z540 u79 79),Z4319,(R Z7000 u28 28),(R Z540 u79 79)⟩,⟨Z1338,(R Z4876 u112 112),Z1338,Z1338⟩,⟨Z2295,(R Z5488 u112 112),Z2295,Z2295⟩,⟨Z3469,Z6142,Z3469,Z3469⟩⟩,⟨⟨(R u7 Z723 7),Z4467,(R Z7297 u28 28),(R u7 Z723 7)⟩,⟨(R u126 Z1533 126),(R Z5015 u78 78),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2619,Z5609,Z2619,Z2619⟩,⟨Z3670,Z6446,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4024 u112 112),(R Z6754 u28 28),(R u65 Z64 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z4654 u112 112),(R Z7690 u28 28),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1756 102),(R Z5292 u112 112),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z5774,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4230,Z6868,(R u1 Z389 1)⟩,⟨(R u71 Z1174 71),Z4798,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2140 44),(R Z5398 u112 112),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3320,Z5976,Z3320,Z3320⟩⟩,⟨⟨Z574,Z4363,(R Z7058 u28 28),Z574⟩,⟨Z1384,(R Z4900 u117 117),Z1384,Z1384⟩,⟨Z2346,(R Z5517 u117 117),Z2346,Z2346⟩,⟨Z3522,Z6208,Z3522,Z3522⟩⟩,⟨⟨(R (R (R Z809 u72 72) u79 79) u112 112),(R (R Z4498 u100 100) u117 117),(R (R Z7360 u28 28) u116 116),(R (R (R Z809 u72 72) u79 79) u112 112)⟩,⟨Z1577,(R (R Z5040 u78 78) u112 112),Z1577,Z1577⟩,⟨(R Z2662 u116 116),Z5631,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3756,Z6512,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4060 u78 78),(R Z6783 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1060,Z4688,(R (R Z7766 u28 28) u116 116),Z1060⟩,⟨(R u44 Z1820 44),Z5319,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u121 Z3055 121),(R Z5801 u112 112),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨Z452,Z4260,(R Z6899 u116 116),Z452⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z4822 u117 117),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2226,Z5425,Z2226,Z2226⟩,⟨Z3372,Z6020,Z3372,Z3372⟩⟩,⟨⟨Z603,Z4402,(R Z7128 u28 28),Z603⟩,⟨(R u84 Z1429 84),(R Z4951 u78 78),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2426,Z5550,Z2426,Z2426⟩,⟨Z3589,(R Z6288 u116 116),Z3589,Z3589⟩⟩,⟨⟨Z864,Z4567,(R Z7472 u116 116),Z864⟩,⟨(R Z1605 u79 79),(R Z5210 u100 100),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2738,(R (R Z5665 u100 100) u112 112),Z2738,Z2738⟩,⟨Z3824,Z6580,Z3824,Z3824⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,Z6672,(R u65 Z20 65)⟩,⟨Z909,Z4604,(R Z7588 u28 28),Z909⟩,⟨Z1654,Z5246,Z1654,Z1654⟩,⟨(R u120 (R u104 Z2924 104) 120),(R (R (R Z5689 u100 100) u112 112) u117 117),(R u120 (R u104 Z2924 104) 120),(R u120 (R u104 Z2924 104) 120)⟩⟩,⟨⟨Z261,(R Z4100 u78 78),Z6817,Z261⟩,⟨Z1107,(R (R Z4739 u78 78) u100 100),Z1107,Z1107⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5353 u100 100),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R u126 Z3200 126),(R Z5833 u117 117),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z493,Z4296,Z6964,Z493⟩,⟨Z1296,(R Z4861 u112 112),Z1296,Z1296⟩,⟨(R u44 Z2253 44),Z5468,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3430,Z6092,Z3430,Z3430⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4440,(R Z7248 u28 28),(R (R Z675 u30 30) u46 46)⟩,⟨Z1475,(R (R Z4987 u78 78) u117 117),Z1475,Z1475⟩,⟨(R u54 Z2561 54),(R Z5582 u117 117),(R u54 Z2561 54),(R u54 Z2561 54)⟩,⟨Z3637,Z6400,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3996,Z6725,(R u1 Z36 1)⟩,⟨Z969,Z4632,Z7634,Z969⟩,⟨(R u65 Z1701 65),(R Z5278 u112 112),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2956 121),(R Z5757 u117 117),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u7 Z316 7),Z4199,(R (R Z6846 u28 28) u116 116),(R u7 Z316 7)⟩,⟨(R u7 Z1145 7),Z4782,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2095 57),(R Z5383 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3260,(R Z5859 u117 117),Z3260,Z3260⟩⟩,⟨⟨Z546,Z4334,(R Z7020 u116 116),Z546⟩,⟨Z1355,(R Z4884 u112 112),Z1355,Z1355⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5493 u112 112),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3489,(R Z6162 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z771,(R Z4476 u100 100),(R Z7310 u28 28),Z771⟩,⟨(R u126 Z1544 126),(R Z5021 u78 78),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2634,Z5615,Z2634,Z2634⟩,⟨Z3729,Z6460,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4035 u117 117),Z6761,(R u65 Z68 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z4660 u112 112) u117 117),(R Z7716 u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1765,(R Z5297 u112 112),Z1765,Z1765⟩,⟨(R u57 Z3021 57),(R Z5779 u117 117),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4238 u117 117),Z6885,(R u65 Z415 65)⟩,⟨Z1196,Z4803,Z1196,Z1196⟩,⟨Z2180,Z5403,Z2180,Z2180⟩,⟨Z3324,Z5984,Z3324,Z3324⟩⟩,⟨⟨Z580,Z4371,Z7065,Z580⟩,⟨Z1390,(R Z4931 u78 78),Z1390,Z1390⟩,⟨(R u126 (R u102 Z2391 102) 126),(R Z5524 u100 100),(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3547,Z6232,Z3547,Z3547⟩⟩,⟨⟨(R u1 Z823 1),(R Z4510 u100 100),Z7377,(R u1 Z823 1)⟩,⟨Z1583,(R Z5045 u78 78),Z1583,Z1583⟩,⟨Z2668,(R Z5636 u112 112),Z2668,Z2668⟩,⟨Z3763,Z6532,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4068 u78 78),(R Z6791 u116 116),(R Z164 u20 20)⟩,⟨(R Z1074 u117 117),(R Z4696 u117 117),Z7779,(R Z1074 u117 117)⟩,⟨(R u44 Z1827 44),Z5326,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z3059 121),Z5806,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z459,(R Z4266 u100 100),Z6917,Z459⟩,⟨(R u57 Z1239 57),Z4829,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2236 u108 108),(R Z5431 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3378,Z6028,Z3378,Z3378⟩⟩,⟨⟨Z618,(R Z4406 u117 117),Z7149,Z618⟩,⟨Z1433,(R Z4960 u78 78),Z1433,Z1433⟩,⟨(R (R Z2450 u79 79) u112 112),Z5558,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3595,Z6308,Z3595,Z3595⟩⟩,⟨⟨Z884,(R Z4576 u117 117),Z7492,Z884⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5221,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z5670 u100 100),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3835,Z6600,Z3835,Z3835⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R Z6622 u116 116),(R u1 Z6 1)⟩,⟨(R u84 Z894 84),Z4587,Z7513,(R u84 Z894 84)⟩,⟨Z1637,(R Z5231 u117 117),Z1637,Z1637⟩,⟨Z2842,(R Z5675 u100 100),Z2842,Z2842⟩⟩,⟨⟨Z194,(R Z4082 u78 78),Z6797,Z194⟩,⟨(R u54 Z1080 54),Z4707,Z7802,(R u54 Z1080 54)⟩,⟨(R u44 Z1838 44),Z5338,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z5817 u112 112),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z476,Z4279,Z6926,Z476⟩,⟨(R u121 Z1265 121),Z4836,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,Z5441,Z2241,Z2241⟩,⟨Z3388,Z6044,Z3388,Z3388⟩⟩,⟨⟨Z644,Z4416,Z7185,Z644⟩,⟨(R u84 Z1438 84),(R (R Z4972 u78 78) u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),Z5564,(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,⟨Z3610,(R Z6342 u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3918,Z6713,(R u65 Z25 65)⟩,⟨(R Z940 u20 20),Z4616,(R (R Z7595 u28 28) u116 116),(R Z940 u20 20)⟩,⟨Z1659,(R Z5252 u100 100),Z1659,Z1659⟩,⟨(R u57 Z2945 57),(R Z5696 u100 100),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u102 Z292 102),(R (R Z4108 u78 78) u117 117),Z6823,(R u102 Z292 102)⟩,⟨(R Z1125 u118 118),(R Z4745 u78 78),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5358 u100 100),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u126 Z3209 126),(R Z5841 u112 112),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z517,Z4308,Z6983,Z517⟩,⟨Z1320,Z4868,Z1320,Z1320⟩,⟨(R u44 Z2258 44),Z5475,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3447,Z6118,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z710 7),Z4451,Z7265,(R u7 Z710 7)⟩,⟨Z1490,(R (R (R Z4995 u78 78) u100 100) u112 112),Z1490,Z1490⟩,⟨Z2596,(R (R Z5591 u100 100) u112 112),Z2596,Z2596⟩,⟨Z3649,Z6416,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4004 u100 100),(R Z6738 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z1002 84),Z4644,(R Z7651 u28 28),(R u84 Z1002 84)⟩,⟨(R Z1734 u38 38),Z5284,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u121 Z2961 121),Z5766,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4208 u100 100),Z6855,(R u7 Z335 7)⟩,⟨(R u71 Z1161 71),Z4789,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2119 121),Z5389,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3294 126),Z5956,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u44 Z553 44),Z4347,Z7041,(R u44 Z553 44)⟩,⟨Z1370,(R Z4890 u117 117),Z1370,Z1370⟩,⟨Z2332,(R Z5504 u117 117),Z2332,Z2332⟩,⟨Z3501,Z6184,Z3501,Z3501⟩⟩,⟨⟨Z779,(R (R Z4488 u100 100) u112 112),(R Z7333 u28 28),Z779⟩,⟨Z1557,(R (R Z5029 u78 78) u112 112),Z1557,Z1557⟩,⟨Z2655,Z5620,Z2655,Z2655⟩,⟨Z3737,Z6484,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4046,Z6767,(R u7 (R u1 Z89 1) 7)⟩,⟨Z1038,(R Z4671 u112 112),(R Z7741 u28 28),Z1038⟩,⟨Z1790,(R Z5303 u117 117),Z1790,Z1790⟩,⟨(R u57 Z3032 57),Z5790,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4249,Z6890,(R u65 Z427 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z4808,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R Z2188 u108 108),Z5411,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3341,Z5994,Z3341,Z3341⟩⟩,⟨⟨(R Z594 u108 108),Z4387,Z7076,(R Z594 u108 108)⟩,⟨(R u84 Z1422 84),(R (R Z4940 u78 78) u100 100),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2407,(R Z5530 u100 100),Z2407,Z2407⟩,⟨Z3566,Z6252,Z3566,Z3566⟩⟩,⟨⟨(R u65 Z847 65),Z4558,(R Z7450 u28 28),(R u65 Z847 65)⟩,⟨Z1592,(R Z5196 u100 100),Z1592,Z1592⟩,⟨(R (R Z2691 u20 20) u56 56),Z5642,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,⟨Z3795,(R Z6560 u28 28),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3863,Z6644,(R u1 Z13 1)⟩,⟨(R u84 Z902 84),(R Z4594 u112 112),(R Z7550 u116 116),(R u84 Z902 84)⟩,⟨Z1642,Z5238,Z1642,Z1642⟩,⟨(R u120 Z2856 120),(R (R Z5680 u100 100) u112 112),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4087 u78 78),Z6806,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z4718 u117 117),(R Z7830 u116 116),Z1088⟩,⟨(R Z1893 u38 38),Z5344,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z3123 u108 108) u116 116),(R Z5822 u112 112),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z486,(R Z4286 u112 112),Z6939,Z486⟩,⟨(R u121 Z1274 121),(R Z4841 u100 100),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u44 Z2246 44),(R (R Z5447 u100 100) u112 112),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3415,Z6056,Z3415,Z3415⟩⟩,⟨⟨(R Z650 u78 78),(R Z4422 u100 100),Z7195,(R Z650 u78 78)⟩,⟨Z1447,(R (R Z4979 u78 78) u100 100),Z1447,Z1447⟩,⟨(R u121 Z2535 121),(R Z5570 u112 112),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3616,Z6360,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z3976 u78 78),Z6717,(R u65 Z29 65)⟩,⟨(R u84 Z945 84),(R Z4621 u112 112),Z7602,(R u84 Z945 84)⟩,⟨(R u1 Z1674 1),(R Z5257 u100 100),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2949 121),(R Z5701 u100 100),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4119 u78 78),Z6832,(R u7 Z305 7)⟩,⟨Z1129,(R Z4750 u78 78),Z1129,Z1129⟩,⟨(R u7 Z1992 7),Z5374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z5846 u112 112),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z523,Z4313,(R Z6994 u28 28),Z523⟩,⟨Z1331,(R Z4872 u117 117),Z1331,Z1331⟩,⟨(R u44 Z2262 44),(R Z5484 u117 117),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3455,(R Z6132 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z719 7),Z4462,Z7293,(R u7 Z719 7)⟩,⟨Z1498,(R (R Z5000 u78 78) u100 100),Z1498,Z1498⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z5596 u100 100),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩,⟨Z3665,Z6428,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4020,Z6748,(R u1 Z45 1)⟩,⟨(R u84 Z1010 84),(R Z4650 u112 112),(R Z7671 u116 116),(R u84 Z1010 84)⟩,⟨(R u102 Z1744 102),(R Z5288 u117 117),(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R (R Z5770 u112 112) u117 117),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z340 7),Z4224,Z6863,(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z4793,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2126 121),Z5395,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3317,Z5968,Z3317,Z3317⟩⟩,⟨⟨(R u44 Z561 44),(R Z4354 u117 117),Z7054,(R u44 Z561 44)⟩,⟨Z1377,Z4896,Z1377,Z1377⟩,⟨Z2342,Z5513,Z2342,Z2342⟩,⟨Z3517,Z6200,Z3517,Z3517⟩⟩,⟨⟨(R (R (R (R Z806 u72 72) u78 78) u79 79) u112 112),(R Z4495 u100 100),(R Z7355 u28 28),(R (R (R (R Z806 u72 72) u78 78) u79 79) u112 112)⟩,⟨Z1565,(R (R Z5036 u78 78) u112 112),Z1565,Z1565⟩,⟨Z2659,Z5626,Z2659,Z2659⟩,⟨Z3752,(R Z6496 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4056 u78 78),Z6772,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1049,(R Z4678 u117 117),(R (R Z7752 u28 28) u116 116),Z1049⟩,⟨(R (R Z1814 u100 100) u103 103),Z5312,(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u121 Z3046 121),(R Z5797 u112 112),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z436,Z4255,Z6894,Z436⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z4814 u100 100),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R u44 Z2198 44),(R Z5419 u100 100),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3355,Z6004,Z3355,Z3355⟩⟩,⟨⟨(R Z598 u108 108),(R Z4396 u112 112),(R Z7097 u28 28),(R Z598 u108 108)⟩,⟨Z1426,(R Z4946 u78 78),Z1426,Z1426⟩,⟨Z2417,Z5545,Z2417,Z2417⟩,⟨Z3572,Z6268,Z3572,Z3572⟩⟩,⟨⟨(R u65 Z854 65),(R Z4563 u112 112),Z7461,(R u65 Z854 65)⟩,⟨(R Z1602 u79 79),(R Z5204 u117 117),(R Z1602 u79 79),(R Z1602 u79 79)⟩,⟨(R u54 Z2726 54),Z5652,(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3805,Z6570,Z3805,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3875,Z6652,(R u1 Z17 1)⟩,⟨(R u84 Z906 84),Z4600,Z7577,(R u84 Z906 84)⟩,⟨Z1651,Z5242,Z1651,Z1651⟩,⟨(R (R Z2877 u103 103) u117 117),(R Z5686 u100 100),(R (R Z2877 u103 103) u117 117),(R (R Z2877 u103 103) u117 117)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4096 u78 78) u112 112),Z6811,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1103,Z4731,Z1103,Z1103⟩,⟨(R u102 Z1902 102),(R Z5348 u117 117),(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u126 Z3195 126),Z5827,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z490,Z4291,(R Z6957 u116 116),Z490⟩,⟨(R u121 Z1280 121),(R (R Z4845 u100 100) u117 117),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 Z2250 44),(R Z5453 u100 100),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3425,Z6074,Z3425,Z3425⟩⟩,⟨⟨Z657,Z4435,Z7218,Z657⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z4984 u78 78) u112 112),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2548 121),Z5576,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3632,Z6374,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3988,(R Z6721 u28 28),(R u65 Z33 65)⟩,⟨(R u84 Z952 84),Z4628,(R Z7621 u116 116),(R u84 Z952 84)⟩,⟨(R u65 Z1695 65),Z5272,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2953 121),(R Z5754 u112 112),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4195,(R Z6841 u28 28),(R u7 Z310 7)⟩,⟨(R u7 Z1139 7),Z4776,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1997 7),Z5380,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3257,Z5855,Z3257,Z3257⟩⟩,⟨⟨(R Z541 u79 79),Z4320,(R Z7007 u116 116),(R Z541 u79 79)⟩,⟨Z1339,Z4881,Z1339,Z1339⟩,⟨Z2308,(R Z5489 u112 112),Z2308,Z2308⟩,⟨Z3470,Z6144,Z3470,Z3470⟩⟩,⟨⟨(R u7 Z725 7),Z4468,Z7298,(R u7 Z725 7)⟩,⟨(R u126 Z1535 126),(R (R Z5017 u78 78) u117 117),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2620,(R Z5610 u112 112),Z2620,Z2620⟩,⟨Z3708,Z6448,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4028,Z6755,(R u65 Z65 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4655 u112 112),(R Z7694 u28 28),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1757 102),(R Z5293 u112 112),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z3018,(R Z5775 u117 117),Z3018,Z3018⟩⟩,⟨⟨(R u1 Z392 1),Z4232,Z6871,(R u1 Z392 1)⟩,⟨(R u71 Z1175 71),Z4799,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2151 44),(R (R Z5399 u112 112) u117 117),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨Z3321,Z5978,Z3321,Z3321⟩⟩,⟨⟨Z575,Z4364,Z7059,Z575⟩,⟨Z1386,Z4903,Z1386,Z1386⟩,⟨Z2347,Z5519,Z2347,Z2347⟩,⟨Z3524,Z6212,Z3524,Z3524⟩⟩,⟨⟨Z811,(R (R Z4500 u100 100) u117 117),Z7363,Z811⟩,⟨Z1579,(R (R Z5041 u78 78) u112 112),Z1579,Z1579⟩,⟨(R Z2663 u116 116),(R Z5632 u112 112),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3759,Z6524,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z141,(R Z4062 u78 78),Z6785,Z141⟩,⟨Z1070,Z4691,(R (R Z7768 u28 28) u116 116),Z1070⟩,⟨Z1821,(R Z5320 u112 112),Z1821,Z1821⟩,⟨(R u121 Z3056 121),Z5802,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z453,Z4262,Z6900,Z453⟩,⟨(R u120 Z1223 120),Z4824,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2230,(R Z5427 u117 117),Z2230,Z2230⟩,⟨Z3373,(R Z6022 u116 116),Z3373,Z3373⟩⟩,⟨⟨Z605,Z4403,Z7137,Z605⟩,⟨Z1430,(R (R Z4954 u78 78) u100 100),Z1430,Z1430⟩,⟨Z2427,(R Z5552 u112 112),Z2427,Z2427⟩,⟨Z3591,Z6292,Z3591,Z3591⟩⟩,⟨⟨Z873,Z4571,(R Z7477 u116 116),Z873⟩,⟨Z1606,Z5214,Z1606,Z1606⟩,⟨(R Z2745 u61 61),(R Z5666 u100 100),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3825,Z6592,Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,(R Z6704 u116 116),(R u65 Z21 65)⟩,⟨Z910,(R Z4606 u117 117),(R Z7589 u28 28),Z910⟩,⟨Z1655,(R Z5248 u100 100),Z1655,Z1655⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),(R (R Z5691 u100 100) u112 112),(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨Z268,(R Z4103 u78 78),Z6818,Z268⟩,⟨Z1108,(R Z4741 u78 78),Z1108,Z1108⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5354 u100 100),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u126 Z3202 126),(R Z5834 u117 117),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z499,(R Z4298 u117 117),(R Z6972 u28 28),Z499⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4862,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2254 44),(R Z5469 u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3441,(R Z6094 u116 116),Z3441,Z3441⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4443 u112 112),(R Z7254 u28 28),(R (R Z676 u30 30) u46 46)⟩,⟨Z1476,(R Z4989 u78 78),Z1476,Z1476⟩,⟨(R u54 Z2567 54),(R Z5583 u117 117),(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3642,Z6404,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3998,Z6728,(R u1 Z37 1)⟩,⟨(R u84 Z997 84),(R Z4634 u117 117),(R Z7641 u116 116),(R u84 Z997 84)⟩,⟨(R u65 Z1703 65),Z5279,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2957 121),Z5759,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4200,(R Z6847 u28 28),(R u7 Z317 7)⟩,⟨(R u7 Z1146 7),Z4783,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2100 57),Z5384,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3261,Z5862,Z3261,Z3261⟩⟩,⟨⟨Z547,Z4340,Z7021,Z547⟩,⟨Z1358,(R (R Z4885 u112 112) u117 117),Z1358,Z1358⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5495 u117 117),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3491,(R Z6164 u116 116),Z3491,Z3491⟩⟩,⟨⟨Z772,(R Z4478 u100 100),Z7314,Z772⟩,⟨(R Z1547 u78 78),(R (R Z5022 u78 78) u112 112),(R Z1547 u78 78),(R Z1547 u78 78)⟩,⟨Z2635,Z5616,Z2635,Z2635⟩,⟨Z3730,Z6464,Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4036 u117 117),(R Z6762 u116 116),(R u65 Z69 65)⟩,⟨Z1023,(R Z4666 u112 112),(R Z7734 u28 28),Z1023⟩,⟨Z1773,Z5298,Z1773,Z1773⟩,⟨(R u57 Z3022 57),Z5781,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4239 u117 117),Z6886,(R u65 Z418 65)⟩,⟨(R Z1203 u20 20),Z4804,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2183 u108 108),(R Z5404 u117 117),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3326,Z5986,Z3326,Z3326⟩⟩,⟨⟨Z583,Z4372,Z7070,Z583⟩,⟨Z1391,(R (R Z4933 u78 78) u117 117),Z1391,Z1391⟩,⟨Z2401,(R (R Z5525 u100 100) u112 112),Z2401,Z2401⟩,⟨Z3548,Z6236,Z3548,Z3548⟩⟩,⟨⟨(R u1 Z827 1),(R Z4511 u100 100),(R Z7413 u28 28),(R u1 Z827 1)⟩,⟨Z1584,(R Z5046 u78 78),Z1584,Z1584⟩,⟨Z2669,(R Z5637 u112 112),Z2669,Z2669⟩,⟨Z3764,(R Z6536 u28 28),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R Z4071 u78 78),Z6793,(R Z165 u20 20)⟩,⟨(R Z1075 u117 117),Z4702,(R Z7780 u116 116),(R Z1075 u117 117)⟩,⟨Z1828,(R Z5328 u100 100),Z1828,Z1828⟩,⟨(R u121 Z3060 121),(R Z5807 u117 117),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z462,Z4274,Z6920,Z462⟩,⟨(R u57 Z1242 57),Z4830,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2237 u108 108),Z5435,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3382,Z6030,Z3382,Z3382⟩⟩,⟨⟨Z620,(R Z4407 u117 117),(R Z7156 u116 116),Z620⟩,⟨(R u84 Z1434 84),(R (R Z4962 u78 78) u117 117),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R (R Z2451 u79 79) u103 103) u112 112),(R Z5559 u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112),(R (R (R Z2451 u79 79) u103 103) u112 112)⟩,⟨Z3596,(R Z6312 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R Z885 u20 20),Z4582,(R Z7502 u28 28),(R Z885 u20 20)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5222,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2825,(R Z5671 u100 100),Z2825,Z2825⟩,⟨Z3837,Z6602,Z3837,Z3837⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3860,(R Z6624 u116 116),(R u1 Z7 1)⟩,⟨Z897,Z4588,(R Z7520 u116 116),Z897⟩,⟨Z1638,Z5234,Z1638,Z1638⟩,⟨(R Z2848 u56 56),(R (R Z5676 u100 100) u117 117),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4083 u78 78),Z6799,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1082,Z4708,(R Z7815 u116 116),Z1082⟩,⟨Z1871,(R Z5340 u100 100),Z1871,Z1871⟩,⟨(R Z3119 u116 116),(R Z5818 u112 112),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z480,Z4280,Z6934,Z480⟩,⟨(R u121 Z1268 121),Z4837,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u44 Z2243 44),(R Z5444 u100 100),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨Z3390,Z6048,Z3390,Z3390⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4418,(R Z7186 u116 116),(R (R Z646 u78 78) u79 79)⟩,⟨Z1439,(R Z4973 u78 78),Z1439,Z1439⟩,⟨Z2507,Z5565,Z2507,Z2507⟩,⟨Z3613,Z6348,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3934,Z6714,(R u65 Z26 65)⟩,⟨(R Z941 u20 20),Z4618,(R Z7596 u28 28),(R Z941 u20 20)⟩,⟨(R u1 Z1663 1),(R Z5253 u100 100),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2946 57),(R Z5697 u100 100),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z4114 u78 78),Z6826,(R (R Z294 u72 72) u78 78)⟩,⟨(R Z1126 u118 118),(R Z4746 u78 78),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R (R Z5359 u100 100) u117 117),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z5842 u112 112),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z518,Z4310,Z6985,Z518⟩,⟨Z1325,(R Z4869 u112 112),Z1325,Z1325⟩,⟨(R u44 Z2259 44),Z5476,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3451,Z6126,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z713 7),Z4452,Z7275,(R u7 Z713 7)⟩,⟨Z1495,(R (R Z4996 u78 78) u100 100),Z1495,Z1495⟩,⟨(R (R Z2607 u116 116) u118 118),(R Z5592 u100 100),(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3651,Z6418,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4010,Z6741,(R u1 Z42 1)⟩,⟨(R u84 Z1004 84),Z4646,Z7653,(R u84 Z1004 84)⟩,⟨(R Z1735 u38 38),(R Z5285 u112 112),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u121 Z2962 121),Z5767,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z336 7),Z4216,Z6856,(R u7 Z336 7)⟩,⟨(R u71 Z1163 71),Z4790,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2121 121),(R Z5390 u112 112),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 (R u120 Z3301 120) 126),Z5958,(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u44 Z555 44),Z4348,(R Z7043 u28 28),(R u44 Z555 44)⟩,⟨Z1372,Z4892,Z1372,Z1372⟩,⟨Z2334,(R Z5505 u117 117),Z2334,Z2334⟩,⟨Z3503,Z6188,Z3503,Z3503⟩⟩,⟨⟨Z780,(R Z4490 u100 100),(R Z7341 u116 116),Z780⟩,⟨Z1558,(R Z5030 u78 78),Z1558,Z1558⟩,⟨Z2656,(R Z5621 u117 117),Z2656,Z2656⟩,⟨Z3738,(R Z6486 u116 116),Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4047,Z6768,(R u7 (R u1 Z99 1) 7)⟩,⟨Z1041,(R Z4672 u112 112),(R Z7745 u28 28),Z1041⟩,⟨Z1791,Z5305,Z1791,Z1791⟩,⟨(R u57 Z3033 57),(R Z5792 u117 117),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4250,(R Z6891 u28 28),(R u65 Z428 65)⟩,⟨(R u84 Z1209 84),Z4811,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2189,(R Z5413 u117 117),Z2189,Z2189⟩,⟨Z3351,Z5996,Z3351,Z3351⟩⟩,⟨⟨(R Z595 u108 108),Z4390,(R Z7080 u116 116),(R Z595 u108 108)⟩,⟨Z1423,(R Z4942 u78 78),Z1423,Z1423⟩,⟨Z2409,(R Z5531 u100 100),Z2409,Z2409⟩,⟨Z3568,(R Z6256 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z849 65),Z4560,(R (R Z7451 u28 28) u116 116),(R u65 Z849 65)⟩,⟨Z1594,Z5200,Z1594,Z1594⟩,⟨(R (R Z2692 u20 20) u56 56),(R Z5643 u117 117),(R (R Z2692 u20 20) u56 56),(R (R Z2692 u20 20) u56 56)⟩,⟨Z3799,(R (R Z6562 u28 28) u116 116),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3864,(R Z6646 u116 116),(R u1 Z14 1)⟩,⟨(R u84 Z903 84),(R Z4595 u112 112),(R Z7568 u28 28),(R u84 Z903 84)⟩,⟨Z1644,Z5239,Z1644,Z1644⟩,⟨(R u120 Z2858 120),(R Z5681 u100 100),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4091 u78 78),Z6807,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1089 54),(R Z4719 u117 117),(R Z7832 u116 116),(R u54 Z1089 54)⟩,⟨(R Z1894 u38 38),(R Z5345 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z5823,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4287 u112 112),Z6940,(R Z487 u78 78)⟩,⟨(R u121 Z1276 121),(R (R Z4842 u100 100) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2247 44),(R Z5448 u100 100),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3417,Z6060,Z3417,Z3417⟩⟩,⟨⟨(R Z651 u79 79),Z4431,Z7199,(R Z651 u79 79)⟩,⟨Z1461,(R Z4981 u78 78),Z1461,Z1461⟩,⟨(R u121 Z2541 121),(R Z5571 u112 112),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3618,(R Z6362 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3983,Z6718,(R u65 Z30 65)⟩,⟨(R u84 Z947 84),(R Z4623 u112 112),Z7605,(R u84 Z947 84)⟩,⟨(R u65 Z1689 65),Z5269,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 Z2950 121),(R (R Z5703 u100 100) u117 117),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4120 u78 78),Z6833,(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z4772 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1993 7),(R Z5375 u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z3233 u61 61) u64 64),(R (R Z5848 u112 112) u117 117),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z529,Z4315,(R Z6998 u28 28),Z529⟩,⟨Z1336,Z4874,Z1336,Z1336⟩,⟨(R u44 Z2264 44),Z5486,(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3456,Z6134,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z720 7),Z4463,Z7295,(R u7 Z720 7)⟩,⟨Z1499,(R Z5013 u78 78),Z1499,Z1499⟩,⟨Z2613,(R Z5597 u100 100),Z2613,Z2613⟩,⟨Z3666,Z6440,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4022 u112 112),Z6751,(R u65 Z62 65)⟩,⟨(R u84 Z1013 84),(R Z4651 u112 112),Z7672,(R u84 Z1013 84)⟩,⟨Z1746,Z5290,Z1746,Z1746⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z5772 u112 112),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4227 u112 112),Z6866,(R u7 Z342 7)⟩,⟨(R u71 Z1171 71),(R Z4795 u117 117),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2128 121),Z5396,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3318,Z5972,Z3318,Z3318⟩⟩,⟨⟨(R u44 Z564 44),(R Z4356 u117 117),Z7056,(R u44 Z564 44)⟩,⟨Z1378,Z4897,Z1378,Z1378⟩,⟨Z2344,(R Z5514 u112 112),Z2344,Z2344⟩,⟨Z3519,Z6202,Z3519,Z3519⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u112 112),(R Z4496 u100 100),(R Z7356 u28 28),(R (R (R Z807 u78 78) u79 79) u112 112)⟩,⟨Z1566,(R (R Z5037 u78 78) u112 112),Z1566,Z1566⟩,⟨(R Z2660 u116 116),(R Z5628 u117 117),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3753,Z6500,Z3753,Z3753⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4058 u78 78),Z6773,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1051,(R Z4679 u117 117),(R Z7753 u28 28),Z1051⟩,⟨(R (R Z1816 u100 100) u103 103),Z5314,(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R u121 Z3047 121),(R (R Z5798 u112 112) u117 117),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z440,Z4256,Z6895,Z440⟩,⟨(R u120 Z1217 120),Z4818,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2204,Z5423,Z2204,Z2204⟩,⟨Z3357,Z6006,Z3357,Z3357⟩⟩,⟨⟨Z599,Z4399,Z7098,Z599⟩,⟨Z1427,(R (R Z4948 u78 78) u117 117),Z1427,Z1427⟩,⟨Z2423,(R Z5547 u117 117),Z2423,Z2423⟩,⟨Z3574,Z6272,Z3574,Z3574⟩⟩,⟨⟨(R u65 Z856 65),(R Z4564 u112 112),(R Z7466 u116 116),(R u65 Z856 65)⟩,⟨(R Z1603 u79 79),Z5208,(R Z1603 u79 79),(R Z1603 u79 79)⟩,⟨(R u54 Z2729 54),(R Z5663 u100 100),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3806,Z6572,Z3806,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z6664,(R u1 Z18 1)⟩,⟨Z907,Z4602,(R Z7578 u28 28),Z907⟩,⟨Z1652,(R Z5243 u117 117),Z1652,Z1652⟩,⟨(R u120 (R u104 Z2912 104) 120),(R (R Z5687 u100 100) u112 112),(R u120 (R u104 Z2912 104) 120),(R u120 (R u104 Z2912 104) 120)⟩⟩,⟨⟨Z247,(R Z4098 u78 78),Z6812,Z247⟩,⟨Z1104,Z4732,Z1104,Z1104⟩,⟨(R (R Z1923 u103 103) u117 117),Z5350,(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u126 Z3198 126),(R Z5828 u117 117),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z491 u78 78),Z4292,(R Z6961 u28 28),(R Z491 u78 78)⟩,⟨Z1282,(R Z4847 u100 100),Z1282,Z1282⟩,⟨(R u44 Z2251 44),(R Z5466 u112 112),(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3427,Z6076,Z3427,Z3427⟩⟩,⟨⟨Z663,Z4436,Z7220,Z663⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z4985 u78 78),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2556 u117 117),(R Z5577 u117 117),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3633,Z6392,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3992,Z6722,(R u65 Z34 65)⟩,⟨Z956,Z4630,Z7622,Z956⟩,⟨(R u65 Z1698 65),(R Z5273 u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2954 121),Z5755,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u7 Z314 7),Z4196,(R Z6842 u28 28),(R u7 Z314 7)⟩,⟨(R u7 Z1141 7),Z4778,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,Z5381,Z2083,Z2083⟩,⟨Z3258,Z5856,Z3258,Z3258⟩⟩,⟨⟨(R Z544 u79 79),(R Z4322 u100 100),Z7009,(R Z544 u79 79)⟩,⟨Z1340,Z4882,Z1340,Z1340⟩,⟨Z2310,(R (R Z5490 u112 112) u117 117),Z2310,Z2310⟩,⟨Z3471,Z6158,Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z4473 u100 100),Z7300,Z758⟩,⟨(R u126 Z1539 126),(R Z5019 u78 78),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2623,Z5611,Z2623,Z2623⟩,⟨Z3710,Z6452,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4031,Z6757,(R u65 Z66 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z4658 u112 112) u117 117),(R (R Z7695 u28 28) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1758,(R (R Z5294 u112 112) u117 117),Z1758,Z1758⟩,⟨(R u57 Z3019 57),Z5777,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u1 Z396 1),Z4235,(R Z6881 u116 116),(R u1 Z396 1)⟩,⟨Z1177,Z4800,Z1177,Z1177⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5401 u112 112),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3322,Z5980,Z3322,Z3322⟩⟩,⟨⟨Z577,Z4367,Z7061,Z577⟩,⟨Z1388,(R (R Z4925 u78 78) u100 100),Z1388,Z1388⟩,⟨(R u126 Z2380 126),(R Z5522 u100 100),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,Z6224,Z3545,Z3545⟩⟩,⟨⟨(R u1 Z814 1),(R Z4506 u100 100),Z7367,(R u1 Z814 1)⟩,⟨Z1580,(R Z5042 u78 78),Z1580,Z1580⟩,⟨(R Z2664 u116 116),(R Z5633 u112 112),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3760,(R Z6526 u116 116),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4064 u78 78),Z6786,(R Z162 u20 20)⟩,⟨(R Z1072 u117 117),Z4692,Z7769,(R Z1072 u117 117)⟩,⟨Z1822,Z5321,Z1822,Z1822⟩,⟨(R u121 Z3057 121),(R Z5803 u117 117),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z456,Z4263,Z6901,Z456⟩,⟨(R u120 (R u84 Z1226 84) 120),Z4825,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2232,Z5429,Z2232,Z2232⟩,⟨Z3375,(R Z6024 u116 116),Z3375,Z3375⟩⟩,⟨⟨Z609,Z4404,Z7138,Z609⟩,⟨(R u84 Z1431 84),(R Z4958 u78 78),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2439,Z5553,Z2439,Z2439⟩,⟨Z3593,Z6300,Z3593,Z3593⟩⟩,⟨⟨Z881,(R Z4574 u117 117),(R Z7486 u116 116),Z881⟩,⟨Z1614,Z5216,Z1614,Z1614⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z5667 u100 100),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3830,(R Z6594 u116 116),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3885,Z6708,(R u65 Z22 65)⟩,⟨Z915,(R Z4608 u117 117),(R Z7590 u28 28),Z915⟩,⟨Z1656,(R Z5249 u100 100),Z1656,Z1656⟩,⟨(R u57 Z2939 57),(R (R Z5692 u100 100) u112 112),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z269 u38 38),(R Z4104 u78 78),(R Z6819 u28 28),(R Z269 u38 38)⟩,⟨Z1114,(R Z4742 u78 78),Z1114,Z1114⟩,⟨(R u102 Z1957 102),(R Z5355 u100 100),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u126 Z3203 126),Z5837,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z503,(R Z4300 u117 117),Z6973,Z503⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z4863,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u44 Z2255 44),Z5471,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3443,Z6100,Z3443,Z3443⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4444 u112 112),(R (R Z7255 u28 28) u116 116),(R (R Z677 u30 30) u46 46)⟩,⟨Z1484,(R Z4990 u78 78),Z1484,Z1484⟩,⟨(R u54 Z2573 54),Z5586,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3644,Z6408,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3999,Z6732,(R u1 Z38 1)⟩,⟨(R u84 Z998 84),(R Z4635 u117 117),(R Z7643 u28 28),(R u84 Z998 84)⟩,⟨(R u65 Z1704 65),Z5280,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2958 121),(R Z5761 u112 112),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4203,Z6849,(R u71 Z325 71)⟩,⟨(R u7 Z1148 7),Z4785,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2112 121),Z5385,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3263,(R Z5864 u117 117),Z3263,Z3263⟩⟩,⟨⟨Z548,(R Z4342 u112 112),(R Z7025 u116 116),Z548⟩,⟨Z1361,(R Z4887 u112 112),Z1361,Z1361⟩,⟨(R (R Z2320 u46 46) u61 61),Z5497,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3495,Z6168,Z3495,Z3495⟩⟩,⟨⟨Z773,(R Z4482 u100 100),(R Z7322 u28 28),Z773⟩,⟨Z1553,(R Z5024 u78 78),Z1553,Z1553⟩,⟨Z2637,Z5617,Z2637,Z2637⟩,⟨Z3732,Z6466,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4042,Z6763,(R u65 Z70 65)⟩,⟨Z1025,(R Z4667 u112 112),(R Z7735 u28 28),Z1025⟩,⟨Z1787,(R Z5299 u117 117),Z1787,Z1787⟩,⟨(R u57 Z3029 57),(R Z5784 u117 117),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4240 u117 117),Z6887,(R u65 Z421 65)⟩,⟨(R (R Z1205 u20 20) u56 56),Z4805,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R Z2185 u108 108),Z5406,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3328,Z5988,Z3328,Z3328⟩⟩,⟨⟨Z584,(R Z4376 u100 100),(R Z7072 u28 28),Z584⟩,⟨Z1392,(R Z4935 u78 78),Z1392,Z1392⟩,⟨Z2402,(R Z5526 u100 100),Z2402,Z2402⟩,⟨Z3550,Z6240,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z840 65),(R Z4512 u100 100),(R Z7444 u28 28),(R u65 Z840 65)⟩,⟨Z1586,(R (R Z5047 u78 78) u117 117),Z1586,Z1586⟩,⟨Z2674,Z5638,Z2674,Z2674⟩,⟨Z3784,(R Z6538 u28 28),Z3784,Z3784⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4072 u78 78),Z6794,(R Z166 u20 20)⟩,⟨Z1076,Z4703,Z7795,Z1076⟩,⟨(R u44 Z1832 44),(R Z5333 u112 112),(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨Z3071,Z5810,Z3071,Z3071⟩⟩,⟨⟨Z464,Z4275,(R Z6922 u28 28),Z464⟩,⟨(R u57 Z1244 57),(R Z4831 u112 112),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2238 u108 108),(R Z5436 u112 112),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3384,Z6032,Z3384,Z3384⟩⟩,⟨⟨Z621,(R Z4408 u117 117),Z7173,Z621⟩,⟨(R u84 Z1435 84),(R Z4964 u78 78),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R (R (R Z2452 u79 79) u103 103) u112 112),Z5560,(R (R (R Z2452 u79 79) u103 103) u112 112),(R (R (R Z2452 u79 79) u103 103) u112 112)⟩,⟨Z3606,Z6316,Z3606,Z3606⟩⟩,⟨⟨(R Z887 u20 20),Z4583,Z7503,(R Z887 u20 20)⟩,⟨Z1633,(R Z5223 u100 100),Z1633,Z1633⟩,⟨Z2836,(R Z5672 u100 100),Z2836,Z2836⟩,⟨Z3841,Z6604,Z3841,Z3841⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37226 ok37226)
