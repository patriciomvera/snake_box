import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s30388 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1144030862041055243) (lf 90117) (lf 90117)) (node (lf 7449485359) (lf 9371810780636921724982) (lf 7449485359) (lf 7449485359)) (node (lf 14430134419) (lf 134702523744288) (lf 14430134419) (lf 14430134419)) (node (lf 1720444884563509310) (lf 891795194289356822) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 385041) (lf 14227767354) (lf 385041) (lf 385041)) (node (lf 12953526455) (lf 8486421113790339317824) (lf 12953526455) (lf 12953526455)) (node (lf 1826911) (lf 1130517867491098672) (lf 1826911) (lf 1826911)) (node (lf 3391773) (lf 7453340377673756033056) (lf 3391773) (lf 3391773))) (node (node (lf 10404224881745549475850) (lf 7527091322972686172188) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 13356277955) (lf 1026938369899003990) (lf 13356277955) (lf 13356277955)) (node (lf 1892455) (lf 7674512142180183867400) (lf 1892455) (lf 1892455)) (node (lf 3195211) (lf 909820590197129258) (lf 3195211) (lf 3195211))) (node (node (lf 15235113123) (lf 918828889097732140) (lf 15235113123) (lf 15235113123)) (node (lf 58829979623499) (lf 1103475376589717516) (lf 58829979623499) (lf 58829979623499)) (node (lf 1666396739890462770) (lf 7453178237092054122508) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 12885426187))) (node (node (node (lf 1597587) (lf 94568469331996) (lf 1597587) (lf 1597587)) (node (lf 12953460909) (lf 9371927874227233570870) (lf 12953460909) (lf 12953460909)) (node (lf 52232641470487) (lf 138000118136868) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162371) (lf 7453367393773962166294) (lf 3162371) (lf 3162371))) (node (node (lf 1204243) (lf 117661435084876) (lf 1204243) (lf 1204243)) (node (lf 12953559197) (lf 8412724209487914467392) (lf 12953559197) (lf 12953559197)) (node (lf 140202833862875) (lf 16845832296) (lf 140202833862875) (lf 140202833862875)) (node (lf 3309863) (lf 909820588183601188) (lf 3309863) (lf 3309863))) (node (node (lf 1279038238836817932) (lf 7822338307344378200092) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 11953940565911115702276) (lf 9150612004428334268512) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1071983720075411622) (lf 765686706262540296) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3490139) (lf 104465953521726) (lf 3490139) (lf 3490139))) (node (node (lf 15503515811) (lf 1008900881645305900) (lf 15503515811) (lf 15503515811)) (node (lf 42336231399437) (lf 137998641692692) (lf 42336231399437) (lf 42336231399437)) (node (lf 9224480056518695862450) (lf 855785093665898508) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 981870486713761803))) (node (node (node (lf 13221568645) (lf 105564659515436) (lf 13221568645) (lf 13221568645)) (node (lf 169328347856932) (lf 1035933474257109050) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711868629) (lf 1103486373450989606) (lf 16711868629) (lf 16711868629)) (node (lf 3211529) (lf 7674566195271317061658) (lf 3211529) (lf 3211529))) (node (node (lf 46732801187861) (lf 125358687682646) (lf 46732801187861) (lf 46732801187861)) (node (lf 11732696719620923932718) (lf 8412679180088710447180) (lf 11732696719620923932718) (lf 11732696719620923932718)) (node (lf 15101321425) (lf 1130525565414785092) (lf 15101321425) (lf 15101321425)) (node (lf 3522869) (lf 828755801064947750) (lf 3522869) (lf 3522869))) (node (node (lf 8117414157133615890572) (lf 9371972895929856196636) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377182341) (lf 1103469878763061256) (lf 125908377182341) (lf 125908377182341)) (node (lf 13355938164155175485482) (lf 7453367386077380771848) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3342697) (lf 7674737351848366751806) (lf 3342697) (lf 3342697))) (node (node (lf 58827026554915) (lf 9371810779537410097204) (lf 58827026554915) (lf 58827026554915)) (node (lf 5436465227) (lf 138001058545686) (lf 5436465227) (lf 5436465227)) (node (lf 17114800375) (lf 7674539170375017906196) (lf 17114800375) (lf 17114800375)) (lf 1144013269854748683))) (node (node (node (lf 221195) (lf 125356405981236) (lf 221195) (lf 221195)) (node (lf 93696104730988573316399126) (lf 1144034160575987770) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12765570287405265141786) (lf 1130511270018580522) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3326223) (lf 855771894291660832) (lf 3326223) (lf 3326223))) (node (node (lf 954862087519248516) (lf 136354877866086) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 106115288670369) (lf 981901274113589332) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 134704133898320) (lf 15369789603) (lf 15369789603)) (node (lf 3375425) (lf 8781541983078813581350) (lf 3375425) (lf 3375425))) (node (node (lf 1297089471455658000) (lf 864785690750566444) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 126458200121538) (lf 1130512367248523272) (lf 126458200121538) (lf 126458200121538)) (node (lf 17114718439) (lf 7010429357724455305228) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 8781587038866296668234) (lf 3424633) (lf 3424633))) (node (node (lf 24741897609229) (lf 981884780365168694) (lf 24741897609229) (lf 24741897609229)) (node (lf 1513262256791060496) (lf 1130500273828397082) (lf 1513262256791060496) (lf 1513262256791060496)) (node (lf 1153058410315284664) (lf 909828289731313684) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 981890277923356683)))) (node (node (node (node (lf 286727) (lf 1008926169741606923) (lf 286727) (lf 286727)) (node (lf 4228243495) (lf 8265096208204882935862) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 1103490771094913056) (lf 1744981) (lf 1744981)) (node (lf 9445881521099734106334) (lf 7453232285785140805654) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 647215) (lf 868410) (lf 647215) (lf 647215)) (node (lf 16711622837) (lf 8265096213702441074752) (lf 16711622837) (lf 16711622837)) (node (lf 53332690001999) (lf 138000521297968) (lf 53332690001999) (lf 53332690001999)) (node (lf 3522845) (lf 7453376406470775062560) (lf 3522845) (lf 3522845))) (node (node (lf 10537361555) (lf 819740901202378780) (lf 10537361555) (lf 10537361555)) (node (lf 13624729795) (lf 8412724223781565628506) (lf 13624729795) (lf 13624729795)) (node (lf 57731273252903) (lf 7453160220494521352200) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244369) (lf 7453340386469849055280) (lf 3244369) (lf 3244369))) (node (node (lf 10773132750418740527108) (lf 8412670155297269645356) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291179273090748661770) (lf 138001058463756) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2007251) (lf 7010483400919983849484) (lf 2007251) (lf 2007251)) (lf 15301640199))) (node (node (node (lf 872488965) (lf 105563585773596) (lf 872488965) (lf 872488965)) (node (lf 3959857203) (lf 1026920777712959542) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248573974) (lf 16845832228) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3227907) (lf 8191246163922941165590) (lf 3227907) (lf 3227907))) (node (node (lf 1812127763) (lf 136353133035596) (lf 1812127763) (lf 1812127763)) (node (lf 864795044384964764) (lf 8486529200181396406336) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 17114603743) (lf 1103490773108179006) (lf 17114603743) (lf 17114603743)) (node (lf 3244331) (lf 111063023042596) (lf 3244331) (lf 3244331))) (node (node (lf 86322065875085) (lf 8043735265026314502172) (lf 86322065875085) (lf 86322065875085)) (node (lf 117111747289283) (lf 9372063005305799114848) (lf 117111747289283) (lf 117111747289283)) (node (lf 66527500755045) (lf 828753600028393480) (lf 66527500755045) (lf 66527500755045)) (node (lf 3318163) (lf 936857586492899398) (lf 3318163) (lf 3318163))) (node (node (lf 11879637129) (lf 1035922479409578028) (lf 11879637129) (lf 11879637129)) (node (lf 5436448781) (lf 138001058529300) (lf 5436448781) (lf 5436448781)) (node (lf 2007221) (lf 7305766414088694906892) (lf 2007221) (lf 2007221)) (lf 85769020735499))) (node (node (node (lf 73735) (lf 123156845821996) (lf 73735) (lf 73735)) (node (lf 1098981675520925874) (lf 981896874993221690) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 1843413) (lf 1103492970520854566) (lf 1843413) (lf 1843413)) (node (lf 3326217) (lf 7453250302382673575962) (lf 3326217) (lf 3326217))) (node (node (lf 10182981059645553156114) (lf 125358956118106) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 17114341567) (lf 8412724216084984234060) (lf 17114341567) (lf 17114341567)) (node (lf 9445746397716005126304) (lf 1103496271203270726) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3473719) (lf 855785095410728998) (lf 3473719) (lf 3473719))) (node (node (lf 1826977) (lf 8412526040109193527340) (lf 1826977) (lf 1826977)) (node (lf 56630151012419) (lf 1130494775062216712) (lf 56630151012419) (lf 56630151012419)) (node (lf 827469) (lf 8191264170624869285896) (lf 827469) (lf 827469)) (node (lf 3211631) (lf 8781560010671462629438) (lf 3211631) (lf 3211631))) (node (node (lf 90068884532267570048622602) (lf 9371900851529957670964) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5302214727) (lf 1103492969447112726) (lf 5302214727) (lf 5302214727)) (node (lf 17114783975) (lf 7305631310497920057364) (lf 17114783975) (lf 17114783975)) (lf 105557411708939))) (node (node (node (lf 42334217805837) (lf 139650057355316) (lf 42334217805837) (lf 42334217805837)) (node (lf 101717107859607) (lf 1117018059967332410) (lf 101717107859607) (lf 101717107859607)) (node (lf 9224371956933029609626) (lf 1130517867088445482) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162391) (lf 7453232291282698944544) (lf 3162391) (lf 3162391))) (node (node (lf 1252047976952643590) (lf 139654620758136) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 9445602264933595545776) (lf 1026937270387376212) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1876069) (lf 138004682096744) (lf 1876069) (lf 1876069)) (node (lf 3522881) (lf 936839988938145830) (lf 3522881) (lf 3522881))) (node (node (lf 15100813469) (lf 7527136367765052981292) (lf 15100813469) (lf 15100813469)) (node (lf 1712327) (lf 1103503963624030216) (lf 1712327) (lf 1712327)) (node (lf 16040730801) (lf 7674512144379207122956) (lf 16040730801) (lf 16040730801)) (lf 3187075)) (node (node (lf 3288703013) (lf 100062672142390) (lf 3288703013) (lf 3288703013)) (node (lf 1843409) (lf 1130512368456482842) (lf 1843409) (lf 1843409)) (node (lf 2056413) (lf 7453340371076686266388) (lf 2056413) (lf 2056413)) (lf 105560230330375)))) (node (node (node (node (lf 286739) (lf 1026943867054456843) (lf 286739) (lf 286739)) (node (lf 35737416605713) (lf 9371900852629469298742) (lf 35737416605713) (lf 35737416605713)) (node (lf 1531270608053633044) (lf 1130517866417356832) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2105599) (lf 7305703369191469744150) (lf 2105599) (lf 2105599))) (node (node (lf 3288473613) (lf 117660629778496) (lf 3288473613) (lf 3288473613)) (node (lf 34638576050203) (lf 9371900858127027437632) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825364451415) (lf 134703463465030) (lf 69825364451415) (lf 69825364451415)) (node (lf 3277089) (lf 8191264183819008819232) (lf 3277089) (lf 3277089))) (node (node (lf 119857237680274) (lf 85769020981276) (lf 119857237680274) (lf 119857237680274)) (node (lf 15235375299) (lf 9371954915616207143002) (lf 15235375299) (lf 15235375299)) (node (lf 108203214755541699262988326) (lf 7674539163777948139528) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424597) (lf 7674737344151785357360) (lf 3424597) (lf 3424597))) (node (node (lf 56628540137507) (lf 8043744281021662281772) (lf 56628540137507) (lf 56628540137507)) (node (lf 119860459299010) (lf 1130512367516958732) (lf 119860459299010) (lf 119860459299010)) (node (lf 2023635) (lf 909804095509135372) (lf 2023635) (lf 2023635)) (lf 16643981323))) (node (node (node (lf 1409392645) (lf 125354795368476) (lf 1409392645) (lf 1409392645)) (node (lf 12282405043) (lf 1116992771199942710) (lf 12282405043) (lf 12282405043)) (node (lf 14967038103) (lf 138002265882660) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 909809595080851478) (lf 3318163) (lf 3318163))) (node (node (lf 12013707411) (lf 123159530176596) (lf 12013707411) (lf 12013707411)) (node (lf 69823350956091) (lf 9150620994035402981440) (lf 69823350956091) (lf 69823350956091)) (node (lf 17114587351) (lf 1130517868430622782) (lf 17114587351) (lf 17114587351)) (node (lf 3211569) (lf 909835981346619428) (lf 3211569) (lf 3211569))) (node (node (lf 121506840682645) (lf 8486466129995403804700) (lf 121506840682645) (lf 121506840682645)) (node (lf 15369609413) (lf 1144040757645885542) (lf 15369609413) (lf 15369609413)) (node (lf 197920146923620) (lf 7305676339897124077576) (lf 197920146923620) (lf 197920146923620)) (node (lf 3490145) (lf 999910180299456586) (lf 3490145) (lf 3490145))) (node (node (lf 11812520072) (lf 819754092120686644) (lf 11812520072) (lf 11812520072)) (node (lf 112713566560397) (lf 1130525562193559572) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147479) (lf 8781541968785162420236) (lf 8121147479) (lf 8121147479)) (lf 1116987273641295883))) (node (node (node (lf 1122313) (lf 139649520484396) (lf 1122313) (lf 1122313)) (node (lf 1098981675520925844) (lf 981902372551442490) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 136354475983060) (lf 134701315325990) (lf 136354475983060) (lf 136354475983060)) (node (lf 3260685) (lf 7453367395972985421850) (lf 3260685) (lf 3260685))) (node (node (lf 99516339626117) (lf 15033253984) (lf 99516339626117) (lf 99516339626117)) (node (lf 35738356162593) (lf 1026932872340865100) (lf 35738356162593) (lf 35738356162593)) (node (lf 6778806339) (lf 138001997692998) (lf 6778806339) (lf 6778806339)) (node (lf 3440955) (lf 936849888703545382) (lf 3440955) (lf 3440955))) (node (node (lf 1564823) (lf 7084369473998944649260) (lf 1564823) (lf 1564823)) (node (lf 12027736546106338197510) (lf 1130500272620437512) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 69826438324327) (lf 5534689831825006821388) (lf 69826438324327) (lf 69826438324327)) (node (lf 3482023) (lf 8191264204709729747014) (lf 3482023) (lf 3482023))) (node (node (lf 11544125602) (lf 9371954894725486215220) (lf 11544125602) (lf 11544125602)) (node (lf 7449731143) (lf 1130525562327777302) (lf 7449731143) (lf 7449731143)) (node (lf 16577781943) (lf 81370840072212) (lf 16577781943) (lf 16577781943)) (lf 119852807700491))) (node (node (node (lf 95118293049477) (lf 117659958689846) (lf 95118293049477) (lf 95118293049477)) (node (lf 9076653869361651925158) (lf 1144040757645852730) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853197) (lf 138001058758704) (lf 14832853197) (lf 14832853197)) (node (lf 3293463) (lf 7305703374689027883040) (lf 3293463) (lf 3293463))) (node (node (lf 118209782145171) (lf 8412490002516081475612) (lf 118209782145171) (lf 118209782145171)) (node (lf 9445602263833815416992) (lf 8486484176279750525014) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 7047258181) (lf 7453115184498247565320) (lf 7047258181) (lf 7047258181)) (node (lf 3227973) (lf 936849888971980842) (lf 3227973) (lf 3227973))) (node (node (lf 2617548835) (lf 8412580083304722071596) (lf 2617548835) (lf 2617548835)) (node (lf 14027366537) (lf 1130534357481406472) (lf 14027366537) (lf 14027366537)) (node (lf 15973613744) (lf 6272568601973985820684) (lf 15973613744) (lf 15973613744)) (lf 3383707)) (node (node (lf 103365905588394) (lf 7822284278442500816950) (lf 103365905588394) (lf 103365905588394)) (node (lf 5704933443) (lf 1130525562596212762) (lf 5704933443) (lf 5704933443)) (node (lf 2007261) (lf 8781541973183208931348) (lf 2007261) (lf 2007261)) (lf 954875276826345483)))) (node (node (node (node (lf 1204357) (lf 1117018059967332363) (lf 1204357) (lf 1204357)) (node (lf 1369129474381430800) (lf 8265123229802647207990) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 14832803989) (lf 137999447556128) (lf 14832803989) (lf 14832803989)) (node (lf 17249018081) (lf 909828289865531414) (lf 17249018081) (lf 17249018081))) (node (node (lf 5435957257) (lf 126456722931776) (lf 5435957257) (lf 5435957257)) (node (lf 1414164371814563866) (lf 8412697187890150195264) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 12913288357932669026382) (lf 138002669437008) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3162407) (lf 891803990382395428) (lf 3162407) (lf 3162407))) (node (node (lf 15944730714125) (lf 8043645193033766928412) (lf 15944730714125) (lf 15944730714125)) (node (lf 46734412128261) (lf 1117012562409242714) (lf 46734412128261) (lf 46734412128261)) (node (lf 135805726941351) (lf 7305631303900850290696) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424599) (lf 909823888732012592) (lf 3424599) (lf 3424599))) (node (node (lf 10847144912192639614982) (lf 9371909854331165917228) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 14631395522) (lf 1130534357749841932) (lf 14631395522) (lf 14631395522)) (node (lf 2056371) (lf 7305676342096147333132) (lf 2056371) (lf 2056371)) (lf 864776894657298443))) (node (node (node (lf 4630683653) (lf 139648446742556) (lf 4630683653) (lf 4630683653)) (node (lf 12282388627) (lf 954868679756480570) (lf 12282388627) (lf 12282388627)) (node (lf 122609976533143) (lf 1130496976098770982) (lf 122609976533143) (lf 122609976533143)) (node (lf 3514795) (lf 720660605190799386) (lf 3514795) (lf 3514795))) (node (node (lf 14161207443) (lf 136353669906516) (lf 14161207443) (lf 14161207443)) (node (lf 69823216705591) (lf 9372062987713613070400) (lf 69823216705591) (lf 69823216705591)) (node (lf 193520556818512) (lf 138001460822078) (lf 193520556818512) (lf 193520556818512)) (node (lf 3375413) (lf 999910174259494948) (lf 3375413) (lf 3375413))) (node (node (lf 121506572181645) (lf 1008892085552283676) (lf 121506572181645) (lf 121506572181645)) (node (lf 15369543813) (lf 1130484879457419272) (lf 15369543813) (lf 15369543813)) (node (lf 7181459531) (lf 7453277314084833198088) (lf 7181459531) (lf 7181459531)) (node (lf 3178857) (lf 1071971072872398928) (lf 3178857) (lf 3178857))) (node (node (lf 1400875) (lf 8043645206227906461748) (lf 1400875) (lf 1400875)) (node (lf 936861435992506508) (lf 137998775910422) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 8523800631) (lf 7674521155976508391444) (lf 8523800631) (lf 8523800631)) (lf 918833285130780683))) (node (node (node (lf 145136138895364) (lf 112162266251316) (lf 145136138895364) (lf 145136138895364)) (node (lf 65425170161687) (lf 1026940568519524410) (lf 65425170161687) (lf 65425170161687)) (node (lf 1558297154224275530) (lf 1130500274902138922) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3211535) (lf 7674755346455666966554) (lf 3211535) (lf 3211535))) (node (node (lf 810733704834072708) (lf 15301689444) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 175926222913568) (lf 1117004865827848268) (lf 175926222913568) (lf 175926222913568)) (node (lf 7181459523) (lf 1103503968053215306) (lf 7181459523) (lf 7181459523)) (node (lf 3211583) (lf 7453340380972290916390) (lf 3211583) (lf 3211583))) (node (node (lf 1318945) (lf 8486322023603420708908) (lf 1318945) (lf 1318945)) (node (lf 14430036163) (lf 1130507969201946632) (lf 14430036163) (lf 14430036163)) (node (lf 69826438291535) (lf 6124985642184786214924) (lf 69826438291535) (lf 69826438291535)) (node (lf 3506547) (lf 8781650087062056714310) (lf 3506547) (lf 3506547))) (node (node (lf 1417261) (lf 864791188308705334) (lf 1417261) (lf 1417261)) (node (lf 12396644407632502292496) (lf 1130491477735243802) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 206716307161192) (lf 7453250299084138692628) (lf 206716307161192) (lf 206716307161192)) (lf 136347495383051))) (node (node (node (lf 112160656171140) (lf 12214681654) (lf 112160656171140) (lf 112160656171140)) (node (lf 9076653868811560468630) (lf 7896125303430559924288) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 1130511270421233712) (lf 15101304989) (lf 15101304989)) (node (lf 3244315) (lf 909828290536620064) (lf 3244315) (lf 3244315))) (node (node (lf 32437539397651) (lf 9150395794262824747036) (lf 32437539397651) (lf 32437539397651)) (node (lf 5033746499) (lf 8412724221582542372950) (lf 5033746499) (lf 5033746499)) (node (lf 134155788370116) (lf 6124985639985762959368) (lf 134155788370116) (lf 134155788370116)) (node (lf 3227975) (lf 7453376411968333201450) (lf 3227975) (lf 3227975))) (node (node (lf 11476983971) (lf 8043699245025388494892) (lf 11476983971) (lf 11476983971)) (node (lf 1663051) (lf 1130491476795719692) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 693631310845132812) (lf 974931) (lf 974931)) (lf 3539327)) (node (node (lf 103365905588364) (lf 8412580088802280210486) (lf 103365905588364) (lf 103365905588364)) (node (lf 14698586323) (lf 1130494776672829472) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 8781559987581718446100) (lf 2089087) (lf 2089087)) (lf 963886874261880843))))) (node (node (node (node (node (lf 155653) (lf 1008923970718318603) (lf 155653) (lf 155653)) (node (lf 3154468903) (lf 8043699250522946633782) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 138001058627616) (lf 14698569923) (lf 14698569923)) (node (lf 1720444884026638398) (lf 909809593067274262) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 647185) (lf 15033172026) (lf 647185) (lf 647185)) (node (lf 136902151184567) (lf 918839884214009920) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690034775) (lf 1103503966308384816) (lf 53332690034775) (lf 53332690034775)) (node (lf 3440925) (lf 855771897110446112) (lf 3440925) (lf 3440925))) (node (node (lf 10404368996933625331722) (lf 8043600157037493141532) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 13624713411) (lf 9371972927815693402198) (lf 13624713411) (lf 13624713411)) (node (lf 57731273482311) (lf 8191020976244990836744) (lf 57731273482311) (lf 57731273482311)) (node (lf 3260747) (lf 8781559999676346351658) (lf 3260747) (lf 3260747))) (node (node (lf 1017911383730471075) (lf 9150503889449974857772) (lf 1017911383730471075) (lf 1017911383730471075)) (node (lf 58829979639883) (lf 1130496974353940492) (lf 58829979639883) (lf 58829979639883)) (node (lf 2023669) (lf 7674539165976971395084) (lf 2023669) (lf 2023669)) (lf 14227767307))) (node (node (node (lf 1597603) (lf 98966515908636) (lf 1597603) (lf 1597603)) (node (lf 1581233) (lf 8412724203990356328502) (lf 1581233) (lf 1581233)) (node (lf 47834326425623) (lf 134701985955876) (lf 47834326425623) (lf 47834326425623)) (node (lf 3187075) (lf 7674728322658879438870) (lf 3187075) (lf 3187075))) (node (node (lf 1543675923) (lf 123158993305676) (lf 1543675923) (lf 1543675923)) (node (lf 12685058221) (lf 8486511185782886891584) (lf 12685058221) (lf 12685058221)) (node (lf 15101321435) (lf 138004682702958) (lf 15101321435) (lf 15101321435)) (node (lf 3326247) (lf 936842186350477348) (lf 3326247) (lf 3326247))) (node (node (lf 1279039888305586188) (lf 8412634117704157593628) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13758931139) (lf 9371972933313251541088) (lf 13758931139) (lf 13758931139)) (node (lf 1108012517094375590) (lf 909801896485879816) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3539291) (lf 909834889216999492) (lf 3539291) (lf 3539291))) (node (node (lf 15503646887) (lf 1026915280154820652) (lf 15503646887) (lf 15503646887)) (node (lf 5167996941) (lf 1130494775867523092) (lf 5167996941) (lf 5167996941)) (node (lf 2040053) (lf 891813890684928012) (lf 2040053) (lf 2040053)) (lf 1008892084880637959))) (node (node (node (lf 10000375941) (lf 112161729380396) (lf 10000375941) (lf 10000375941)) (node (lf 169328347856916) (lf 105560230330426) (lf 169328347856916) (lf 169328347856916)) (node (lf 1843415) (lf 1130507971215212582) (lf 1843415) (lf 1843415)) (node (lf 3227913) (lf 909811792090529818) (lf 3227913) (lf 3227913))) (node (node (lf 46732801122309) (lf 14362165334) (lf 46732801122309) (lf 46732801122309)) (node (lf 11732696719620923899950) (lf 8486466156383682871372) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 123709890896033) (lf 1130534361507938372) (lf 123709890896033) (lf 123709890896033)) (node (lf 3359031) (lf 7453250308979743342630) (lf 3359031) (lf 3359031))) (node (node (lf 1319067) (lf 9371981903129110954012) (lf 1319067) (lf 1319067)) (node (lf 8412670172895966150788) (lf 1130491476527284232) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 876645) (lf 7453376393276635529224) (lf 876645) (lf 876645)) (node (lf 3391851) (lf 8781541996272953114686) (lf 3391851) (lf 3391851))) (node (node (lf 58827831894059) (lf 8412634130898297126964) (lf 58827831894059) (lf 58827831894059)) (node (lf 5436465223) (lf 1130507970141470742) (lf 5436465223) (lf 5436465223)) (node (lf 16712130791) (lf 720657306655916052) (lf 16712130791) (lf 16712130791)) (lf 100059450884107))) (node (node (node (lf 352267) (lf 126455917625396) (lf 352267) (lf 352267)) (node (lf 101717107957911) (lf 123152416636986) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245001371) (lf 1103490771766001706) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178773) (lf 909815090625413152) (lf 3178773) (lf 3178773))) (node (node (lf 1237015) (lf 139653412798566) (lf 1237015) (lf 1237015)) (node (lf 141300197695665) (lf 9371927890719907987540) (lf 141300197695665) (lf 141300197695665)) (node (lf 15504007363) (lf 1130534362313244752) (lf 15504007363) (lf 15504007363)) (node (lf 3408193) (lf 7674755353052736733222) (lf 3408193) (lf 3408193))) (node (node (lf 10625756967207516209168) (lf 981879282807029804) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 14027382981) (lf 1103492968507588616) (lf 14027382981) (lf 14027382981)) (node (lf 17047609574) (lf 7231790286609372577804) (lf 17047609574) (lf 17047609574)) (lf 3449251)) (node (node (lf 3020251173) (lf 1008906378532044854) (lf 3020251173) (lf 3020251173)) (node (lf 15101206733) (lf 138001058578458) (lf 15101206733) (lf 15101206733)) (node (lf 2089211) (lf 936849887495585812) (lf 2089211) (lf 2089211)) (lf 1008911876090232839)))) (node (node (node (node (lf 155659) (lf 1026940568519524363) (lf 155659) (lf 155659)) (node (lf 7449468967) (lf 8412670160794827784246) (lf 7449468967) (lf 7449468967)) (node (lf 186922681647172) (lf 1130512368859136032) (lf 186922681647172) (lf 186922681647172)) (node (lf 9445881521099734106302) (lf 7674593214670058078230) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 9961593105863934033926) (lf 16643981370) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 16711688377) (lf 8412670166292385923136) (lf 16711688377) (lf 16711688377)) (node (lf 69825498701911) (lf 1130534360165761072) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178785) (lf 7674737335355692335136) (lf 3178785) (lf 3178785))) (node (node (lf 14698127515) (lf 9371765730346996776988) (lf 14698127515) (lf 14698127515)) (node (lf 14161600707) (lf 8486511200076538052698) (lf 14161600707) (lf 14161600707)) (node (lf 61029808365607) (lf 5903651732698609958920) (lf 61029808365607) (lf 61029808365607)) (node (lf 3342673) (lf 7453367408067613327408) (lf 3342673) (lf 3342673))) (node (node (lf 10773348923200854310916) (lf 954857686116761644) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 99740291233317385855918090) (lf 1130507969470382092) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007219) (lf 7305631306099873546252) (lf 2007219) (lf 2007219)) (lf 15301640203))) (node (node (node (lf 1409359877) (lf 116558702215196) (lf 1409359877) (lf 1409359877)) (node (lf 3557187619) (lf 9371972910223507357750) (lf 3557187619) (lf 3557187619)) (node (lf 14430134471) (lf 138001460477988) (lf 14430134471) (lf 14430134471)) (node (lf 3252619) (lf 8781541974282720559126) (lf 3252619) (lf 3252619))) (node (node (lf 5570224147) (lf 139651667968076) (lf 5570224147) (lf 5570224147)) (node (lf 1564735) (lf 1026926275271098432) (lf 1564735) (lf 1564735)) (node (lf 140202699612375) (lf 1130512370872401982) (lf 140202699612375) (lf 140202699612375)) (node (lf 3260715) (lf 891817184522125348) (lf 3260715) (lf 3260715))) (node (node (lf 121506572230797) (lf 8265096193911231774748) (lf 121506572230797) (lf 121506572230797)) (node (lf 125907840311491) (lf 1117018059967381604) (lf 125907840311491) (lf 125907840311491)) (node (lf 197919140266084) (lf 7305658325498614562824) (lf 197919140266084) (lf 197919140266084)) (node (lf 3342687) (lf 108864000032838) (lf 3342687) (lf 3342687))) (node (node (lf 12416508041) (lf 1116987273641803820) (lf 12416508041) (lf 12416508041)) (node (lf 5167947789) (lf 1130507970007253012) (lf 5167947789) (lf 5167947789)) (node (lf 2023543) (lf 7453340366678639755276) (lf 2023543) (lf 2023543)) (lf 1116978477548142603))) (node (node (node (lf 188423) (lf 125355869110316) (lf 188423) (lf 188423)) (node (lf 9002857885867424759956) (lf 1035940071326974010) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 16711950549) (lf 1130514568285077542) (lf 16711950549) (lf 16711950549)) (node (lf 3178765) (lf 7453277323980437848090) (lf 3178765) (lf 3178765))) (node (node (lf 99516339626131) (lf 14630600794) (lf 99516339626131) (lf 99516339626131)) (node (lf 17114325175) (lf 8486511192379956658252) (lf 17114325175) (lf 17114325175)) (node (lf 1859683) (lf 1130517868967493702) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 882806693175001126) (lf 3522871) (lf 3522871))) (node (node (lf 1269911) (lf 810742498040643628) (lf 1269911) (lf 1269911)) (node (lf 56630687883331) (lf 1103475376321282056) (lf 56630687883331) (lf 56630687883331)) (node (lf 827437) (lf 909801898499457032) (lf 827437) (lf 827437)) (node (lf 3244399) (lf 8781541999571487998020) (lf 3244399) (lf 3244399))) (node (node (lf 90068884532266470469812234) (lf 8486466143189543338036) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 6375989323) (lf 1130514567211335702) (lf 6375989323) (lf 6375989323)) (node (lf 17114783959) (lf 7453205263087864905748) (lf 17114783959) (lf 17114783959)) (lf 112155286781959))) (node (node (node (lf 80999653353768227677749252) (lf 12214288438) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 135802102669463) (lf 1144039658134208570) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224362949183415074970) (lf 1130525563669954602) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3211543) (lf 7674593220167616217120) (lf 3211543) (lf 3211543))) (node (node (lf 1252047979033059334) (lf 7527046286976412385308) (lf 1252047979033059334) (lf 1252047979033059334)) (node (lf 9445602264933595545760) (lf 1117009263874359380) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 57731139264549) (lf 5460866824533992112136) (lf 57731139264549) (lf 57731139264549)) (node (lf 3547567) (lf 7453277332776530870314) (lf 3547567) (lf 3547567))) (node (node (lf 15101075617) (lf 7822284272944942678060) (lf 15101075617) (lf 15101075617)) (node (lf 14027382921) (lf 1130525561388253192) (lf 14027382921) (lf 14027382921)) (node (lf 17248690353) (lf 8191020978444014092300) (lf 17248690353) (lf 17248690353)) (lf 3219847)) (node (node (lf 103915728511147) (lf 1116992771199549494) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728595) (lf 1103492969715548186) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 7453376399873705295892) (lf 2056381) (lf 2056381)) (lf 105560230330379)))) (node (node (node (node (lf 548883) (lf 123152416636939) (lf 548883) (lf 548883)) (node (lf 11215908654132681342992) (lf 8043744286519220420662) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 186922681532436) (lf 1103503965234642976) (lf 186922681532436) (lf 186922681532436)) (node (lf 17249067233) (lf 7453277321781414592534) (lf 17249067233) (lf 17249067233))) (node (node (lf 5435957261) (lf 119859653066816) (lf 5435957261) (lf 5435957261)) (node (lf 32439015923739) (lf 8412679173491640680512) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364451407) (lf 138001998348358) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178789) (lf 909815092638990368) (lf 3178789) (lf 3178789))) (node (node (lf 1286173) (lf 1144000075715264540) (lf 1286173) (lf 1286173)) (node (lf 8338874188302428700867) (lf 9150612001129799385178) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 131407143526599) (lf 693629116385280008) (lf 131407143526599) (lf 131407143526599)) (node (lf 3490133) (lf 8781541988576371720240) (lf 3490133) (lf 3490133))) (node (node (lf 56628540203047) (lf 8265105209906579554348) (lf 56628540203047) (lf 56628540203047)) (node (lf 13691871426) (lf 1130514566540247052) (lf 13691871426) (lf 13691871426)) (node (lf 2023603) (lf 828753600296828940) (lf 2023603) (lf 2023603)) (lf 17046683659))) (node (node (node (lf 2483134469) (lf 126454307012636) (lf 2483134469) (lf 2483134469)) (node (lf 12148170915) (lf 1144014369366818870) (lf 12148170915) (lf 12148170915)) (node (lf 16577650887) (lf 138003608223780) (lf 16577650887) (lf 16577650887)) (node (lf 3326211) (lf 8781559988681230073878) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (node (lf 35738356211759) (lf 9371981922920320254016) (lf 35738356211759) (lf 35738356211759)) (node (lf 1144037465621479638) (lf 1103503967247908926) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244337) (lf 936857579513495588) (lf 3244337) (lf 3244337))) (node (node (lf 103914654638221) (lf 8265123215508996046876) (lf 103914654638221) (lf 103914654638221)) (node (lf 13758931077) (lf 1144050653250650218) (lf 13758931077) (lf 13758931077)) (node (lf 7449960547) (lf 7453250292487068925960) (lf 7449960547) (lf 7449960547)) (node (lf 3514795) (lf 111063023288394) (lf 3514795) (lf 3514795))) (node (node (lf 12349390984) (lf 819754095341912116) (lf 12349390984) (lf 12349390984)) (node (lf 114912724033677) (lf 1130534358286712852) (lf 114912724033677) (lf 114912724033677)) (node (lf 8121147447) (lf 8191264172823892541452) (lf 8121147447) (lf 8121147447)) (lf 1144008871808172043))) (node (node (node (lf 1188959098322862084) (lf 100067638165556) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1499191) (lf 1008923970718318650) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 137999850209318) (lf 1794139) (lf 1794139)) (node (lf 3293453) (lf 7453376403172240179226) (lf 3293453) (lf 3293453))) (node (node (lf 117108525670533) (lf 136354475212896) (lf 117108525670533) (lf 117108525670533)) (node (lf 1441187619047604256) (lf 9150611993433217990732) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7181492323) (lf 1130534361642156102) (lf 7181492323) (lf 7181492323)) (node (lf 3473723) (lf 999900283486847014) (lf 3473723) (lf 3473723))) (node (node (lf 1826967) (lf 7527091331768779194412) (lf 1826967) (lf 1826967)) (node (lf 12027736550504384708614) (lf 134702523547656) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 61030076833871) (lf 5682263784414951669772) (lf 61030076833871) (lf 61030076833871)) (node (lf 3359091) (lf 8781560015069509140550) (lf 3359091) (lf 3359091))) (node (node (lf 1409195) (lf 1026919678201331764) (lf 1409195) (lf 1409195)) (node (lf 7449862223) (lf 134700241584150) (lf 7449862223) (lf 7449862223)) (node (lf 16577650871) (lf 828753600833699860) (lf 16577650871) (lf 16577650871)) (lf 125351036928011))) (node (node (node (lf 112710479093893) (lf 123157516910646) (lf 112710479093893) (lf 112710479093893)) (node (lf 9076653869361651925142) (lf 136347495776314) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832853149) (lf 1103486374122078256) (lf 14832853149) (lf 14832853149)) (node (lf 3326231) (lf 7453277327278972731424) (lf 3326231) (lf 3326231))) (node (node (lf 14429905047) (lf 774704904928591900) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 981902373625217110) (lf 1597507) (lf 1597507)) (node (lf 7047258149) (lf 5682263782215928414216) (lf 7047258149) (lf 7047258149)) (node (lf 3342661) (lf 101166479114282) (lf 3342661) (lf 3342661))) (node (node (lf 2885984291) (lf 864785693569187884) (lf 2885984291) (lf 2885984291)) (node (lf 1613961) (lf 1130484879725854732) (lf 1613961) (lf 1613961)) (node (lf 140753461969072) (lf 7305586270103599759372) (lf 140753461969072) (lf 140753461969072)) (lf 3408255)) (node (node (lf 96768634470540) (lf 7896071254737473241142) (lf 96768634470540) (lf 96768634470540)) (node (lf 6107619411) (lf 134700510019610) (lf 6107619411) (lf 6107619411)) (node (lf 2007229) (lf 7674755343157132083220) (lf 2007229) (lf 2007229)) (lf 981896874993221643)))) (node (node (node (node (lf 1335429) (lf 1144039658134208523) (lf 1335429) (lf 1335429)) (node (lf 1369129474381414416) (lf 8486484158687564480566) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14295802005) (lf 1130534359092019232) (lf 14295802005) (lf 14295802005)) (node (lf 17249018049) (lf 936849887629803542) (lf 17249018049) (lf 17249018049))) (node (node (lf 3288604689) (lf 12885770304) (lf 3288604689) (lf 3288604689)) (node (lf 1414162721943142426) (lf 981890278997311552) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 12913288357932668993614) (lf 134705074077790) (lf 12913288357932668993614) (lf 12913288357932668993614)) (node (lf 3211559) (lf 909818389160312868) (lf 3211559) (lf 3211559))) (node (node (lf 18143888187405) (lf 8265006121918684200988) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953868503918561476612) (lf 1144034160576118874) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 131407143297191) (lf 7453205256490795139080) (lf 131407143297191) (lf 131407143297191)) (node (lf 3359067) (lf 909831590682116158) (lf 3359067) (lf 3359067))) (node (node (lf 10847144912193109417990) (lf 8412697176895033917484) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1679437) (lf 1130485979774369812) (lf 1679437) (lf 1679437)) (node (lf 1859795) (lf 7453250294686092181516) (lf 1859795) (lf 1859795)) (lf 954848888546885643))) (node (node (node (lf 4630814725) (lf 98967589650476) (lf 4630814725) (lf 4630814725)) (node (lf 819754100241744018) (lf 963875879145439290) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 9076798001593970114710) (lf 1130500274633703462) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3547567) (lf 828750302701420570) (lf 3547567) (lf 3547567))) (node (node (lf 7748434236364146507923) (lf 139652204838996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823216705583) (lf 8265096220299510841420) (lf 69823216705583) (lf 69823216705583)) (node (lf 193520556818464) (lf 1130534361105285182) (lf 193520556818464) (lf 193520556818464)) (node (lf 3391797) (lf 111057654333476) (lf 3391797) (lf 3391797))) (node (node (lf 8117414157133615939732) (lf 9371954881531346681884) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 125908377247941) (lf 1130485978969063432) (lf 125908377247941) (lf 125908377247941)) (node (lf 7181459499) (lf 909828288926007304) (lf 7181459499) (lf 7181459499)) (node (lf 3211625) (lf 7453367415764194721854) (lf 3211625) (lf 3211625))) (node (node (lf 32438747504683) (lf 8412580087702768582708) (lf 32438747504683) (lf 32438747504683)) (node (lf 990906280989769868) (lf 1130494776001740822) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 7986798679) (lf 693635708891643924) (lf 7986798679) (lf 7986798679)) (lf 981883680853491723))) (node (node (node (lf 145136608681990) (lf 116560312827956) (lf 145136608681990) (lf 145136608681990)) (node (lf 65424633159703) (lf 1035947767908483130) (lf 65424633159703) (lf 65424633159703)) (node (lf 1558297154224275482) (lf 134702523826218) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3244303) (lf 8191264180520473935898) (lf 3244303) (lf 3244303))) (node (node (lf 954848892909928580) (lf 136354743648356) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 106115691389105) (lf 1144026463994724428) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181459491) (lf 1130525565817438282) (lf 7181459491) (lf 7181459491)) (node (lf 3244351) (lf 7674728331454972461094) (lf 3244351) (lf 3244351))) (node (node (lf 53330676293661) (lf 819749697295401004) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777987) (lf 1103489669972656136) (lf 15503777987) (lf 15503777987)) (node (lf 69826438291503) (lf 6272559594774731063308) (lf 69826438291503) (lf 69826438291503)) (node (lf 3252619) (lf 1071965570348154950) (lf 3252619) (lf 3252619))) (node (node (lf 26941055131685) (lf 918834384642457654) (lf 26941055131685) (lf 26941055131685)) (node (lf 1513254010252525584) (lf 137999044345882) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 25233924214) (lf 7453277320681902964756) (lf 25233924214) (lf 25233924214)) (lf 139646432919563))) (node (node (node (lf 112161729912964) (lf 136351656640566) (lf 112161729912964) (lf 112161729912964)) (node (lf 106115288719541) (lf 8043699256020504772672) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832804045) (lf 1103490772168654896) (lf 14832804045) (lf 14832804045)) (node (lf 3277083) (lf 101165808025632) (lf 3277083) (lf 3277083))) (node (node (lf 50029725442067) (lf 9371756723147742019612) (lf 50029725442067) (lf 50029725442067)) (node (lf 6644359235) (lf 9150593984532266614870) (lf 6644359235) (lf 6644359235)) (node (lf 16376439010) (lf 6272559592575707807752) (lf 16376439010) (lf 16376439010)) (node (lf 3260743) (lf 7674737340853250474026) (lf 3260743) (lf 3260743))) (node (node (lf 12013854883) (lf 8265060173910305767468) (lf 12013854883) (lf 12013854883)) (node (lf 50033081294923) (lf 134699569938444) (lf 50033081294923) (lf 50033081294923)) (node (lf 974899) (lf 6272586616372495335436) (lf 974899) (lf 974899)) (lf 10469212171)) (node (node (lf 3288719403) (lf 8486367065097252634678) (lf 3288719403) (lf 3288719403)) (node (lf 14295916739) (lf 1130496975696117792) (lf 14295916739) (lf 14295916739)) (node (lf 69826438225983) (lf 7453178242589612261398) (lf 69826438225983) (lf 69826438225983)) (lf 1026937269984591883))))) (node (node (node (node (node (lf 286725) (lf 117654858416139) (lf 286725) (lf 286725)) (node (lf 4228243499) (lf 9150503894947532996662) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 1130507970812559392) (lf 14698569875) (lf 14698569875)) (node (lf 141304358887615) (lf 936831191234150422) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 385035) (lf 15301640250) (lf 385035) (lf 385035)) (node (lf 16711622839) (lf 9150503900445091135552) (lf 16711622839) (lf 16711622839)) (node (lf 53332690034767) (lf 1130525564072607792) (lf 53332690034767) (lf 53332690034767)) (node (lf 3473693) (lf 7453367399271520305184) (lf 3473693) (lf 3473693))) (node (node (lf 10404369013426366930954) (lf 8264961085922410414108) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 14161584323) (lf 1035945569153761366) (lf 14161584323) (lf 14161584323)) (node (lf 61029942616135) (lf 666607518621007880) (lf 61029942616135) (lf 61029942616135)) (node (lf 3178833) (lf 936842187961401386) (lf 3178833) (lf 3178833))) (node (node (lf 55528894275619) (lf 9371864818334892130348) (lf 55528894275619) (lf 55528894275619)) (node (lf 58829979607107) (lf 1103478675124649996) (lf 58829979607107) (lf 58829979607107)) (node (lf 2056437) (lf 720652908609404940) (lf 2056437) (lf 2056437)) (lf 14630469643))) (node (node (node (lf 106663500726404) (lf 100066027552796) (lf 106663500726404) (lf 106663500726404)) (node (lf 1466419) (lf 1008906379203444790) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 138000520839204) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195139) (lf 7453376400973216923670) (lf 3195139) (lf 3195139))) (node (node (lf 1812111379) (lf 125358016593996) (lf 1812111379) (lf 1812111379)) (node (lf 12685058205) (lf 1008911876761583680) (lf 12685058205) (lf 12685058205)) (node (lf 140202833862871) (lf 1103489673596534846) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162411) (lf 909823886718533668) (lf 3162411) (lf 3162411))) (node (node (lf 88521223397525) (lf 918820093004709916) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295802051) (lf 1117015860944126048) (lf 14295802051) (lf 14295802051)) (node (lf 1108016365720617126) (lf 936823494652755976) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3162463) (lf 936856486981271620) (lf 3162463) (lf 3162463))) (node (node (lf 126456052375714) (lf 9150611975841031946284) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436448837) (lf 1130500273425743892) (lf 5436448837) (lf 5436448837)) (node (lf 2007269) (lf 909828289194442764) (lf 2007269) (lf 2007269)) (lf 1008892084880637963))) (node (node (node (lf 13221601413) (lf 116559775957036) (lf 13221601413) (lf 13221601413)) (node (lf 169328347742228) (lf 1116998268757737530) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950551) (lf 1130511269750145062) (lf 16711950551) (lf 16711950551)) (node (lf 3260681) (lf 828753601236353050) (lf 3260681) (lf 3260681))) (node (node (lf 10182836931262867980292) (lf 139652339056726) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12953575607) (lf 981896876067078220) (lf 12953575607) (lf 12953575607)) (node (lf 15101206689) (lf 1103492972668338246) (lf 15101206689) (lf 15101206689)) (node (lf 3408183) (lf 828759099599880230) (lf 3408183) (lf 3408183))) (node (node (lf 1319063) (lf 1116978477548781596) (lf 1319063) (lf 1319063)) (node (lf 1630279) (lf 134699301502984) (lf 1630279) (lf 1630279)) (node (lf 876621) (lf 7674737322161552801800) (lf 876621) (lf 876621)) (node (lf 3441003) (lf 7674755366246876266558) (lf 3441003) (lf 3441003))) (node (node (lf 90067113590792198824411146) (lf 918833287144243252) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6376005711) (lf 1130511268676403222) (lf 6376005711) (lf 6376005711)) (node (lf 16712130775) (lf 828750302298767380) (lf 16712130775) (lf 16712130775)) (lf 864791188308672523))) (node (node (node (lf 614411) (lf 12080463924) (lf 614411) (lf 614411)) (node (lf 105015777091751) (lf 1144037459110920250) (lf 105015777091751) (lf 105015777091751)) (node (lf 9224371956933029675210) (lf 1130512369530224682) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3195157) (lf 828753601639006240) (lf 3195157) (lf 3195157))) (node (node (lf 47832446984211) (lf 16643981418) (lf 47832446984211) (lf 47832446984211)) (node (lf 141300197630113) (lf 8412724220483030745172) (lf 141300197630113) (lf 141300197630113)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (node (lf 3440961) (lf 8191264187117543702566) (lf 3440961) (lf 3440961))) (node (node (lf 1297089473536073744) (lf 94565114003500) (lf 1297089473536073744) (lf 1297089473536073744)) (node (lf 1630405) (lf 1130514566271811592) (lf 1630405) (lf 1630405)) (node (lf 17248936145) (lf 7305577262904345001996) (lf 17248936145) (lf 17248936145)) (lf 3506553)) (node (node (lf 3020251149) (lf 1026920777309962294) (lf 3020251149) (lf 3020251149)) (node (lf 1712333) (lf 1130507970409906202) (lf 1712333) (lf 1712333)) (node (lf 2056411) (lf 999900282278887444) (lf 2056411) (lf 2056411)) (lf 1008911876090232843)))) (node (node (node (node (lf 286731) (lf 119853881704459) (lf 286731) (lf 286731)) (node (lf 7449600047) (lf 954863183674900534) (lf 7449600047) (lf 7449600047)) (node (lf 186922681647124) (lf 1103492970118201376) (lf 186922681647124) (lf 186922681647124)) (node (lf 9445881521099733975230) (lf 7453250300183650320406) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1140957193) (lf 17046683706) (lf 1140957193) (lf 1140957193)) (node (lf 1116998273120780468) (lf 954868681233039424) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 69825498701903) (lf 134702926594110) (lf 69825498701903) (lf 69825498701903)) (node (lf 3211553) (lf 8781541979780278698016) (lf 3211553) (lf 3211553))) (node (node (lf 120407060603027) (lf 918820090991296540) (lf 120407060603027) (lf 120407060603027)) (node (lf 15235342531) (lf 1008926170412744794) (lf 15235342531) (lf 15235342531)) (node (lf 56631493189671) (lf 6125012661583527231496) (lf 56631493189671) (lf 56631493189671)) (node (lf 3375445) (lf 7674728336952530599984) (lf 3375445) (lf 3375445))) (node (node (lf 10773348927598900822020) (lf 9150539918246993887276) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 99740291233317385788735498) (lf 1130511268005314572) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056439) (lf 7453205258689818394636) (lf 2056439) (lf 2056439)) (lf 15435874315))) (node (node (node (lf 2483101701) (lf 117658213859356) (lf 2483101701) (lf 2483101701)) (node (lf 3959873587) (lf 1035927976967716918) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 134703328296996) (lf 14430134423) (lf 14430134423)) (node (lf 3285391) (lf 7674755344256643710998) (lf 3285391) (lf 3285391))) (node (node (lf 10134659219) (lf 117661971955796) (lf 10134659219) (lf 10134659219)) (node (lf 35738356244535) (lf 9150611986836148224064) (lf 35738356244535) (lf 35738356244535)) (node (lf 14967070935) (lf 1103492972131467326) (lf 14967070935) (lf 14967070935)) (node (lf 3309867) (lf 909831583300042788) (lf 3309867) (lf 3309867))) (node (node (lf 88521223348365) (lf 8412670146501176623132) (lf 88521223348365) (lf 88521223348365)) (node (lf 125908377182403) (lf 1144039658134257764) (lf 125908377182403) (lf 125908377182403)) (node (lf 1621361843598311524) (lf 7453232278088559411208) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3375457) (lf 1071965575314260038) (lf 3375457) (lf 3375457))) (node (node (lf 12416589961) (lf 1144008871808679980) (lf 12416589961) (lf 12416589961)) (node (lf 114912724082885) (lf 1130512368053829652) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 7453376395475658784780) (lf 8523817079) (lf 8523817079)) (lf 1144000075715018763))) (node (node (node (lf 319495) (lf 126455380754476) (lf 319495) (lf 319495)) (node (lf 1098979476296319124) (lf 112157300195386) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2040021) (lf 1130517866820010022) (lf 2040021) (lf 2040021)) (node (lf 3195149) (lf 909828290133966874) (lf 3195149) (lf 3195149))) (node (node (lf 117108525670547) (lf 139652607492186) (lf 117108525670547) (lf 117108525670547)) (node (lf 139650863194294) (lf 1008918473831350348) (lf 139650863194294) (lf 139650863194294)) (node (lf 6913040483) (lf 1130525565549002822) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 891813892429758502) (lf 3359035) (lf 3359035))) (node (node (lf 1564827) (lf 9150395803058917769260) (lf 1564827) (lf 1564827)) (node (lf 56630687948871) (lf 1130496974085505032) (lf 56630687948871) (lf 56630687948871)) (node (lf 630829) (lf 8781559980984648679432) (lf 630829) (lf 630829)) (node (lf 3285391) (lf 7674755369545411149892) (lf 3285391) (lf 3285391))) (node (node (lf 90068884532267569981440010) (lf 9150566944242804670516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449731147) (lf 1103496267982045206) (lf 7449731147) (lf 7449731147)) (node (lf 17114783927) (lf 7674566191972782178324) (lf 17114783927) (lf 17114783927)) (lf 112155286781963))) (node (node (node (lf 81000833945388945089052676) (lf 105565330604086) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 100617327796375) (lf 126450951569466) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305051) (lf 138000118644778) (lf 15101305051) (lf 15101305051)) (node (lf 3227927) (lf 7305676353091263610912) (lf 3227927) (lf 3227927))) (node (node (lf 10256777044238822162438) (lf 7895981168451274506268) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 9445602264933595480224) (lf 1144030862041235540) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 6778806309) (lf 5682227753418909384712) (lf 6778806309) (lf 6778806309)) (node (lf 3178821) (lf 855785095679164458) (lf 3178821) (lf 3178821))) (node (node (lf 123158188531868) (lf 7896071249239915102252) (lf 123158188531868) (lf 123158188531868)) (node (lf 1630345) (lf 134699302060040) (lf 1630345) (lf 1630345)) (node (lf 17181819088) (lf 666609717644263436) (lf 17181819088) (lf 17181819088)) (lf 3416479)) (node (node (lf 97318390292621) (lf 1144014369366425654) (lf 97318390292621) (lf 97318390292621)) (node (lf 5839167571) (lf 1130514567479771162) (lf 5839167571) (lf 5839167571)) (node (lf 2105589) (lf 7674737328758622568468) (lf 2105589) (lf 2105589)) (lf 1116998268757737483)))) (node (node (node (node (lf 548899) (lf 1117015860944044043) (lf 548899) (lf 548899)) (node (lf 1369121227842879504) (lf 8265105215404137693238) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 14295916693) (lf 1130525562998865952) (lf 14295916693) (lf 14295916693)) (node (lf 17249067201) (lf 7674638250666331865110) (lf 17249067201) (lf 17249067201))) (node (node (lf 2214731785) (lf 123158187999296) (lf 2214731785) (lf 2214731785)) (node (lf 1414164371814629418) (lf 963875880487796800) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364418639) (lf 138002266783818) (lf 69825364418639) (lf 69825364418639)) (node (lf 3195173) (lf 936836690403262496) (lf 3195173) (lf 3195173))) (node (node (lf 18143888236565) (lf 7527136358968959959068) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 9371972930014716657754) (lf 1613893) (lf 1613893)) (node (lf 131407143526567) (lf 720650709586149384) (lf 131407143526567) (lf 131407143526567)) (node (lf 3539285) (lf 7674755358550294872112) (lf 3539285) (lf 3539285))) (node (node (lf 10846928735012479320070) (lf 8486466138791496826924) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 14631403723) (lf 1130517865075179532) (lf 14631403723) (lf 14631403723)) (node (lf 2056419) (lf 7453232280287582666764) (lf 2056419) (lf 2056419)) (lf 810733698323546123))) (node (node (node (lf 4630618117) (lf 10469851164) (lf 4630618117) (lf 4630618117)) (node (lf 12148170899) (lf 9372062982216054931510) (lf 12148170899) (lf 12148170899)) (node (lf 14430036119) (lf 16442523684) (lf 14430036119) (lf 14430036119)) (node (lf 3350935) (lf 936831192845123606) (lf 3350935) (lf 3350935))) (node (node (lf 10403111059) (lf 126458065109076) (lf 10403111059) (lf 10403111059)) (node (lf 69823350956087) (lf 1116998268758081600) (lf 69823350956087) (lf 69823350956087)) (node (lf 1843297) (lf 1130525565012131902) (lf 1843297) (lf 1843297)) (node (lf 3260721) (lf 1071965570347876388) (lf 3260721) (lf 3260721))) (node (node (lf 121506840682637) (lf 9371927859933582409756) (lf 121506840682637) (lf 121506840682637)) (node (lf 15369674949) (lf 1103458883646619656) (lf 15369674949) (lf 15369674949)) (node (lf 7449960523) (lf 7674611221371986198536) (lf 7449960523) (lf 7449960523)) (node (lf 3539297) (lf 1071967774337515594) (lf 3539297) (lf 3539297))) (node (node (lf 101166882275464) (lf 1116991671687921716) (lf 101166882275464) (lf 101166882275464)) (node (lf 121510062301325) (lf 1130488178931875862) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523800679) (lf 828744804740546580) (lf 8523800679) (lf 8523800679)) (lf 98959939239947))) (node (node (node (lf 1188959098322862084) (lf 12080070708) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 30239992635415) (lf 1144031961552699450) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909905947) (lf 1130534359494672422) (lf 52232909905947) (lf 52232909905947)) (node (lf 3326221) (lf 7674737332057157451802) (lf 3326221) (lf 3326221))) (node (node (lf 117110136348821) (lf 139653010145376) (lf 117110136348821) (lf 117110136348821)) (node (lf 175926223028272) (lf 9371972922318135263308) (lf 175926223028272) (lf 175926223028272)) (node (lf 6913024067) (lf 1103496271471706186) (lf 6913024067) (lf 6913024067)) (node (lf 3506491) (lf 101166210678822) (lf 3506491) (lf 3506491))) (node (node (lf 1827007) (lf 7822239236948668891180) (lf 1827007) (lf 1827007)) (node (lf 12027736550504854511622) (lf 138001058430984) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 69826438324303) (lf 5903624713299868942348) (lf 69826438324303) (lf 69826438324303)) (node (lf 3391859) (lf 936857581124190278) (lf 3391859) (lf 3391859))) (node (node (lf 11544125602) (lf 1144013269855191092) (lf 11544125602) (lf 11544125602)) (node (lf 1712209) (lf 137998776467478) (lf 1712209) (lf 1712209)) (node (lf 2039929) (lf 7453232284685629177876) (lf 2039929) (lf 2039929)) (lf 7114014727))) (node (node (node (lf 112711552966797) (lf 125356540198966) (lf 112711552966797) (lf 112711552966797)) (node (lf 9076626847213796245654) (lf 139646433312826) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101305045) (lf 1130507971886301232) (lf 15101305045) (lf 15101305045)) (node (lf 3162395) (lf 855785095008075808) (lf 3162395) (lf 3162395))) (node (node (lf 117659959222418) (lf 7084360458003596869660) (lf 117659959222418) (lf 117659959222418)) (node (lf 4765294659) (lf 9150566962934502342742) (lf 4765294659) (lf 4765294659)) (node (lf 57731139018789) (lf 5903624711100845686792) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162439) (lf 7453340383171314171946) (lf 3162439) (lf 3162439))) (node (node (lf 6644080675) (lf 9371810775139363586092) (lf 6644080675) (lf 6644080675)) (node (lf 1712265) (lf 1130485979237498892) (lf 1712265) (lf 1712265)) (node (lf 17181573296) (lf 7453160222693544607756) (lf 17181573296) (lf 17181573296)) (lf 3441023)) (node (node (lf 846773498580123788) (lf 8043645207327418089526) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5839151171) (lf 1130534358689366042) (lf 5839151171) (lf 5839151171)) (node (lf 1810621) (lf 8191264177221939052564) (lf 1810621) (lf 1810621)) (lf 1117004865827602443)))) (node (node (node (node (lf 1597573) (lf 136347495776267) (lf 1597573) (lf 1597573)) (node (lf 12953460909) (lf 981884781439172662) (lf 12953460909) (lf 12953460909)) (node (lf 9003002017000365523092) (lf 137999849668644) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2105569) (lf 101165136936982) (lf 2105569) (lf 2105569))) (node (node (lf 5436088337) (lf 139650862661696) (lf 5436088337) (lf 5436088337)) (node (lf 12953559221) (lf 9150566950839874437184) (lf 12953559221) (lf 12953559221)) (node (lf 12913288357382577635406) (lf 138003608961118) (lf 12913288357382577635406) (lf 12913288357382577635406)) (node (lf 3227943) (lf 936839987327189028) (lf 3227943) (lf 3227943))) (node (node (lf 1279039888305635348) (lf 8412580074508629049372) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 11953940561512599404548) (lf 9372063002007264231514) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1108016365720846534) (lf 720650714149552136) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3391835) (lf 936853188446388286) (lf 3391835) (lf 3391835))) (node (node (lf 88859811120685952352403462) (lf 981879283881033772) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 44535388921925) (lf 1130488178797658132) (lf 44535388921925) (lf 44535388921925)) (node (lf 1859763) (lf 8191120057635816423436) (lf 1859763) (lf 1859763)) (lf 963856087935844363))) (node (node (node (lf 9463472261) (lf 100067101294636) (lf 9463472261) (lf 9463472261)) (node (lf 1482805) (lf 981890277923356730) (lf 1482805) (lf 1482805)) (node (lf 15101255893) (lf 134702523793446) (lf 15101255893) (lf 15101255893)) (node (lf 3383707) (lf 7305631313796454940698) (lf 3383707) (lf 3383707))) (node (node (lf 1220629) (lf 119861129461846) (lf 1220629) (lf 1220629)) (node (lf 69823216672815) (lf 954875278302806092) (lf 69823216672815) (lf 69823216672815)) (node (lf 1585320401457250336) (lf 1103490773510832196) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3424565) (lf 1071967769371164708) (lf 3424565) (lf 3424565))) (node (node (lf 8117414157133615939724) (lf 1026906484061798428) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 117111747289221) (lf 1103466580228128776) (lf 117111747289221) (lf 117111747289221)) (node (lf 7181262891) (lf 101164197412872) (lf 7181262891) (lf 7181262891)) (node (lf 3228009) (lf 7674728344649111994430) (lf 3228009) (lf 3228009))) (node (node (lf 58827026571307) (lf 864790091615698996) (lf 58827026571307) (lf 58827026571307)) (node (lf 990904631520952460) (lf 1130496975025029142) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 7305604288900155785236) (lf 7986798647) (lf 7986798647)) (lf 1026919677798285323))) (node (node (node (lf 1122437) (lf 119858847760436) (lf 1122437) (lf 1122437)) (node (lf 11437512784544503578662) (lf 119853881704506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224209946) (lf 138001058709546) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3260687) (lf 909811794104107034) (lf 3260687) (lf 3260687))) (node (node (lf 954862087519248530) (lf 139653278580836) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 106115557171377) (lf 9372062994310682837068) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023779) (lf 1130534361910591562) (lf 15504023779) (lf 15504023779)) (node (lf 3277119) (lf 7453376409769309945894) (lf 3277119) (lf 3277119))) (node (node (lf 53330676293649) (lf 9150404810258172526636) (lf 53330676293649) (lf 53330676293649)) (node (lf 15503909063) (lf 1130511267736879112) (lf 15503909063) (lf 15503909063)) (node (lf 13503516619794991923246) (lf 6493920523659648335884) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3375481) (lf 8191291228506517274698) (lf 3375481) (lf 3375481))) (node (node (lf 26941055131661) (lf 954863182198292534) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396644407632502292496) (lf 1130494776270176282) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 25233924200) (lf 855785094202769428) (lf 25233924200) (lf 25233924200)) (lf 954868679756480523))) (node (node (node (lf 112161730035853) (lf 139650191573046) (lf 112161730035853) (lf 112161730035853)) (node (lf 12416639157) (lf 8265060184905422045248) (lf 12416639157) (lf 12416639157)) (node (lf 14832803997) (lf 1130512369932877872) (lf 14832803997) (lf 14832803997)) (node (lf 3293467) (lf 7231979448788838760480) (lf 3293467) (lf 3293467))) (node (node (lf 50031738724379) (lf 819740897981153308) (lf 50031738724379) (lf 50031738724379)) (node (lf 5570650179) (lf 9371954913417183887446) (lf 5570650179) (lf 5570650179)) (node (lf 134155788370116) (lf 828743704423596040) (lf 134155788370116) (lf 134155788370116)) (node (lf 3293511) (lf 7674755355251759988778) (lf 3293511) (lf 3293511))) (node (node (lf 15235080355) (lf 8412634126500250615852) (lf 15235080355) (lf 15235080355)) (node (lf 58829174317131) (lf 137998104821772) (lf 58829174317131) (lf 58829174317131)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059)) (lf 11543085067)) (node (node (lf 3288719399) (lf 864791191127326774) (lf 3288719399) (lf 3288719399)) (node (lf 14295916691) (lf 1103478676466827296) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884563640414) (lf 7453205264187376533526) (lf 1720444884563640414) (lf 1720444884563640414)) (lf 116555346771979))))) (node (node (node (node (node (lf 548869) (lf 1144031961552699403) (lf 548869) (lf 548869)) (node (lf 7449468971) (lf 9371864823832450269238) (lf 7449468971) (lf 7449468971)) (node (lf 8043744303020015894674) (lf 1130511269347491872) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 140203773386943) (lf 828753600967917590) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 647179) (lf 15435874362) (lf 647179) (lf 647179)) (node (lf 12953526453) (lf 8043735284817523802176) (lf 12953526453) (lf 12953526453)) (node (lf 69825498701915) (lf 134701986414640) (lf 69825498701915) (lf 69825498701915)) (node (lf 3490077) (lf 7674728328156437577760) (lf 3490077) (lf 3490077))) (node (node (lf 10404369013426299748362) (lf 8486322014807327686684) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 15235326147) (lf 9372062999808240975958) (lf 15235326147) (lf 15235326147)) (node (lf 61029942616103) (lf 7305586267904576503816) (lf 61029942616103) (lf 61029942616103)) (node (lf 3211601) (lf 891813893100847152) (lf 3211601) (lf 3211601))) (node (node (lf 55528894341157) (lf 7896161321232462676012) (lf 55528894341157) (lf 55528894341157)) (node (lf 99739700883462732043010058) (lf 1130500272888872972) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007267) (lf 828750301761896460) (lf 2007267) (lf 2007267)) (lf 15033171979))) (node (node (node (lf 1089541) (lf 10469457948) (lf 1089541) (lf 1089541)) (node (lf 3691421747) (lf 9150593966940080570422) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 16443179044) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3219847) (lf 7674737329858134196246) (lf 3219847) (lf 3219847))) (node (node (lf 5570207763) (lf 13691076684) (lf 5570207763) (lf 5570207763)) (node (lf 12684992669) (lf 9150593972437638709312) (lf 12684992669) (lf 12684992669)) (node (lf 15101321431) (lf 1130511271360757822) (lf 15101321431) (lf 15101321431)) (node (lf 3195179) (lf 108863999754276) (lf 3195179) (lf 3195179))) (node (node (lf 88521223397517) (lf 9371864809538799108124) (lf 88521223397517) (lf 88521223397517)) (node (lf 15369543875) (lf 1144037459111002208) (lf 15369543875) (lf 15369543875)) (node (lf 9076870067985174806694) (lf 74773770305544) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3277151) (lf 909835988728627270) (lf 3277151) (lf 3277151))) (node (node (lf 12416589991) (lf 9371972904725949218860) (lf 12416589991) (lf 12416589991)) (node (lf 44535388872717) (lf 134702523645972) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007253) (lf 101164465848332) (lf 2007253) (lf 2007253)) (lf 1026906483658555403))) (node (node (node (lf 13221666949) (lf 117659287601196) (lf 13221666949) (lf 13221666949)) (node (lf 101716973740181) (lf 1144019866924613690) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040023) (lf 1130512369261789222) (lf 2040023) (lf 2040023)) (node (lf 3293449) (lf 7453232287984164061210) (lf 3293449) (lf 3293449))) (node (node (lf 10182981046450943836164) (lf 123159932829786) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 140200686117047) (lf 9371927886321861476428) (lf 140200686117047) (lf 140200686117047)) (node (lf 141302345375905) (lf 1130514570432561222) (lf 141302345375905) (lf 141302345375905)) (node (lf 3424567) (lf 7453277330577507614758) (lf 3424567) (lf 3424567))) (node (node (lf 1564833) (lf 7527082324569524437036) (lf 1564833) (lf 1564833)) (node (lf 47834057990211) (lf 137997836386312) (lf 47834057990211) (lf 47834057990211)) (node (lf 876589) (lf 7674755336560062316552) (lf 876589) (lf 876589)) (node (lf 3457387) (lf 909831585313407038) (lf 3457387) (lf 3457387))) (node (node (lf 90068884478223274941366282) (lf 9150539922645040398388) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 7449747535) (lf 1130512368188047382) (lf 7449747535) (lf 7449747535)) (node (lf 16712130743) (lf 7010483405318030360596) (lf 16712130743) (lf 16712130743)) (lf 1026920777309929483))) (node (node (node (lf 1155085) (lf 136351522422836) (lf 1155085) (lf 1155085)) (node (lf 105015777091735) (lf 125351439925306) (lf 105015777091735) (lf 105015777091735)) (node (lf 9224371956933029675162) (lf 1130514568553513002) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227925) (lf 7010510433512864399392) (lf 3227925) (lf 3227925))) (node (node (lf 1252030384766599174) (lf 17046683754) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 7121298999747529801888) (lf 9371954912317672259668) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1035953273856082082) (lf 134706147213416) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3506497) (lf 8781559997477323096102) (lf 3506497) (lf 3506497))) (node (node (lf 12953329821) (lf 1144008871808286764) (lf 12953329821) (lf 12953329821)) (node (lf 13356277897) (lf 1130517864806744072) (lf 13356277897) (lf 13356277897)) (node (lf 17248936113) (lf 7453151215494289850380) (lf 17248936113) (lf 17248936113)) (lf 3539321)) (node (node (lf 26941055082509) (lf 1035927976698921014) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206733) (lf 1130511268944838682) (lf 15101206733) (lf 15101206733)) (node (lf 2105595) (lf 101165002719252) (lf 2105595) (lf 2105595)) (lf 1026926274868150283)))) (node (node (node (node (lf 548875) (lf 1144034160575987723) (lf 548875) (lf 548875)) (node (lf 1450033) (lf 9150539923744552026166) (lf 1450033) (lf 1450033)) (node (lf 1531270608053633044) (lf 1130514567882424352) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 17249067257) (lf 7674611229068567592982) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214731789) (lf 116561118134336) (lf 2214731789) (lf 2214731789)) (node (lf 34638576115755) (lf 9150539929242110165056) (lf 34638576115755) (lf 34638576115755)) (node (lf 52232909938767) (lf 138001461477438) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244321) (lf 7674755349754201849888) (lf 3244321) (lf 3244321))) (node (node (lf 14698111123) (lf 981870486714007580) (lf 14698111123) (lf 14698111123)) (node (lf 14161633475) (lf 9150593986731289870426) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 7453178234893030866952) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 7453376415266868084784) (lf 3391829) (lf 3391829))) (node (node (lf 1368103) (lf 9371900847131911159852) (lf 1368103) (lf 1368103)) (node (lf 120410282221763) (lf 1103490769752735756) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 7674566187574735667212) (lf 2023651) (lf 2023651)) (lf 868363))) (node (node (node (lf 4630585349) (lf 119857237147676) (lf 4630585349) (lf 4630585349)) (node (lf 3959840787) (lf 9371981917422762115126) (lf 3959840787) (lf 3959840787)) (node (lf 14967038151) (lf 138001997414436) (lf 14967038151) (lf 14967038151)) (node (lf 3293443) (lf 8191264178321450680342) (lf 3293443) (lf 3293443))) (node (node (lf 10403094675) (lf 119860995244116) (lf 10403094675) (lf 10403094675)) (node (lf 35738356244527) (lf 9371972915721065496640) (lf 35738356244527) (lf 35738356244527)) (node (lf 17114587355) (lf 1130514569895690302) (lf 17114587355) (lf 17114587355)) (node (lf 3178801) (lf 936856480001851428) (lf 3178801) (lf 3178801))) (node (node (lf 103914654638229) (lf 954848890023739420) (lf 103914654638229) (lf 103914654638229)) (node (lf 14295867589) (lf 9372063007504822370404) (lf 14295867589) (lf 14295867589)) (node (lf 197920146923622) (lf 7674593206973476683784) (lf 197920146923622) (lf 197920146923622)) (node (lf 3408225) (lf 936859785516154954) (lf 3408225) (lf 3408225))) (node (node (lf 12349472934) (lf 9372062976718496792620) (lf 12349472934) (lf 12349472934)) (node (lf 114912724082829) (lf 1130514567077117972) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147495) (lf 7674737324360576057356) (lf 8121147495) (lf 8121147495)) (lf 981879282806915079))) (node (node (node (lf 581639) (lf 11543593004) (lf 581639) (lf 581639)) (node (lf 1098981675319574676) (lf 1144030862041055290) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 2040033) (lf 1130525563401519142) (lf 2040033) (lf 2040033)) (node (lf 3244301) (lf 7453340374375221149722) (lf 3244301) (lf 3244301))) (node (node (lf 117110136283283) (lf 125359358771296) (lf 117110136283283) (lf 117110136283283)) (node (lf 1581121) (lf 9150593979034708475980) (lf 1581121) (lf 1581121)) (node (lf 7181475939) (lf 134703462809670) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 909828290939273254) (lf 3391803) (lf 3391803))) (node (node (lf 1826971) (lf 819749694074175532) (lf 1826971) (lf 1826971)) (node (lf 12027664488512300269574) (lf 1103478674856214536) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1957999) (lf 936823496263729160) (lf 1957999) (lf 1957999)) (node (lf 3309935) (lf 7674755370644922777670) (lf 3309935) (lf 3309935))) (node (node (lf 11544125602) (lf 9150593965840568942644) (lf 11544125602) (lf 11544125602)) (node (lf 6375989319) (lf 1130517865746268182) (lf 6375989319) (lf 6375989319)) (node (lf 16577781975) (lf 720657311219318804) (lf 16577781975) (lf 16577781975)) (lf 117653516009483))) (node (node (node (lf 81000834017446539126980612) (lf 116560447045686) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7010591510958326464662) (lf 1117019159478976570) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 1130534359763107882) (lf 14832853205) (lf 14832853205)) (node (lf 3277079) (lf 7453250305681208459296) (lf 3277079) (lf 3277079))) (node (node (lf 14429642899) (lf 8043555121041219354652) (lf 14429642899) (lf 14429642899)) (node (lf 9445602264933327044768) (lf 8412697199984778100822) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 55531981545509) (lf 5903588682303826657288) (lf 55531981545509) (lf 55531981545509)) (node (lf 3195205) (lf 909828291207708714) (lf 3195205) (lf 3195205))) (node (node (lf 1335331) (lf 8043645201829859950636) (lf 1335331) (lf 1335331)) (node (lf 1712325) (lf 137997836943368) (lf 1712325) (lf 1712325)) (node (lf 17181819056) (lf 8781316788803793485836) (lf 17181819056) (lf 17181819056)) (lf 3359103)) (node (node (lf 103915728511117) (lf 7527136373262611120182) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107603027) (lf 1130517866014703642) (lf 6107603027) (lf 6107603027)) (node (lf 2105533) (lf 891794097059708948) (lf 2105533) (lf 2105533)) (lf 1144019866924613643)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1144037459110920203) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11215908654132681342992) (lf 8486466144289054965814) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 117112149942421) (lf 134700912672800) (lf 117112149942421) (lf 117112149942421)) (node (lf 2105593) (lf 855785094336987158) (lf 2105593) (lf 2105593))) (node (node (lf 3288473609) (lf 125357211287616) (lf 3288473609) (lf 3288473609)) (node (lf 1414164371814629402) (lf 8265123235300205346880) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 12913153249393756520526) (lf 134704134553680) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3227941) (lf 101166210138148) (lf 3227941) (lf 3227941))) (node (node (lf 18143888236557) (lf 7822284264148849655836) (lf 18143888236557) (lf 18143888236557)) (node (lf 55531042086981) (lf 9371981937213971415130) (lf 55531042086981) (lf 55531042086981)) (node (lf 135805726941383) (lf 6125039683181291503624) (lf 135805726941383) (lf 135805726941383)) (node (lf 3359063) (lf 8191264192615101841456) (lf 3359063) (lf 3359063))) (node (node (lf 10847144907794593103878) (lf 9150548925446248644652) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 119860459299010) (lf 1130525561656688652) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056403) (lf 7010528436916257636364) (lf 2056403) (lf 2056403)) (lf 85765799510027))) (node (node (node (lf 2483200005) (lf 136349911810076) (lf 2483200005) (lf 2483200005)) (node (lf 12282388643) (lf 918839882200645690) (lf 12282388643) (lf 12282388643)) (node (lf 16577650839) (lf 138004682096676) (lf 16577650839) (lf 16577650839)) (node (lf 3449251) (lf 8781587010278994346006) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 14227947604) (lf 12013723795) (lf 12013723795)) (node (lf 34638576148527) (lf 1144019866924957760) (lf 34638576148527) (lf 34638576148527)) (node (lf 53332689952801) (lf 134702925938750) (lf 53332689952801) (lf 53332689952801)) (node (lf 3309873) (lf 936859778536783908) (lf 3309873) (lf 3309873))) (node (node (lf 103914386137229) (lf 8412724189696705167388) (lf 103914386137229) (lf 103914386137229)) (node (lf 14295801989) (lf 1130480481410842632) (lf 14295801989) (lf 14295801989)) (node (lf 7449960491) (lf 765686710423339016) (lf 7449960491) (lf 7449960491)) (node (lf 3457383) (lf 114361558171728) (lf 3457383) (lf 3457383))) (node (node (lf 12349472904) (lf 1144013269854797876) (lf 12349472904) (lf 12349472904)) (node (lf 990906280989769924) (lf 1130491477466808342) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 8523800663) (lf 7453160227091591118868) (lf 8523800663) (lf 8523800663)) (lf 864790088797028363))) (node (node (node (lf 1188959098322862084) (lf 105565196386356) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 34638307581975) (lf 1008926169741606970) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 1103478677137915946) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162383) (lf 8781541976481743814682) (lf 3162383) (lf 3162383))) (node (node (lf 117110136283269) (lf 126459138850916) (lf 117110136283269) (lf 117110136283269)) (node (lf 175926223028256) (lf 1035940071595622476) (lf 175926223028256) (lf 175926223028256)) (node (lf 6913024035) (lf 1130517869235929162) (lf 6913024035) (lf 6913024035)) (node (lf 3522875) (lf 1071957877524906022) (lf 3522875) (lf 3522875))) (node (node (lf 999903581619568790) (lf 8412535047308448284716) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 98531217821735768159698950) (lf 1103486371437723656) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 69826438324271) (lf 666609713080860684) (lf 69826438324271) (lf 69826438324271)) (node (lf 3424627) (lf 8781587036667273412678) (lf 3424627) (lf 3424627))) (node (node (lf 1400994) (lf 9372062981116543303732) (lf 1400994) (lf 1400994)) (node (lf 53331750412365) (lf 1130534358420930582) (lf 53331750412365) (lf 53331750412365)) (node (lf 206716307161192) (lf 747678908983590932) (lf 206716307161192) (lf 206716307161192)) (lf 7114014731))) (node (node (node (lf 94568470126724) (lf 126456051843126) (lf 94568470126724) (lf 94568470126724)) (node (lf 9076653869361651826838) (lf 1144050653250650170) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305037) (lf 1103489672657010736) (lf 15101305037) (lf 15101305037)) (node (lf 3195163) (lf 891813892027105312) (lf 3195163) (lf 3195163))) (node (node (lf 1269787) (lf 8043591149838238384156) (lf 1269787) (lf 1269787)) (node (lf 5033730115) (lf 9371927891819419615318) (lf 5033730115) (lf 5033730115)) (node (lf 6778560549) (lf 666607514057605128) (lf 6778560549) (lf 6778560549)) (node (lf 3211591) (lf 7453367404769078444074) (lf 3211591) (lf 3211591))) (node (node (lf 2886000675) (lf 7822338316140471222316) (lf 2886000675) (lf 2886000675)) (node (lf 114362498449544) (lf 1130488178260787212) (lf 114362498449544) (lf 114362498449544)) (node (lf 974947) (lf 7674521151578461880332) (lf 974947) (lf 974947)) (lf 3506559)) (node (node (lf 103365704237196) (lf 8265006136212335362102) (lf 103365704237196) (lf 103365704237196)) (node (lf 14430150867) (lf 137999446999072) (lf 14430150867) (lf 14430150867)) (node (lf 1153058959936684220) (lf 909808495569223700) (lf 1153058959936684220) (lf 1153058959936684220)) (lf 1144026463994478603)))) (node (node (node (node (lf 1335443) (lf 139646433312779) (lf 1335443) (lf 1335443)) (node (lf 1450157) (lf 9150566945342316298294) (lf 1450157) (lf 1450157)) (node (lf 1761367) (lf 134701583253540) (lf 1761367) (lf 1761367)) (node (lf 2105537) (lf 7453340372176197894166) (lf 2105537) (lf 2105537))) (node (node (lf 5436219409) (lf 116561923440716) (lf 5436219409) (lf 5436219409)) (node (lf 12953559213) (lf 9371927879724791709760) (lf 12953559213) (lf 12953559213)) (node (lf 123710025195735) (lf 16443179112) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260711) (lf 891806189405683748) (lf 3260711) (lf 3260711))) (node (node (lf 1279039888305635340) (lf 9371810766343270563868) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 11953940565910645915652) (lf 1026943867457142880) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1108016365720846502) (lf 747672307484622856) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 999903583229689918) (lf 3440987) (lf 3440987))) (node (node (lf 12282290339) (lf 9150566939844758159404) (lf 12282290339) (lf 12282290339)) (node (lf 44535388921869) (lf 1130491477332590612) (lf 44535388921869) (lf 44535388921869)) (node (lf 1728691) (lf 7453277316283856453644) (lf 1728691) (lf 1728691)) (lf 981870486713761799))) (node (node (node (lf 10000343173) (lf 11543199788) (lf 10000343173) (lf 10000343173)) (node (lf 29140480991253) (lf 1026926274868150330) (lf 29140480991253) (lf 29140480991253)) (node (lf 1761493) (lf 138001058676774) (lf 1761493) (lf 1761493)) (node (lf 3178761) (lf 7453205266386399789082) (lf 3178761) (lf 3178761))) (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (node (lf 11732417495893935570990) (lf 9371900864724097204300) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 193520556703776) (lf 1103503967650562116) (lf 193520556703776) (lf 193520556703776)) (node (lf 3506485) (lf 114356189265956) (lf 3506485) (lf 3506485))) (node (node (lf 8117414155484147122316) (lf 9150611967044938924060) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 125907840311429) (lf 1130488177992351752) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076604459) (lf 7453340364479616499720) (lf 61030076604459) (lf 61030076604459)) (node (lf 3309929) (lf 7453376422963449479230) (lf 3309929) (lf 3309929))) (node (node (lf 58827831877675) (lf 9150449850652492824628) (lf 58827831877675) (lf 58827831877675)) (node (lf 990906280989720716) (lf 1130500273559961622) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 7986667575) (lf 7453178241490100633620) (lf 7986667575) (lf 7986667575)) (lf 1116991671687872523))) (node (node (node (lf 106507) (lf 123157382692916) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 1117012562409111610) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558295504352788506) (lf 1130507971483648042) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3293455) (lf 8781559990880253329434) (lf 3293455) (lf 3293455))) (node (node (lf 954862087049461892) (lf 15435907174) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 106115557105825) (lf 8486466160781729382484) (lf 106115557105825) (lf 106115557105825)) (node (lf 15369789635) (lf 1130525566220091472) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 7674737338654227218470) (lf 3350935) (lf 3350935))) (node (node (lf 1297071879269613584) (lf 9371765739143089799212) (lf 1297071879269613584) (lf 1297071879269613584)) (node (lf 127008023044291) (lf 1103490769484300296) (lf 127008023044291) (lf 127008023044291)) (node (lf 13503584176538449985582) (lf 828743704692031500) (lf 13503584176538449985582) (lf 13503584176538449985582)) (node (lf 3408249) (lf 936859780147445834) (lf 3408249) (lf 3408249))) (node (node (lf 3288703019) (lf 963870381587251254) (lf 3288703019) (lf 3288703019)) (node (lf 1513262256791076880) (lf 1130496975293464602) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16712130745) (lf 882806691967041556) (lf 16712130745) (lf 16712130745)) (lf 963875879145439243))) (node (node (node (lf 139275) (lf 12885426234) (lf 139275) (lf 139275)) (node (lf 136901614297269) (lf 8412634137495366893632) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832738461) (lf 1130514568956166192) (lf 14832738461) (lf 14832738461)) (node (lf 3375389) (lf 7305766425083811184672) (lf 3375389) (lf 3375389))) (node (node (lf 50031738707987) (lf 7084369465202851627036) (lf 50031738707987) (lf 50031738707987)) (node (lf 6644392003) (lf 8486529212276024311894) (lf 6644392003) (lf 6644392003)) (node (lf 16376438980) (lf 7453151213295266594824) (lf 16376438980) (lf 16376438980)) (node (lf 3342663) (lf 8191264189316566958122) (lf 3342663) (lf 3342663))) (node (node (lf 12013887651) (lf 8486421102795223040044) (lf 12013887651) (lf 12013887651)) (node (lf 50032947060803) (lf 1130494775330652172) (lf 50032947060803) (lf 50032947060803)) (node (lf 679987) (lf 7305604284502109274124) (lf 679987) (lf 679987)) (lf 475147)) (node (node (lf 4228259887) (lf 9150449851752004452406) (lf 4228259887) (lf 4228259887)) (node (lf 14698602707) (lf 1130500274231050272) (lf 14698602707) (lf 14698602707)) (node (lf 1720444884563640382) (lf 7674566193072293806102) (lf 1720444884563640382) (lf 1720444884563640382)) (lf 1117009263874179083))))))
set_option maxRecDepth 524288 in
private def p30388 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe6c014806ca1631d6c34e50af83ce077461050ad8d1e42ae3ad8642a153013484550a798963e5c62350a58096022c81f80eca13702a484d50a38116428632b86238c461abc10c509f8ee21b32668c5070a1e334284ec1d318cd426e0a68bdca13317947cb839517220ebc66550978136025c5a15091a122193284ac1c721271a9c848d0450429423e0898102a11b076c5be508b8056014a844c09b20a1421e625850f198d42163b5864ca10717945ee8bed0a1e3e5c5f45081988e1414629507f8cae022a83ec063009a05dc82d907b838e1a6c83cc76b0d4d40f681e869ca0ef013482d5075822e022c03690738cae1da43255071807a01da837c5eb0bd200f401f813ea0db0f341e88cc68c6b1bfc04586350cc118c634c86a10c4618c431f86fd206d41ae32d808a8c57022c32b865b0c4618ac31f86f9206f40dc02b506981160d4432d90678eb61be2832c6a10e521bf2831d03904294186026804f188d417e0cb905d82de075a82dc177032d3ffe2f28ffea0b30be42128356a0af143c1a850558bca0f341e88c7f1f2e31f2829c53f05f2115c1c650518116195c31186af0429413e7cb8ccca09b19b4073504b815205345ef504997d23e5c5f6504780a6000c07350458ed61ac2821d03f011540ee81d808aa0831d6c336503f8cda40f63ad865aa07719747c680e6a07318c435b5037800e0d4281ac53f179540ce030806317bd40be8178c28a06304b47fa502f83b63172816c7690cd12e86089811500ee010c5d046278096189a815c04b005a0254381c05301161c0c31f50018e9a19ea651c5e70add18b62f5862d2002328c814c1f1204f05e40eb4ca3a0024084651502582e6018c1d983af1986337401d82f7002d408e2808356a043178c16d901784ca0b32800cc552042322c811862d202e07b4637820300c601342f1815519ca3fcc045865b0c561a747fb82532001408e8108c8b028e306c2f1809516e205448119001a0020b32811c5990b1a06b413a5021986e31540b8862d03b205345fa80612046408404d81471835408e7f9815519c940860fe804d0bc6022c477865b059e18ac166869d04a6065280fc2cf203b094c16648ed91da1a627fcc8ef1fe63fe280dc7690d31405e31685eb202e07da80cc76b0ced405e5cc862d028e306c047805f03b217940eb8c37004600cc0a68bf5022e01ac32586230cea05540a8839919ca2f5c66e80a908ae040a80ac7690de9404e1e1804f0116195c32d86230c561c1437c83d909060d3a808c677201f1dac32c462d8c5a328a806c68b02c118b60e98c6f0bc6051c60d862d19160b6c166825304ce09945eb8c55009605dc10181ad032a30dc5b88699005a0254805c6230c7e014a316c1d318de18b40ed8c36a013044c03b46278152022c32b86590cb6188c313862b0d1619dc33681610206120c0745007832a4016337874d0d3d400e0738053132319a4476c7690c7d1ebe3b586648c5b23b42f287af03a631bc2cb858d02aa05440a6814719ca2f5c5fa80a90c5a33747cb89909333088c178499199a610ec212899091db23b42f285e30b2e16340aa8151029a33945eb8bf508ae33747cb899919a5400616d8ca2933310ec21289989fff0ebc1ca49938c621a82476c5eb0bd2179c2f285970b1a05540a8814d028e33945fa8c1b0922121c22b8bb319ba3e5c1ca843b11da264c09e83af09913ff67cb843a8e871db43a14ffb8d42022c318865e9ff305246724ff782ee0652477c21301161abc381c7690cad18b65fa8c1b17663fcc03085eb0bd2179422b899d12c6070c4778103027a04ec33b867b008601ec313862d07361964381838701160bdc04e8cc30766338a5d9c113022a045c5d98b991feb010c03b4ff38bca0f3c1e58ff199a63e5c66e4f758b5a3dd27f7c5e30ac51b2e30885610c1518ee31d86ca9fdb05ec0be85a09fd710347f4c7130bb618e631c87649fcf18f47e14fe58b5a3f7431ec63d0edd3f8e111861f0ae93f8607e811c9fbf1c4c11486390d7e090a7eec5ad0c013ec67d886cc9fb71d7c35dc76d0d753f663af85da9fab16a47ea46378ec218dc37282d48c7b18f43ae85da9faf188c38283da9fab08c41254fd3817a090a7e8c5a30c2e17827e7c57f04853f362d685da9f97056c25d4fc98c7a1b827e3c71108193f161f7845a9f8716e43004fc18c7a1b8416b4fbf8dc21b0e3b886c29f7b056c16b46bd8d7a0b5c31b86e49f771dbc3b886b89f73089c1214fb788e217da3abc7570b011c463b187109f6b178c2e0860a9f671c8439986d48e371dc438d4fb18ee21d727d7c6370d8e097a7d6c5810e3e1d8c3ab47178ee21c5a7d5c6831f531d8c35e4fa7803e00842734fa5830207427d1c2a10bed3e862d284f89f3f183c2f04f9d8b720ad412e4f9b87da102a7ccc30907213e5e18483989f2b16a4143829d04913e4e10a86991f231da43574f8f8df63e363a6866e9f1702cc2034f8982923e0a24dc3c507ba126c38287258ed21c927c3c0ad01b53e162f18a74898f1da438244c3898e130c2fb4f8396ca115c5b54f818b5213fa7bfc5970b120a847bec47f0bed3dee0bc81ce9ef311dc2fb4f778a363d9a7bac5d91ee717fc7b8c75d1edf1dc43b74f6d8b62176a7b5c5b30bb50ff61fd83fd00493da611682ad05293d9e0bc81a49ecb120c7b1c3f308b1) (ReplayFast.packedGroup 6 0x439635690e38e52194a870c7610dc9437e43290db916e030441a50d98d5a005c394862e9fdf0d7421d46398c721c4a7e4c5e305b60b327e0c5ad0bb11c763b6871c8d9b3f0436647618ec61d827c8c65f011528765f2814b17851c3e3b6870e8cc708a412141bb8bca06ec7e48fef143a052c3318c751786012c0a18c050136053c65a8f9118be075c813802318860e640fe8caf00ca0f2c8284f918136178c03181fb1f2232ec2b1850120a241f41e78c430a3632aa7c8c3d31f2143261cc8cae9f2307ec031908893ab075c62f4663829617ac2f389d51f22198c5194f918bd616642c6827904e6409c14081f120f527562f585990b1a0b3c83d8665205209e2332c2cf13aa19947c246a58d4a3e44109507b8bc625944d682b112e5289683d8ff6943b3fbc5f28fc9037617ac2f38a2517ba432417482ed05022872512cbe50bd6178c2f39027144a3e544b289ad056225cc14082e89f2b17ac0f84a2597ca17ac0f88a24946727545214a258bc63e544b24a1d8bca178c0a2814902d62ed45f88257146628742438a24a1a301347fb819520ba2f7a864cfef21a2432486f50d197ba2f942cc858d176a09e412b89d513d143265ee804d1f922f847f78be503fe06ec2f285990b1a178c168809b14861fac54d8ab713aa23bc13c849302a62fc27f7cfc90376178c651814d17c243245ee804d03fa43441668fef04a6051c2808bd90336026c7c950d19f9206ec0a68be12192328c1678bdd03fa01342f2814702aa2f648618bf101363e5c5f68065079623ba864c21b0bd640a27e4c1bb043e213a7cac9ad0572256a4eac5e313aa0ab415c8ab693ab178c51982b113f91b8616a8fc90d99199615a89e88cc7050c176428f9fb609020ddc889051e05340dd8be2845f16dc245860083770a3c0ec81d30cca08bc36687710d7217942f1814702a205340aa8bd9176a2f7c8198bf10376434459f88e710f2232c13e849310ca40ac4de428f8cca0a3c11786cd0ee21b8433189d518560b5487149d5851e323a331c665051e2f940a58bc303b2074c62f81bb045e1b343b886b903b607745c590cd1756028c33189bd84520902332c28f03b219940a681d318be06ec0a681d903a6317c031814b1786323c61581db03c231d40d68b59029e050c65a8c0520560f2c1e783c5213232ba4d9ccaf079a32ea332c22d04a60a3c11786cd0ee21ae40ec85e317ca074c1668bdf17c60a1c16d8be103b60904432428f8bc60a3c33282b9055a2adc2f181d90b323e544ea81d30b0a16542f190db18411996147822f0d9a1dc435c81d91366199415889bd03a631724dec5850b2a4324140827d137a090427d90e0a19316142ca89fd2192436412049b3851e0aac4d9422f845e0aac147829b045a26ce11490e50296199415885990b1a439c8648f9504e626ca873c5eb0b0a16644de89fd04fa0922872c1d921bb074c5ef428f851e437433282b121c9188e3118698a1cb2f6c5f190e38b0a165427d90e113fa28a40c390c8a1c30a0413e89bd030e2aaa86fc14517b1437614785e305720ab455b85850b3216542f18bdb1f2a275486dc18709f62cb2147c2ab0bd6178c2f3828f05720ab455b814321af088c1764a318d821bac3b38f6a851f0a3c15586650562052c2f585990b1a179c518827313fa434e11182e894631664518827d1f2a27f2518c6650b0a165486989b313fa0a2c51885ad21ae43660c384fb1451435e12090d58d821bac3b385daa1a716142ca828109f6152c55546658b0a16542f184fb0a962cb2117c297053208bc11682290376198e3328663029a2cfc5f190d1835a2f840ed8bdaa1970274045466383b22f948698b8b02962f0c8668bab0096039c33487690cc6434401b8c2a8ccb432c5f2866502863012332c095219e01240ec80530c821dac33290d11716434e0f08c2aa1a317948668bab018a044c088801900ed43362f290cca19f1794014802b17162eac866c0af02520442865c04900c605340a88155028e2ed45f88bd9012a039c334866f0ed21d3431f865d01160f3c1e583c5216e2fb2864c281050e26ca863c22d05720a5a7eec3b300f51dbe3b8876f1fb942ee332876b0c81429e5ef853f17d93e0e7c18b3e933f267c24889968437086c10785eb0bc6179c85390bb0599429e10d90a70b321634862c15104e9430e2ca858d0bc642f6291856298db418461c8c650336142463650a7841e328c2f585e7214e42ee0a382f0a14f178c16681a31fdd086e0e9820f0bc6179c85d8ca3028e05440a681550ac640cc2ba83d5214e06ac0d1851b212e0b34167821b0d661d6c32190c3177a2cec5e881fb009242f482850c3a12e012c85f81fb20a242f402d8b6aa17f012c02d8b4ca17b0f3c1e58b61216e331a853c5e50b2a16345dd8c3917f2313c291804b03f6026c7cb90510796312a5cec3cf0796429a5b9d0bd173a2dcc08a8b76973b046c08b8b9ca17b2e7c5ec811916f142ee85f90bb028e063c0e985950b1a178c85e809f0136158c60890c186d6148a85fd0bb028e074c84b90bd83fa063c02685950b1a178c0aa8563029a148c8198345217a414485a83cb18d542f60fe804d0bc6158c2808f9320b542ee1078ca2a173071c045900f0d4d42be3b486a4a11b42bc8468b82a16f42640148052a16b17946338f9718c942ce2f283952132)) (q (ReplayFast.packedGroup 6 0x337c6728113005e3ffc5cb856921f607746424087a06e02140a1814f029a01242f28253010e313c65a8c15204e02546358063040a30cc01681732056014c31f87690dea18848ae8cdb1f2e0e64666802305e6069400b850101ca0d4a8aec5e307920f346668ce522b7146c2b1515799ca193629f8cda810f02140a1814d00921794043910918862fe45ce915122aa30e40e981d703b2007c01181110732044c625806522ae1dac326806b16fe443461d82d122b307fc47751578cb21a3404582b302bd45560429151173a053462191090092018c1028702a2a300a40158b7f219a2e8a8a4c04920b300bc02a4b9d8bca2e72043c5e50bc6409c82c808707960f4c1e283cf1fe642d42b1851b198e332c1cc90990ad200840148c7d0222077408990faa0b3050c0a6804920b21bd43b4863f229200b48a89155180945468a4802d20b21bd43b4863f204e050c024915117f6455604a8052a2a708346375151a0b21be43ad865b028601240288063040a45440458095212e069c5ff514f8a7e15a460d5149a0b21be43ad865b02860534024914918562fdc0318205229d454602482051806453e04a808aa29b409c2f3856f0a36319463e8c0b195608148a5c097228f0b4410c5059a06e41648a39145809217946188f97073245146175149a04e30828a3d0370092053412990592046409c2f2914718ce42d48a28398a04717946578f97073232ac01182f3084a408c0d2514780c6416481b814300921794102902b181e3e5c1cc8c0b228b0bcc8a1c425069d44a62128a54a0b3409c81b80f70376050c0a6806520b214fc62f8bfb041a448e8158c20a0b340dc02491232252140482c8c370a3630ba894c5e30ac630da891c065204e40dc0a1814d0bc644a42b18065204e012428090590a3632ac605912318c944a665d8c1b18de448e102902aa06f021407b81bb0286053c0a6814b00922eec5db8bc317a2409c04a911d177a018c102808b0cae196c3b4875b0c7e1be481b825322462f2c29f8a1517ad448e02485e51f2e0e645e3802305e606942808350a06f052c0a78bd1223a05345e180851776409c5de820502862edc04a804900c6022c32e874d0dba196c3ad86f90cae1da431f8a1517ae17ec16182d11782069c5df4a158092178c2b1851b0a0240dc5e340eb896e0f7a042c143029e05340a58049010a03ac5db8bc317a20254104911d142a448c045865b0eb61a7482ecff7032a41745de4a15829605340758bc30412050c5db8095010a16642c6818f04f201242f585e705da2efc16887c5225103ae0a18051142a03ac8a0c095212e2ffa075c08501d644fe1049136a27b3fdc0ca913ba0ba2fea89bc049208e1ca43508195002200148014a15810a053c02480eb041244dc50a90470e521a847fb81952273417463550478092191c3389046a26f03ac10480850286012404a808d16f243348868b9f17f6028c7fb9135a00a039a50ac0eb0412021402485e3142a1d3432e869f032a066c00685010116158c896c3d31fe528560758085029605342cc858d031e09e407b81bb028644b48978a15043e44d281ed03d033544d62f189ed03a6257c0df8bfa942b02140a5814d0b3216340c782790286053c2f485950bc6179c2fd8491090e306c2b185690a4613241ae8a14a25b03ac042814b029a16642c6818f04f21794899822313e903ae042814b029a16642c6818f04f2050c0a780490bca178c8678c05196a0254029863f0c8619143b4875b0e9a19a4347912f01ce03ac51080a1091644b2899c5e50bc6288415889e0a263303c7cb8c0aa25f1a4433780490bca039c07580a1090644b6088811302c144ae04582c30cba44963a686dca23f01242f280e702be028488f4085810a050c0a6814b009217ac2f185e7176e2f0c04a8209224a0bb488d82d122521f2415c87eea253052c0a18bb7029a2f0c168814f17a244748515127979e15a45eb5125829644945ba8029029e2f4488e814d178608240a18bb7012a01248918702a017402c32b51258296053c5e8911d029a2f0c1048143176e025402491230116195c3b4863f219a422c5cd512380c6017c5de9121a21a2dd288ec5e507960f3c5e58f97178d02160a1814d0092179412b90cf180a0254029863f0c821da43b586570cd2193488e808503fa080c63a8c5f03a644340eb81d91716007c035911f8226044288ec14d0286301404a814f196a01242f2911d1756028c074842519563e5c65780650796022a88ec14d0286301404a814f196a01242f290cd015e2e2c088805f0226022c1e583c5079e42cc657511b98ea095c5df51198152018c1488257020243dc88bd0410cf1403e00b808b201e189288ac7290d59444e5fa829118dd44461cc8c7e8de31d6c378510f8cc20d5437fc6df0dfd44360f681d2a0e741cc045510b8cb2022a808c2910116404408044c781160f7c2638656a17700ac0248095022a015485d80c4a21302540a18bf8a20f02940518bdd02962eea882cc59052231d280bc5e3202d440e87082d8a20342b40af426584ca0bb287fc0fd119143f61488100a1f70124046806b00aa43e6855864ea1ef02a407350f587e6120c22d50f389062c8a878c063038943be15882d4a1db022c24281628d9f1db436750eb809202540af80e720821a3a874c74d0d55439e38586df0ca9) (ReplayFast.packedGroup 6 0x1d542c0515993aa02a403080490bca178c89f81950d421ca432f867101da10946558f97195e0f2c22b808b144202642458cb1098a286289fc1fd040631d4899d0e318bd43ae32881bd0bc6051c166825321ba07f41018bff17f6438e10f81d2a1bb012489e86a10e5219c487b509b996a051c60a49df8ca2038c2cc858d055609e44ef500b812e44da801c5e52006066c35087290cbe022c1c1855519b633947cb90c2a007178c28085510ac633927fec0610412012414880fd18d6075c0e9910d02de07645cb8195011a00a403590e30d413e5612b82091f293f260ec81c49f2b05240548061009217942f18fc918163e5460884c10966107c076866f0e9a1a7c89e4f958292012404c83c31f293f260a48061009217942f18f97085e303c25983830982304404c8f958116196c3ad869d227932065f8814917b1277e12b85e310d60ac443e4651837a038c04285e50b3216342f1859717ba2fe40a3814904f2310c6278651148e115c6258f970732311c21d8023084a075c61c829113be0ad452a4a478bca178c89982ad056a2982328c1bd17f205246278b9d01c6051c62185990b1a09e40428bdd00c201242f286511872075c0e9802303b20e64625845713ea088461d809722b127d62f285e313ea2a7c15c8a3c8ca306f45fc8149189e038c0a38c43010a2f742f2858d0bc6165c1488651148e28f422b849118963ff451d4651837a2fe40a38c43040a05246278b9d0ca230ec5edc2e1187d19460428bdd00c2012404b88ef03b630720dec65102aa400c0de8c4f21360254024805b0d6b18fc32187690eb619a434780e91f2a05920dec1bd1f922f6c348874d0d6a309404a900a97b706f40aa8095009205940af811317b619a43b4863f0d5e014c0138029005e402c64284b71901402e0fe821899032e1c63c910919012f6e04a81651f920554042804917b602a40748f9518653f260de8095010a01245d1863f0c861da43ad86690d1e1acc0b2815f1f922f840fe821303b2076c86e4fc9822605540548115022e03a47ca8c85172e2ec40fe821303b23fd27cac5e50bc6120c24588cc837b06f41298155012a02140248fc917c632740548c29174618fc32187690eb619a434780e902ca109425b8c9306d232625d1c04914a5194604a808500923e543288be521ee19a43b4863f201519467ca8651012a44fa328cf9502b2038c0428157200602540248bdd188602a487b865121d619b45bf8113022a1d6c5d186db1fea459461c820522ab0a4415f4f9582b2038c042815720060254024915517ba310c3288b7f22c2044c08a8ba31fea459461c82911f2a457c43f516583b201248868c3b183a07fc016821300a6458e85586b2a2c319445bf808517ba400c04a804902be454434882b705221d3461c86b503a644340ec8213187519460428bdd00c2400c04a8049022e057c8a8869105221d3461c865103a60764014806aa2bf443461c829122a204545d182211fe945460548061209a0402805d15100a9400e2f182cf2006094c166900b22ab095c4ea914122a300b46155141810a2f940548061012a01242f280550c7e1da4310801705e60e6465782f705f2329c1b28caaa25f009c014802f1716442465349d582de05dc4ea5109876601e2883c095219f012402d504d8bca178c33c86770eb61dac336868d01d2410e0b09037883e12d4259500b859e178c8018253059a310c15682b51119400e04a8085009206f45ee90f70cd21da431f8c1d14a700b402940e5805203920dec08514a62f6c04a80850092178c0b89137208e082c3948bf50d4206f257ec09503fa44da529c04921ee19bc3a6869f0cd21da431f80950bc644dc029820b000a00b461b81bd83320446280856281cb045c03540878ac6322a042c5e50b3216340a5814d029e050c0429037010e039413c91091886313c5fc915122aa30e40e981d703b2007c01181110732044c6258065037a0b448998c3b225e44343a68b7f0ca201aa0ded1512212057c8758691220e1d345d18651219a01ac5bf40e5a06e050c0a7814b0bca178c81380e5057606f41e583d3078a0f3c7f985630a36332c401ccc706a70f941ca42bb8bd217942c685e70b2e018c02f806517f62e0c63390b51f2e3ffc212843b099231a425b8802837b03948138087206e050c0a7814d029601240de8c5f17f6025415d808b0cb60d4c3ad800320990aee8138bfb0bd216342f185e70b2e08340ff8c6f18b2158c2b4851b099231a421d8c65096e109457e82bb14a50d4e0a1902717f6025480541bd86a6021c81b814d009206f400190cf01ce081482141bd86a6021c81b80490bca06f408880a120050d4e0a18051012a425c046835317fd06f60a18051037a45040a681bd0386453e0248702838708140fd8c74837b039481b80f70376050c0a7814d029601242f4858d0bc6179c2cb81bd06a6402c0458205040e070c6028cbb0ac615a428d84c9196210ec65584b7084a294a805c0492015447e5bc90cd173d0d4e07b81bb0286025404c8c1116f23ffc8a78c0e837b044c07b81bb0092023487d81bd0e0503968138087206e050c0a7814d009232d460a8c6b012a018c10280e50116195c32d87690eb61a2c336911f05a232740d38c8481cb409c0a78c6b00c617948ae8cdb1f2e0e64666802106060f0c1e881111982))) (q (q (ReplayFast.packedGroup 6 0x416a519c04914651b762f282fd02a205141e9804900c2022c32c876b0d4e1c044b7839905e63e5c32d875b0df21b74519cbf920ae302a36ec2d305fa05142f385e9099217940a883d30092018404586590ed61a9c380865d0e9a1b744b783950736195c3b487050c96178c51985fb05220b045388a6502b612dc859850f189928ce65884b707b125be03083d31466310c4ea8caf08ae14fc4b74a338bc617ec148853714e90d5e2f283571809280629f8a5c8ca30bf40a2815105a602142f28095012e023404c8bd9180a305460d8bff16f230448868fff17f60d5e60782910a7e115c52e42fd85a606f40428049176a2eec5e8806106ae44743288bbd14022f5c10582fd13fa025c0469121177d28060de8085176a0b4c5e88651177a2eec0e9911d06ae018402485e30ac614044ef89fd03fa087c5df49fd9ff6065a328c1bd05a62f4488e8bbb06ae02145da80610092178c101865117ae158c28081970d421ca432f808b13bf025c04c8bbf0ad22f3a328c1bd1776080c1698bd1223a0d5c0428bb500c201242f285e30ca22f2c22b853f163617ec5e18147176e025404586590ed61a9c380896f838e15341c5465186ae02145da8061009217947cb839507322f1c1cd8021003a0bcc181850f178a00bc1a886f50dee1be43b4876b0eb61bb4312865b0636005c0458409014a02540468b9b176e2dd409680da8aa715444f442d3837a054c5dd8357010a2ed40308155178608240a48bb7012a16642c68279009217942ca85e305a60b443328a47177e154c5eb85630a0215a40cb8523179e1a847cb87291796197c1e0808a8aa70d5c0428bb500c2082404a80490aa61a84394865f0c8e022c1c183c707a242dc5e545538412065c17ec50717a90b4e0de815317760d5c0428bb500c205545e1820902922edc04a85990b1a09e402485e50bc60b4c0cb85010aa6158c5df8bd70a1e2f1c7cb8bcb079a022c32b86590ed21dac32586a705fa2ef4148853f0399154e1ab8085176a01845db8095178601242f585e7041e0bb451990eb17ae154c8b3435782de05dc0eb8bbc85a701240de815302aa2f0c0428bb5177605245db809505a6082434c87690d5e0d5c10c911a86af054c0de8149176e02540428bb500c22eec0aa8bc30412012435087290cbe022c34e875b0db61aa432985e50b2a16342f182fd177a05dc14882c1039a15545eb85630ad2148c5e78f9707822f2a17ec08502a62ed40308149176e02540e9910d03b203945ba42d380c208242f2905d0d421a6434e87290ed21d6c32f86af0db6022c15f8291177a075c0e9802303b20e641098bcb177e0f341e09126837b01242cc858d01c606f432882d305fa0aac104825704f225bc4ef8357011a28040a489fd227a2de434e910d0eb62fec36d91549403095c15580e3010a055c50080a904ae0824024886b052205ac0ca816f02e2075c610416b8bca1a8434e87290eb619c436d80ed0586122c24889f502d628621abc25712de02a403082090556038c04280491902055c500835702e20654350869d0e521d6c32f86710db6022c07684950585320612b82090092052489e86a10e52191c5298bf6953717941e683d122612806155808502ae327464282e113ea3ff44ec49df837a194416982fd04ae038c2cc858d055609e44b782090092083c04b862313be27f45008ce493fb095c4b782ab0bd6179c0a482ed13ea3e544fe4a0180c208242f285e3140231ac14889e113da400c4f44a018bca075c0e9802303b20e6447783cd19b5277e024820904ae025c311896f00c2021486e886b13be17ec1e9912a93bf3fe488981d903a5188e2f185630a02188c0cd496f8412021464090d10d421a6434e87290ed21d6c32f86470d5e1b6c16185fb17ea25bc5f08097043125be04280490ad22fbc04c83c50116000402b43578bc621ac6128c2905c227d450080fd090e23fc0b489f685fb02144ef8be5037a301432889d501c616642c68279225e426c169804922b2323c8b282fd19760d5c88d809721d50d5e2f185630bca16542c685231f2e32bc22b8a3d1536087c0e9896f037e317a17ec08517ca01844ea80e30092179410583d322ce446c17e81970d421ca432f86fd01160d5c0468caf1716115c8868a9b0a7e317a8b3c20b0092025c8515165810a2f9403089d500920b8488d809703fa43ac65d83d311de07640e9916198be076c61550eb83fa178c2b185010c46065a4efc1bd05a61944042814717b243ac4ef81fd04062ffc5fd913b8442074a4efc0490bc6300c16d8bff012e277c60d85630a020864359875b0d3a065c82d913aa267075c5fd49df8a9e328a169c1bd010a277c89782d317ca051c5ec512f8292055460242d381c606f44ef909b059e19442cc858d21d609e4602915905a607f4101913322350b4e4ea80a900c201242f285e305a632c404c83c50116195c32c865b0ed21dac3ad863f0c4a19dc380869d032e14042b18cbb0a1e32ac7cb8caf08ae040c089912f22bf001c02b512f8092005c1c3802700520e6c03c8b8a85a730148ac825b04aa27540548049225e065c35087290dfa0d5c65783cb08ae0b4a1abc5e51f2e0e6465582f3084a0f3c1ab512f8bc614042b18cbb05fb141c65c42d380c2012432f862f0cfa022c0818097022644bc16980170dc60bf417f87558eda) (ReplayFast.packedGroup 6 0x2148139033009205140a38bc305fa32ac65a8425079e405e31a835495370f3454d501383b6084a7fec0490bca336c7cb8399199a0bcc1a84a9b8bca2a6c1e983d1029225ba7f9cf9719b52e760ef81c8943b1fbc045865b0eb61be42f28caf20463e5c1298cab084a429250ac0e5204e317c0429033009217940168173002e071c179853f219106f62f381bd0add1ad68368cd30792337210dccb502a62f0a0dec1bd010a039481390330092179c2ba821b0d6a07ec0ee8a1502aa2e5c8678fff0c7e336c3b4915d20fd2856867821b0d6a07740fd85e701ca15d42f1856302b202148139033009218fc32187690eb6195c359808b229a451c1e48b8b0dbb3ffc65746b581ca06f4813805118d605540a982fd18be2ef48a39163217d086e2f380e50aea178c2b1851b037a02148139033009217ac10d81f51ffe1ad46358c6518ce05541e482fd20a11ad60fd86b48d6f001402b421b81ca409c10d82fd0d6b012410a86b700b61ca432342d385a20a444b041bd81ca17942f185e7037a0f4c1e583cf1fe6158c28d88030ae906f62f3856f010a03948139033009206f416982fd838607fc62f42d38116414432b87690d5e451c8b041bd81ca02148139033009206f480b82cf05a607ec85142d381ca405c1678151204e01240288bbd20961ad485f41bd81ca178c0a88159204e17ac2f382f1059a094c0de81fb18b906f604280e5204e40cc024808b0cae196c3b4875b0c7e1be43368a1521ee2f8a072c08500920b4c17e8151028a1b740de8bdd17f2310c6278b9d00c2025404586570ed21abc07291471875039617e8145037a2fe404a808517ba018436e804905a6313c5ce808b0cae1da438280e50ad203ac62641bd8dba178c07285630a020bf40a282d3010a01240de8a1d17e2305403080952026412464282d121d605bc0bb8ffca093178c2b185e50b2a16342b4852319be3e5c1e08cdaa027022c32d875b0d3a27f482d91389ffb075c6354a1d8dba178c07285630a020bf40a280850092179450e8bd9012a3ff480181d7004605bc1cc89fd00ca2fb2801d03317be05dc4fe4ffd8bca0f2c1e79048943b1b742f180e50ac6140417e8145009217940308a1d188a3fe44fe83cb079e44c27fcc09701322ffc2b48c10988b05bc0bb9132943b01840de86dd0bc603942b18501009217942ca858d012a148c1a28f97143a05bc002817703ae42d41e58702943b27f40cb83c507961a6466b87690ad21abc8a38c7e93ab022c16890a0837b1b742f180e50ac6140417e814502a20b4c0de8049143a30144ea8cb500c202544fe87ef8bca0f2c1e78caf1f2e32aa36ec2fd02a21b74104913e8dbb0bf40a88c43040a07fc61c90e31875039617e815101ca1946328820b041a310a328cc55041232ea072c65105fa05140a882d3010a01242f585e50bce039462a8bf5183632ec6728ff300c2022c32d875b0d3a1b7463781d7004605bc1cc8cdd08ae06541298a4721ae27d236ec08517ea01840248ff3011619643b586a70cee17941488177038a07645d98101020a004c001845719ba3e5c1ca8cd3073641d45cc8fff2026338a072c65105fa054416980850bca03946278cb517e21b7463582910fde0f341e8896fa09e336a3f7c6dd18d605dc0428bf100c201242f2808b0cb2196c3b5875b0d4e1be40e6853f19b63e5c1cc8ccd05e6415a36ec08517e2018402485e503ae008c1cc8c3319b600b41e6870281cb194417e814502a201242f585e50bc6179c1e980e505da1b743f780610116196c3ad86f912de31145fc8c43189630ec2fd8ff8988b31142f385eb02a2051417685e50bc605bc0b889d503ae30942fd8bfb18ce3fe61688457153d31161e9804900c2022c32d875b0d3a195c3b486af0bce17ac0a8814505da06541298ffd0bf63fe46228c0f08ae291a7fecc5f18ea074c7fdc1d904293fe62fd8c4505a22f545234c4580c20f4c2f285e3153e459c5eac45718fd1fbe2f385eb05fa05440a282ed07a602142f18bdd17ca2f645f085fb05a21fbc8b346dd85fa05440a280e507a6021403186dd17ba2f945ec8be105a2459a072c3d30ca2021402485e501ca06ec5ea903317be429c045853f1f2e0e6432d908317d20bcc3ad86f906a12f560428049221a2ddc02f80290e0503961e9865105fa05140a8804900c2022c32d865d0eb61d3437c869d0e4e1b744b780e517f230146078bfb0bf6115c0eb849d003e44f420f825301e903961e9865100920184045865b0eb61be436e896f0cba1d3439386570ed218fc32582fd02a22f547fc85fb188a115c63381d3221a07640728b929ff3018462f81d3221a07640728b8a988b194417e8145093212dc6228f9598ca32061b48c68988b02142f585e90bca178c886813d126a045c5d18b7c97ab0f4c328804900c2022c32d875b0df21b744b786590ed61c0417e81510b2a16341a2852717aa312c22b82f90a6a0e325eac3d300920184045865b0eb61a74287905f146717942f18c5f18ce17ec22b8b1692df01242f283790732008c17981d71872415c85a46dd87a6194402480610116196c3ad869d0df219643b587010d4e195c3b4864b05fa05140a885e50b2a16344b78f97072a0e64293839b05e61b7418183d51ffe28cc6228bd51722045c8594c4580c231145bf802f022e01b25eac0490a1e)) (q (ReplayFast.packedGroup 6 0xaf40248b8d011619643b58677093a009405081010226442438086a720be336c5cb82f920d912760de8b8920ba0214072902720660af40248b8d011619643b587010d4e19dc1a285950b2e00741798313093a0a44489905f0c56052482b462b8522021407290272066012404586590ed61c04353862b02a6415e82b8cda8c570a4404280e5204e40cc024808b0cb21dac38086a70556055c3159057179518ae148808501ca409c8198049011619643b587010d4e19dc0548101022644243158b79181e41b629f81c900d20e22315c08701ca0124315505f8522021c072804919ca05240a98c1b17ae18ac8a881132211244e14883450bca16342cb84811226051421d8a550bf62f5c66e842508ae294252ac597090216341a2843b0bca178c5308a5508ae10945e5505d81ca409c0428fdd8376429c5fa49138556244c08991091fba045c1ab8c1a9fbb2e4c5cc8457071b14fc1c64913852217ac2f485e3020a040422b801119ba07142fd81d912263f7409e449d8b2a0d145c485970626007404280e5204e40cc15e8049037a2e34045865d0e9a1c9c32d875b0cda195c3b4868b0bca178c6378bdf18ce12745fd905d076601e40898ffd18d617ec22b8b1b0a8a2b1a7fec08501ca409c5ef80491ff94176072902717f602145ef80490bd617a45c1813d022e2fc46358ffd82a62ef487b915118c30ab40af4bf18bca178c2fd8457126912760a28149177a31ac21285fb08ae12725c6c20522a52e2615e81bd010a03948139033009217941ca8399075a3ffc1cd8b8918de31841068bb501152e26179801d00420af40de808501ca409c8198049040a022c5c48bb519862f9c5c685fb052200a45f89075028a301a5f8c481068a16342f18597087644a45e24bb58cae1da431f914897130214072902720660af402482050116195c3b4863f1712052482c8cc097130214072902720660af402482050116195c3b486ed0c9617ac2f4813d1712301c5bc802f063601b420480db16e52e2610282bd010a0394813903300922e240a98bf119823ff45cb4b89840a0aac15e808501ca409c819804902ae2e245e28b75176a3ff6017907497130214072902720660af402482050116195c3b4863f010e18ac82c8be68c570a448a88117034e2e2215ec1bd068a0394813808500920f441e783c30d6a2fd4637862d19ca338c7ff8cbb0292054c5cc829118362f5c08b9150837b0d1404380510bca15a40de83c90786335c1cc830306ed06f60de80870bc615a42b18501010a039481390330092179482e862b1ffa0af41aa8351084a0bcc17c83991796051460742bda06617942f186f90df61d6c3a6865b0cde022c1028bfb17be31a40a283db177a0e6c0548425072a03b463382bd056e115c5304ffd8092039481380852066178c2b18501037a4174043856920be05246358ffd19bd417e315804901ca409c04290330bc6158c28081bd20ba021c2b48bfb18223ff610283df011612d433086ff1ff918ae02480e5204e021481985e30ac614040de905d0bca417c31583df096a3ff437c86fb0eb61d3432d866f011608145ef8c6b02a612cc5de841f015203a27fec0490bca178c1aa8351083e0be42598ffc8c5706f404385e30ad2158c280808501ca409c819862aa0bf01240729027010a40cc2f185630a0206f482e80870ad203ac315cc69040a18aa82ec5e50e121c2c3ad86df0df219841a8808b05e60be4102839918cd1bd625b84c6837b021c0728085037a2f948108be2837b021c2f185690ac6140404280e5204e40cc02485e5037a415482e8c05196205145e180a9084a0d5437a86f70ed21dac382867707b60f7c1cd84b5072a323c65782e108ae423c0b6505d810e0394810814718054156897909a837b021c2f185690ac6140402485e5037a12040aa821b196202a482a83510dea1bec3b4874d0e0a19bc1ef903701d141560038015228106f604380e5037a32d48108c9c837b021c2f185690ac61404024905d02a2415405481bca0bb179465884b707be1c243ad86f906a20bcc17c90c8a0ab056404380e5010a055c645d02117810d4e8558708837b01241a9408781ca021402485e3037a2f840438c7502a205546518bbf190a158c82580a90a0231f41e78353884a03a47c78354810f03940de85e50bce021c82a8c8b209615d463e83c906a631fa043c0e5204e06f462c8205010a2f8414890330092179404586590ed619dc3538701010e31f47cb8c7f2046412c64590578a7e413e0e4854d0711412e2f1915aa04708141488013002a041c1c281cc810f02140729027206606f462c82050092022c32d875b0df21794644808706a20bcc17c9110810f178c2808505010d200e21285fb14a906f604280e5204e40cc2f185e71946158c280851b0aea0f5481181ff037a05140a488030c5602140729027206607fc024808b0cb21dac33b8be9199a31945e382910152041c828845703ba426466348038bce15d42f2904b199a0f2c401504b8bce15d42f283cf07920d4c66d41bda04607fc2f385e3194603942ba85630a3614040de8085204e40cc2f28c0b0c560f241a98c0e8c5701243155023994603942f185630a3614040de8085204e40cc024912f20462fec6028c0b182a07ec0a883cf176e022c212910ea04706f48978ca301ca178c2b1851b0a02) (ReplayFast.packedGroup 6 0x3e5c3328c1b225e303c811853f071207241cd806903b201f45bc466581f603f4089815302aa03e404280e5204e40cc02485e50bc6045408b8a530c5643dc20f84b3096a05943328537010a0394813903300921ade35b81cc8ccb094c65d85570a7a1992529ca531735244e0898c0b022a045c5d68b911fea244c6174a65810a0394813903317f6448c5de4a1581f2021407290272066412c6058bc718ca32ac102902b185d19be07c8087010a039481390330092178c0de8a1d0cde055c5c4862d040e022c32b865b0ed21d6c345866d142a29945e88bc51829299650a80e5204e03e40de80850cde055c5c4862d040e021c50e90330bca115c5328f97181e189c5e54a6581f2021407290272066302c3138bc6942b021407290272066021c07c8a1d009206f43378157171218b4103808b0cb21dac35385e5022603f45328a151999299607e8113010a03948139033010e03e450e8049037a19bc0ab8b890c5a081c045865b0eb619b437c86590ed61a9c2f2845714ca3e5c6078bcb022a045c5d78b931fea07645f34a6588ae03ec07e85e90bc6179c6058bc7198e18ac08b9099090612441ea84c914c92e2604380e5010a055c81080f92096324a02dc64300b519be072808701f2287481381bd010a40cc0248151057a0a44102808b0cde19643b586770202000c04280e5204e40cc8a74a1d8bca28748968ccd22ba3fca50ed04b0ad233341e28cca8cdf044c072902701f206f40a882bd040a0a4404290330092179404586570cb21da43b587050d4e12743378ccd19ca285660a8f97022a045c66d8bb1172e14fc7fa81d9039119be15e829108ae155c2fd85e31119155e2f28ff0893b03e404380e5209615a46668c0b01d6332a15ec5e5195632d47cb8457195d06f685a845718d503e604280e5204e40cc02481bd057a03e45fa8bdf1712081c04540f9893a06f407290270bca155c07c866f14ba28540aa8c5f197628745dac53f195d28562f2855701f219bc52e85e314c2330c0de8345010a16542c681570c5a154428e8a5a8cdf155c07c8cc3093a012450a866f02aa44bc8a88bc28cdf155c66182bd037a02140729027206601240ab862d176a022c103866f01522ef25daca150aae2ed250ac55719860af40de80fb142a05543378cc08aaf330c24e81bd068a039481385e50b1a165c0ac81470292415462f8cbb143a2f0c21d8425195e14fc22b8af281f303e4661849d057a06f404280e5204e40cc0248fc91916022c82183450bca16342f185970876055c2ab862c9917330c24e8087010a039481390330cb21dac33b81030152322c5e14fc981f2330c24e82bd037a021407290272066012407f8fc9011619bc821c155203f317c1038cba8cdf03948138085009217940ab862d040e2ef4635842508ae18ac633866f07321d3417986fb069d3f2624e85e50bc6195c32d87690eb61a2c3368bb509020554897821b8436410c3154bb58cb61d6c33686570ed21a2c661808701ca021402485e302ae40846018bb5178b057c80f90f6976b330c2f28bd108ae2f2c1cc8bb506062f12661c49d057a06f404280e5204e40cc02480e302a2086c62f8cbb040e022c32c876b0e0228748298cae943b0214072902720660af4024849d037a32ec62f8207011617941cc8bb50606329a07cc49d037a0d1404280e5204e40cc02485e50b1a165c07e80f9198605640a28147029241545e1843b18be32ec212820715e614fc50e4cc3942a05540de8a150c5a05441a280e5204e17942c685e30b2e10ec6608557840e2ef4635842515e6155c57b4cc1942a054404380e520420af4042902720660124045865b0eb619b45e0862b084a327250ac113093a0af40de808501ca409c819804918be32ec6028207022a045c0458bab171619647fa876b1856076431286a7142930862f485e500ee01f400e804507320eda5f3c08501ca409c81981c5039205cc61b8c330a7e451224ec1bd093a2e862f3856c971306f404285e520ba0e645da830317cd2df61cd839494a72ef45ba8bb91fea244e0b98fc88c570124074449d810a03948139033057a01240de8b8d0116127432b87690c7e0394813804914a6308224ec1bd1712417404280e5204e40cc15e8049171a022c32c876b0d4e0a4431581c503b21272315c1bd010a03948139033057a01245c6808b0cae1da431f86b6893b12740de8b8920ba0a4404280e5204e40cc15e8049037a2e3404586590ed619dc32b87690c7e015c0018029005a04045fb8ba116f912760de8b8920ba0a4404280e5204e40cc15e8049171a022c32d875b0df219643b587010d4e19dc0a28149093a18ac6608bd119ca336c17b80a90a7e04040e48389022607641cd806900fa2e5a315c04914aa17ec6618cdd17ae0bdc8a1449d829205140de8b8920ba0a4404280e5204e40cc15e8049171a022c32c876b0cee189424e8027008e01143158a550bf633745eb8c3705f202a40b980168c572f445d88b9701520464080449d829205140de8b8920ba0a4404280e5204e40cc15e8049171a022c32c876b0e021a9c33b849d02de07348ab82911226295417c9056893b05240a281bd17124174148849d010a03948139033057a01245c6808b0cb21dac33b80250142041c3158a5508ae415e2fd8cdc8c5706f45c4905d0522021407290272066)))) (q (q (q (ReplayFast.packedGroup 6 0x16c0a380550132021c1bd829119620da4655437b81ca015404c8087204e3e521abd04b18fa15a466540f9810e01540468099213203e466b8369198d03e6043805b0292115c6668055013205241b48cde810f016c0a48147028a015404c808d01ca409c2f2858d0bc6165c1a2843b01f2021c1ab837b052229745288a61071614fc2fd837d06fe2f421c5cce5084a2f5a1bdc5970b1a0d1421d85e5196a2f0c65d8cb1171610947ff8bb515e50d5e2cb858d068a10ec2f285e318be2ef46358c6f084a17ec57b408781f2165c02d81490b1a05141a2843b028e015404c808d01ca409c10d835706f60a441bf808706f90dfe1bf838b172e3ffc66f438b8bc6200a1bfcb991ffe338a1beccdd19b617ec52a408781ca409c02a808d0132016c0a4821b028e0dec148814506ae02a407c8081010a40cc17c845719ca14fc0438c3286f732d46588b8b08ae1b721abcb7d16ea3ffc5e7421b98d62e0c63484571ffe319a07cc59700b605242c68145068a10ec0a380550132025c07290270bca277c07c821b06f615a4882835719090dee2f28cb119be0a441abc42514a1086e02a809700b60524046821b057b15a45c38c851ffe2f5210dc05b00aa05241a28099011a01442f28cdf172a115c66b839507620dda07ccc590ad231a202dc055012e02540728bff00b64084601405b80aa02540468b79013230447ff8c0f01ca409c5fd805b183614fc2f28c0501f20a4417b8a5d180e0dfc1d98a4c81f3015404a808d16f202646088fff181e03948138bfb00b6306c29f8081010a40cc6028357052230540a98bb701522fdc043c049005a05cc86c81cc80b7015404a8ff880ab039404285e501f201545f48f972096417202ac0f9010e021407290272066012402a805b028a051c0a48a9b143a022c32c876b0cee1a9c380821b2096179410d8f97057a01a433080a9020e0a44657853f071a0e2c00a854d038d01a65eb806919750af62f285e318be42d46358c6f0bf614d458d421b978e3194655806981520a44083405b80aa03e404280e5204e40cc02485e50bc6086c0aa81531536016c15e80691f2e0dec1be86770ed619640458b9b13660a445308a5d1722155460d437d82060414054829117850dee07280f902aa2a6c04290272066012450a837b01150af602d821b02a6055402a80f9010a03948139033009217942f182bd093a19347cb8b9b136602a41488a6114ba041c2aa86791836155c3ad811707820df43148b9919c629248128c368c9b334c60586b5078e045c84c449d857a016c07280f90436055454d815300aa021481390330092179404586570cb21da43b5863f0cee1a9c380849d0c9a3e5c33080a9020e0a44657915f071919865e18bcb20460e32326ccab0522244a15ec05b01ca03e410d81551536054c8138a1514c9016e07280f90436055454d9027209631940348cab0522016a10dc0e5204e0af410d80f9153618b410380872042317215ec21b01ca021c07c8a1d00aa021481390330092022c15e90210c5a198432685e51f2e021407290272066012404586590ed61c0432b87690c7e0154337838d192919be024915e8cc303e4649464d81ca409c62e42bd8cb21dac38086a70cee40cc2f282bd020a040c009864d052232ac65d8f97071a32ba326c65d0e9a1c9c62f8c6517f631ac63785fb093212dc64042bd8bca044c15e849d0c9a32ac6028f97022a045c6578bab171614fc021838b073601e2326c5e50bc60a444898a6114ba3e5c2fd864c893b306c65d8bb305220764083801103890af62f285e318be31ac63785fb1199086e072808701f2287404290272066012424e8b890e16054436f8a9b01f71984045405581f2021c04280e5204e40cc02485e500aa051c0a482bd153606f450e808b0cb21dac33b86a70e0203ec10d8f970cde0a445d68cdb0bf614dc7c24bad85222e3629f9023209d2df65e88457179519be67284570aad086e0d38c9281f702140729027206603e402a8147153601240438149143a022c32b87690e0a17948258569199a332c22b83db16fa331a02ac0f901ca1794337815502a6015454d821b171a01a47cb904b13660a445cd8b9101f52e6e5eb83cd17952e46024915080d3054c0aa80f9010a039481390330092302c5e38069015241325c6d02718ca412c50a4a9b953608141038cab209632ea54dd02718be31948258b8c84370154337815302aa03e404280e5204e40cc02485e5011619643b586770d4e01a47cb904b06f6086c08080110152073481a8bd6843719bc02a837b0cb61d6c33686570ed21a2c0aa84810bca178c07f8291043630121bdc65b0eb619b432b87690d160554072902718be3ff45fd4069978e319465580a921f9015607e80690112016c02a80fb9536306a02ac0e5204e03e450a808901fa044c04290330092045408b80fb078e0f3484c8baf17263fd461881d9005a05cc0e286a90eb6190c02a40fb822e022407d80fd0aae2ecc5cc83c107060dec0ec8ce3149a072461b90250d52294e3ad8628942b42d41e68c6e80b703e404280e5204e40cc024904b18ca244c354875b00b501a6337815302aa03948138a1500d219965c6901e80d319bc0aa8153142a03f408980f9010a039481390330092179404586570cb2196c3b4876b0eb618fc34586770d4e1c043368a651226) (ReplayFast.packedGroup 6 0x17ec25b8b1082af0dec03085e30ad2158c280815718960134104838b179602a412b86b502ee44d40ce46b5a1c6319a29ac2570152082402685e50bc60a440bb89e113da06742488be10d410e2e66b8345028a054c6078bb319b625bc37a4157a1c6055a0dec9f5093a03f447e41578b3216341c582790bc6158c280856906f601845c88157029206f429a82910d6a2eec6268bf9009602a41e0809d011619643b586770202044c483c21f18411ad60a480550d6a095c5ea8b3a8d6b05dc02685e30ac614042b485e90bca12744f489e1033a0edc1c186a10e52197c0458367176114d60a4806118d22fec61c8bbd07820274026825714c906f62f585e9077604f40de8291093a1ad412b8c4d17f214d45bf46b5976e2f3c29a8b74837b31a45fd8c3917062ef41cf811704ae24020abc5990b1a0e2c13c856906f60d1402a85e902ae1ad448389f51f0606f45e88291093a0dcc1db49078ad2059c1108c208d6b17a452483bb0d6a0a4424e8bd104ae284a35ac5e518d230e45c181bd073e095c501438ba1c6054c2b4814506f60d140308b910716155c1488527120e313c0bb86b4920f05142f585e708ae27d40d682ea8d6b01340a981450bc6158c2808569209230545da8cde8aaf179c2f484c90bca178c6348bfb037a31ac25b8a1916220ae452b4535822e0e7c48645278bce17a426480550bca3e0c5b58b67168612dc52b449d8bca27a44f0838113b50e2e0a985690bce17a40a284c90b3216340798271035a01547c18b6b169a0a44528437b86f60dfe02a8a7486f7163486185950a4e16642f1837f189633748438a3321863374843858d0b2a149c2f585e90bca178c0a2815319b617ec1bd8b17052203f46338943221a04f21bfd0c30ca216342ca85270d6a418403085eb0bd21664536827906fe05241c5849d037244340e981d7027a07640b785350aae311c5dd8bf9143a307417c80a9022e00cc047801714a601aa2abc257178e2edc5ba850f011e27f229ac5352102334429ac5e513ce286c07e8906893b16342ca8527122612746238c3918a60a4429f8556871716342ca85270bd617a42f28c5517ae334c12b8ce90a12279c50d911301fa443409e890686ff16642c68a6d04f2430c1bf85350716074a536c58d218617ac2cc85e7028a054c53681ad04e20bac5d689f4946709e45e5825713ce28bc14882b118ce44ec4fd449d84ae12741488bbc92272a6c1488912936701545a682911365284e5ed89f48a6b28cc635438b87162f44563438b8b1a165429385e5071631546238c4f18a6115c2828a1a8717165c2c6843b0bca14d450d8a1319a20e2c669453588ae3394668853491fb178c48588fd056223fa536c58d0b2a149c02a85e50bc62d245b88b611f0629b45b54ac7843a27d2529ca530c9d29262f483bb0bca178c5be8bcf16ea0e7c5248ac70572280a5f3d07300dd2f86394867101d92f560d68bc097a3115c5be8257189d29d653a8b58893b095c5e38bd7172a12724d9c05516922cec4d98b70978b05c40ca4b938bf6288254dcc6f0b2a16346328527172614d629a8a2c94eb06b46474a5b8b32163413c80550bca2d2459d8b591f062a6a2aacce50bd2179c52d437f8522178c1bf853f14ea17ec2aa437f8b1a16542938cd319ca115c1bf4a5b8992338c2f2829114c2295c25b8c1a86ff17941488a6106fe296a5e1c1ad04e12ed604e89fc9767335c04e8c0e976301545a1809d16cd28ce63785950b1a31942938b9314652e465c882050406310a5c8cb9118bd2ebe129805513ea3e0c0d68c95175b115c64e41c5838a00440bb81071896115c6274bab85a2057a5cacb9517ad2e6e1f4857497330da42ba42fd84ae3fda0e1c1c305fa31625cac53f17792e4e637850f18712e461048c38971b405431f4b8b81163f5c32b4b8985a228f24faca4713e92bce16889f495370a4412b89e094e3074c62f4a6d8bf6143c58b4a618bca178c14885fb14c129462f285e314c2295c2458a5094cb40f40454a5d84063fda52ac11717e11c063b5870092df17941e283c112dd015e024808b0cae1da431f8057000a27f250ecc39221a2dfa1bfc37f18a928561cd83da9403022c81f80e893bf022c32b865b0ed21d6c31f86f922be0d3a4d9c257122714fc4f446dd8cee1a9c38086dc90070f542ba4727855617ac2f38c7d0292302c17682d1148518a603086288dbb0a4410280611719198612b91368c9b193402d8c648c9b0d141e4805b18cd18b60ff8209187518a605482572149155e2828a6c8aab313c67285950b1a3334293849d8a1e29b21c6c1cd002204021bfc50919d10df63168cba86f733742ca858d0bc6149c8438a7086af42ac35442d38782012417c835081f3179c2ba40e5972607d4043c1dd05a502160eb802300d317941cc405b8b2a16342f19027217901560428055012e023404c805b17c22ddc5f78fff0ad2417202dc0550132023404b80e50bca016c0a38149010e426407c835706f601a465a8cdb19ca0a44500406986f603e402a808d0132021c84c805b028e17942f1837d14ba298403485fb176901a62f180f90bca0df453080e500aa025c04c808706ae016c671806914a2122c2628a5680d302140729027206603e402d8145028e0dec02a80970132021c1ab80690cf21d6c3368bd70152012420f80e886fb)) (q (ReplayFast.packedGroup 6 0x396025804d1775021e07b81bb029601542f285e316922d945a18b3b009a08240328257010e2dc41e6853f169a074c88681d9168e2cdc047803317ce0e040a78a210bf62daa043c065009a01542b48b6717620f04045865b0eb61a74043819d02de05dc0eb8b4c810f178c088404180aa04f40208b3f03562f8a020c13d00aa021c020813d204e17ac0728157043606ac0f88c9502920a442f28c71193a115c4b181db1851086e0ab829101ca010409e9027043601545a885eb0bca2d1c0f8837e843701547c44157827a409c02a8b4d03563172072c13d0352039207cc0230685039602a81a716a90106020813d00aa021e5ac81ab191d01062f385eb02ae0bb409e902700aa01045b28c0f01ca00f481385eb01f207c4293404182ae328c09e81570bce17ac17683df204e070c81985e3209613e42b1808704360a4402081a3035627d40f8838b09fa149c15e853517fe02445bc45358136023c5c3452787ca01ea27ec3c907061c9a1c5c04f19250af604586570ed2192c15e8bff184a2e1c08b803303c201aa15ed08d20a101062f485e5007e00f4837804116e60ef448789110702243210dcc5917f61934632809b009e2752043c5e30ac60f542f385eb05da409c0438067034627d422b821b057a305414882d10716290a27cc15701f10f7e81380550bca2d345a88b4305220b445218a3d01f20e2e1c083e5146d055e09e805509fa04f402a838b02ae04f481390330352409c33280550b0a16545b88b4d079a14fc14887d50dba1dac32c874901162ec41ef8b6116de0d8c5ae84f9168e13d453343df879a01542ae850516dd055e09e805509fa04f42f181570ac614048258569204e40cc2f2852718ce335c5d98cc7040a013c1e1808b0cae196c3b4875b0e0a1be41ef903706a9149e09e85e30ac614048258569204e40cc0d48055169a2ec45b38b61040a0f0402782f920d1055e09e805502ae13f60d48b5882af04f402a8157071706a45b24157827a055c0d4838a82af04f48138569035201545a682910a4d04f609e8157194603e402a8b3f06d6430a09ec157027a32bc2aa8ca3029232d422b805516b216142ca80f906e2329c27e8535185631d42f585e518be07c40ed899b09ea32e22aac13d02ae328c63a8c050136310c0fe804d0bc630ac0b885630a02065c34c87690d5e08540ec81db14e114d61b5805a893b178c24e82b1140d0dfe0ed8962827b055c09e8ca2837b01340cb416b8bd607e40e9413d82ae04f40eb81bd02de18b42cc858d0bc6179c0a2856304f214041bd8149028a01545a48f8316d62cec0268a47032e02a412b816a837b179c0ab813d03ae05bc2ca858d0bc6158c0de837f00aa2d245a19097009a0b4487541bd80aa16542c685e706fe2d4209ec1570b3216342f185630a0204f46258c67037a05140a48279179614d466d41bd98ce05dc0268c7f181e0b4404d90ea827b178c2b181570b3216342f3813d028a052413c81bd14b60dee1ba8574837b05240a285010c5a30e46358bbd009a115c0548257148e05ac0cd413d8bc6158c0ab85eb0b3216542c685e705da04f40a98279037a0a441bd837fa18215d21bdc05516922d445a18b3b05a2095c4ec41bd82a618b462c8c3917f62ef402682d10136095c311413d8bce17ac0ab82ed06f606f41488575027a1554627845706fd06f62f385eb02ae0bb461c813d0379165e04f83c5011503966338c7f0bd603920e2c65d011504f602685e70bd6055c176862d00c20dec043813d052215541bf8457182a0b4404d8a430706022c32c876b0cee1a9c0e281db18650dfe2f385eb05da16142f28595147a0b441b884fd180e2fdc1bf8c188aab16142f28595190a115c1b88c7909fa3094644837f89ea296209ec0670bce17ac17683d50c5a018462c8bfb18d6086c04d8af30796022c129865b0eb61a741b58c6c810f17ac2f481f5027a0dfc14885550b2e115c60a8087172d165e2f28a3d12c60b440ee8b788aab17945ff8b87190a045c22b890e86ff179462c8b8317f631ac08b82d108ae24621bdc0550bca2d345a88b431f060a445c441bd8bce17a426485e518b22fec6358c6905a2115c25b8a9682af055c5f281bd21c63f720decbdd041201345f680650bc615a42b18bef0a020f041bd910d03ae2ddc0b781bc86f72fb42b48bef0782178c2b1850121862f7402a8b3f0b3216542cb837f012602745bb8bd9007a0dec0a2855486ff0824026900282af055c1bf4555825a02ec1ad818300490dee2b48906837b024c4fe415782ae01545b281ad1929055e0ab865106f617ac2f485990b1a06f413c855502921ad4886813d11fa0dac03080550bca2d2459d8b7116862d1c59b804d04ae0f340198117011e242483a8381120523f60ab8ba08d6b16642c681bd04f2055c1bd89b306d62e822abc04d223115562cc858d037a09e40ab837b17420dac02a85e50bc62d2459d8b711f062dac12b8b92837b055c1bd814502a606f41b5838b80aa17ac2f48b711f062dac5a18a61169a443409e8a55166d06f60a9814502ae19441bd83450bd617a42f3838b0d6a155488683bb027a06b41758baf037915560308557052215546728c1519be0f3429f86dd013a1dac32c87d50115155622b8a610aa91ad62cc858d17850e2e2f385e9099201542f285e316e23e0c5b58b671686) (ReplayFast.packedGroup 6 0xfc6e5458580c60a440e686ad0e52194c173800300d5085e0ff82168abb044c6c681191b9602b406c823d1cc600cc0c445558aaa065e0bb806303fe390c0ed8197038d15560bb806303fe0a440e686ad0e5219f42aa81050d4e1dac346865902ee018c02681ff032e076c0a98e631d72026c16890ec8aab05dc089907103b2065a10bc09b042d065e353876b0d621aa43ad869d009a07fc0cb8555013e026c7478e9306d61424744455583fe085229fc1dd03b63642173c06305220b9c08044f99d86391c1bec1451cd20b4404d829103fe0df21c6c0630d221a343a6876b0d5619dc1c6437d80c63a6c0b981db0d4a0732177d0450d4d05960b282ef1db23c2477a837d1c9d12760fe909486fb018417ec1fd05fa3ab47a3809f03b63d1483e836b0a123cfa17ec17706f90bbe1778e4b1d8e3bac7098061052208240bb81cd0d521d6c33683dc85df07fc08882ef05fa38346cd825706473a84048804d02e2079c7c9819485fb07fc031817705fa37ec6ba8291039a1a9c3b586b103ba024410a42fd84ae05dc031804d03fe0bf46c081dd14490bf612b817700c601340ff829106450bbe0ff8ec31c8e38246ca80630522012c054809103ba072435386ad0ed61ca432c867d0116040408b8e6902923b942cb83cf1dc60dac76e411183fe0e0402682fd1c923834030825705de39bc04d837506da3c047508efd1df205c41e1811085df0bbc04f83751df90bbe0548061009a0e2c35086990e521da432f86710cfa1abc04580ed093a044c081848f05dd0e2e0268bc51d410bf60ff82fd1bf6095c0bb8063009a3fdc34e875b0d52071c0ed8e4285fb05dc031804d03fe0a440e686a90d4e1ab43ad876b0e521a74358867d0716027c17e8177009a07fc7168e3106d6065c2848e2487170a4402681ff1fee095c1c58dfd1c060b44809438b871612767fd907087bb013412b90f68703391c1c0809f06ea3b8a1c0ce0901523b0c148806303fe0e0408981010cf61d3435584f8870307fc83884fd03b2424a10bc2d1042d05960b28ed91e12393c77a8d3f012e05dc030837d83fa4254174c1db1d590b062cb83c5096e195c3b4870507b905961be8ec71d8634b47238e0903fe018c1488049012e02a424e81070202114c1c08e6905a20ba4772853f0d521a9c3ad876b0cda1a3436c862b02ca0b0420f84b50bf212ca29fc0970092018c0ff81cd000a014c29ac6430eb61acc8a342e98152018c1748b9c8703044c03181ff09fa0e04293c1491dc90e06353876b0db219641c044fd80c613e60e681731d350ba635486a70eb61dac336865905d203a224ec09700920a4403181ff0cf219ec3ad874d0c861aac35b43df8092014a1c2c09700920a440ff90f70cd21da431f804900c6411c39486ad0d6d0df6026820906fa095c6fd8e131a1238340308097052205dc0e686a90d4e1d6c3b586430cb21ac41c28e2f0292451c6fe438b80c2044c0968101014a36da1c2c0970116165c1e78e2d1c4a0d8c82c8e2086fb08241be8d0f1c96402c6fd437d84120134030837d04123bac706900b1a650e0604b804903fe022c2cb84931dc60b0416784c502d90d26179834906ff107c28083611e1d0df6148817706470734354875b0d3a3fda177c1491dfd0ba6247808a85cf073415ed0e90cf507d6104804d22aa3fdc34e875b0db5070e17785ef05cd06ee767816b84ae386209ec223059903961f283b6810f1da433a404181ca325404381430081021e0728c8f0082021c072806501ee16642c6814b04e606ec2f385eb05d227d41c1813d204e070c0b581c318e2300c025809b05a240bc477416b80ca052c5db8bbf06460b4415e413d8082021c09e40e58082050c020808701ca01545b281ab189630c40b88caf0c5a052c5e5804b04ae065434c87690d5e16642c6827918fe03dc0dd85eb0bce0bb4607809b05a2276410981bf03b24272072c1f50356050c0a580e500ca178c09e8c43180a31d465c8c2b03fa026c0b8814f196a1fbc4fe85010a0e158c1be413d8bce17ac176814b01ca16642c6827903ea019407b81bb0c5a27d41c1838507020c8c0b58bff17f22fdc12b8c45227a1a84394865f0c5e022c048911f014604f20b5c62d029603940b590cd06fe026c168808b11de195c0ec876920e21a2c089815e82d714d40b5838b05a24234477438b970e309462c81e100662f9a1bfc0e518762e94612911b02e2401c10d432382962edc5df8bb901360b4447781d903b6074c5de41f580ca03dc0dd814b00aa17ac2cc858d0bce2d645a88b3b028607fc02582ed212e2d0c0fa82d103a6409c0ec827911de0e0c57942bda04e013c3f48bc720962e520fac065029601545a8909716762d0c02582d103ea2ce4051814f16d60f2c04586570cb61da43ad868b0cda059407380e904a6120c4fa41f580aa2d345a885eb219a2cdc0fa81dd0a7a41ea10dc0a301cd021e02a8087034e06a45aa415780420d0a09ec037002d021e020814300aa29d48718041029616642c68279010e06b41ba85eb0bce0bac020814b0b32163413c8b91192a16542cc818313ea052c07280f7037617a40328383070a0e0462e8bc102ae04f41dd83b7219a00f461f81771fee1a84394865f0c5e0c8c01280a1002e086c5cf803717ed086e8658c9882af095c61f413d893a27ba088c50913f9))) (q (q (ReplayFast.packedGroup 6 0x15d236cce630d5f05dc34fc1fb03b6065a27cc03d00c60b3c27c81d920e201ec23f82a1027518b632590050c85179e0bb853583f6065a1c5d0ab219d0e1608a802b00a50e06831864686af05cc01681c706ae0f7a0e4c16303910df6019817300d643940e341c99cd2026c0e44307891e03a20e4c1fb03923a6a182c307060a1682191c3df1322190a174c6c30d710afe0fd81c983b605cc0cbd093038d058e0a3808a82231a5c354408b811607240888e4b1dd63c240bb82050522094c15f4111811607240b18111032e366a161c4df0049065e129819684ef4244035419783fa0c8a0b1c1c902ee07f4088808b04a6058c6c081dd038e1aa4858864a82c705dc0fe8277039a071c14881dd1b5504460e4808b04a60df408881c90116065c7248ef51a6601841748e6f05a219346ec825315fa38340218ef5012e07f402681531dfe0e2c168869f1326406c32b91251f221abc1618217091a0764804816285d307f404b814504a644dc7064197839207f4088808b04a605dc0cb83810c961a6c83c82e9038d0e060bb806303fa0134129864b0d361a7c4c990790cae44940e681c7052207646878e3f012e14d41688afd1b7e0b0c6fd8f911fea044c0b1848d02a6396a0cbc17703fa094c0cb8d3f0c961a6c4c990790c8e071c0ec90310bce37a20cbc253028a05dc0fe864b0d36264c83c81cd0522343c6fd8097208d04460e4808b04a60df408881c90116094c0cb8e6f1dea026c0fe8ea102e2065480d86af0d81065e1c081971c9d0e060bb81fd0c961a6c83c81cd038e0a4417441118392022c129811106fb3c247258eeb040a0a440bb82bf839a09de35490b1032909be137859304ed044615f8ef5028a044217ed06506a10afe0e481fd0116094c0bb864b0d3641e40e681c703b60afc1488e42857f018c17e41c99c8e3b647618ec70522081415f8d9503ba024484981c8857f391c76c8ec3040a0a44763808b04a60df469683811cd20b4415f862d0db10e067238385028a38221bece471db23b0c763837d07010b0604f82c089f307ec27c4585840a161236bc05f17cd1b2e02689fc8c63013c31842e7840a0b9a363c09907b103ae1e280ea8577120415d46c183fe451a314c2090c511ade05290ba8d6b017c87d46b1840641f202cc04900b104060308100832b01340ca406f80be01ba0e5c0630395071e03181c682070184081410780c2041a1a8c04f06a101ae02f806a871301941c4434f809e0d3a1aac04f06a904160308104833301340cc419d809a06720cdc04d033503b602580ec81d3012c074438780ca0e1a036c05f00d9073603181cc8393018c0e446ad8ec61d5a353c7630e311a963b186c68d031db434046a18eb61cf234bc75b0d2d199e3ad86668d3b1da483f46218ed2188234cc6eb0dd11a5637586d68d231bac36046898dd61a22343c7330e6119f639987208cf71ccc38946778e661a1a33ac7510e8d19b63a887368c671dc431946698dbe1d02332c6df0e55197e36f870a8cbb1b7c379465b8e521d3a32cc7290e7d195e3a686908c4b1dac31246538ed61bba328c76b0d2916063ac85808c671d4c2c040178c66005a317c62f002d189631280168c43188400b4053812a0124029464d8092025c015811500a5192e0268a5c8c8702a4073c04b01cd188e02291088c1b178c365460b8b463e7a27dc5a509f509362d4824c849f16a412746098bc6182a2f0c5e30c1115562f1860c88cf179423344698bca11a2235c5e508d511962f2846489ff169427f441d8b4e1072125c5a9049509462d48250849316a4124449d8b4617820b2c05516dd022e0b2808b093a3b6227cc6a5038d12760a28e811dea3c241748e4f013605dc030849c80a74404029408b89f205942aa8e4b1a723b1c7758061052201241048177039a1a9c356876b0e52196433e81451ce6025404585fb1bb602b407a81531e2e0f3c21a8f0e8bf7018405281150201155627c81650aaa39247618d3300c201340a28e6f05a2188c6ec80ad03fe03d42fd802d1d41188e04b8115220242a22fdc097086a10c477c8eff079e1c0a2aac4f902ca15542fd804d0c46343c71f85351b7e02b407a81531cb6025c03181ff13aa0f3c21a8e528a6b025c0ff85352151188e0bb804d00c607fc14881cd0d4e1dac32c86b10c86188c05680f502a6192c04b808b0c9a0b4474883cf086a3a22326c1ff0431192e0a981ff1a36352404d808b079e10d46a1464383fe018c0bb8291039a1aa43ad8643009a029417381151a36025c845462383fe018c0bb8291039a1a9c3b586b119fe452c6e545fb80c607fc6968e471cd2025c14882d10bf6375405680f502a63b94311862d8ed61a9c27e46238092196404583cf086a3b722fdc115071a057a2f3c097215115560a2816489f3059427c8e4b1d8e3bac104806102ee0a440e686a70ed61964354875b0d3a0514739804d20b63c642848f0f06d63c5404e808b078a054c78b44f982ca13e42aa814503fe39bc04d8e4900c201347508f0102e2054c77f855d13fa14241b68ef88abb0f141e78efd06d63be22aac1ff00c605dc0a285550aba360471f81dd038e1a9c3b586b1042d165e05080ad05ce16562ca8117022a359a2cacd8d0232372a2aec1770a7e07fc0318291039a1a9c3b586b10d521d6c34b82171b1a02442c281190aba) (ReplayFast.packedGroup 6 0x414173838d076a34fc0f28584876b080c0cb81ad1d510e36033820302ee044c08b85951a363a0401f8291039a1aa4820869707ba37f42cb80d91cc608f401981e103110b9e101816b82ee1c2c38c820302ee0a440e686a9216205140d681bb0c9504160e5820302ee018c026816b076a0b9c69f8d1b0522155c1c681cd1a12058435590792002442c082848502a63522173c1cb01161c64101817700c6013414882e70aae073405086a920f242c488584fd035a192c83b82530dd203d41b584390e2513f60d68e18876b05ac0e583b51a7e155c38243b582d6072c1da8dab0aae13f21dac16b0396022c0d683b5025a3c6c0bb82e7014a37820b5c08b0396080c0bb8063009a05ac69f8291039a1aa483c904122160f7468481531a921c9e1e283d31a8e1c962b48d4c82d705ac390c1ad1b4905ae089820302ee018c026907103b2071c83c910b02d61c660d68f1a82d705dc101811320e207640e386a9216200f403c816b0766080c0d68ea91e663c8c27a803b022105ae0b581530e2706b479883c51e5d05ae32581ad02d51c2e69f8291039a1aa482083dd0e0b051468443b58396080c0bb808b076a36ac2b5c291039a1aa482083dd09fb05146ba43b5840605dc83881d9038e1aa48208145035a3c6c1ee8e1883bf044c83880771a36010c08a8cfe8397391c76181df1a5a072c6ca83b509fa023401483df0c8242140f2806a8a4f15ac2fb44fd822e051c73443b583be34b40e58d95011a3b0c7238ed9076a391c76181df1a5a072c6ca808d0052022c1ef81171cd23b64102808d0092018431f869d09fa3b8c2b48ee707a6149a27ec3c50a4d072e04581df1a5a391c76184fd1cd202540e583b51db21c140168e9a8e0b02541ef863f0c8a40b4043865702c2054470480a90c56040c24181551dc918160f18356893311ec2fb43b5876a18fc1ef8003000a0b9a1dac291040a021c8578705002207320e5c095022604546ea8e9b008605cc016807700f20f7c0ec81ef0c7e0d5c81690af0e4a0224102820703963b6477380fd043a05540a88ee51c12190c80e8c4b189217e430284990bee12dc1da8ee28e0b0a4408044fd9c8e3b0c0ef84fd028e3b6227ecd2d1d3600b4102829109fa1bae35490ab00b1077e0ef8ece822305cc0e3811103151ac6089821f20e10df606d80e10162092213bc2f5069d077e0d6808a804f080c358907703b2264c03b8647004e01620e4c16100da42143464163a15a0582045c08b03be058c77581471b3e3b1c1018e4b1ce6045c0478ea5032f07841be416383be07240b18277013639240bb81fd1b0207740cb453f82a238321a6c22905290d260bb804d07be18fc816901b0d3a1884315907705e6107c1a686ea84ef026c1a48d9b022e09dc0198ea086ff0e9c036427783fa3a840f38276869305dc04d853e82c7022c0b182c1828e39ba0e4c1c91d85077e04582c103be3b1c7258eeb1a72051c739837f06923c5234fc2410d761b8c16a4349812a1c1434f806101520d22382c20302ee009c0178f0b076601ec0ec81c70d5f0e2c3544349840605dc02683df0c7e40b480d869d0c4203a41a4907686ff02541bf869f82a2384a1bfc0a900c20dfc0178f0b0d3e18fc867469f84060134816901b0d3a03a483b83c3083e14043778f0e86ff080c0bb804d07be18fc816901b0d3a1884074907707860bcc1bf41df8582022c0ef8ec31c9234cc0fe8061012e054470680a91d4201340b88ba3005a18fc3208625205a406c17980e9037a107c1a5850106c23be22f3c139076a01e20efc1c902c6077c2f3455d8bde15d2160c37501160b047638f150aba392c0308eeb0406013401e81471ce6027434f81d900f60e6c34e870502aa0f6425b8f168d3f080c0bb804d038e41e4885855d82aa0f1478b4367884a03b2160c08b05823b0c77e809f1c9201840fe804d007a3c04750836703b201ec1cd8b8b0aba055477f436782e207f410a86b30d2e42c40de85091df20d9c77b803b09ea062a160c2c11c8e39640bb809f0d3e390a160c0510581179e04d85e68583022c0e4816305821c2c04d86af1a451bce1e286f28e17010c1ba809b02ee01340fd80630e261c6404d870b07861abc1b68eb08e330f141e7836d1e9d1c4e7c8869d222a1c140e381d903b601ec50a8eb68e1705547ae44898912121437cc0e9222e040a379c1551a9114d66f983c502aa37d227cc25304ce18b468443c782a23422160c17703f60b040ef81c68583026c0bb804d03f6018c35486ab20f242c480086572216065483b825305820f1c67f8115014a0584081815f090a0b3c1668d490c0e35342838d4a878f07ec35490b120ee0dac1e38ebb0a123ac21e3c09b0d5d0b060bb81fb0d5242c40ca8253009a026c031907922161aac32b82c119fe351c08a83c5078e057c6a48d4d059e1bca160c17703f61aa4858819504a641dc04d8159009a018c01e84f90a6a07640ed807b1d763adc1cd850705823af475c86f38c0e0b32377c30106c11bae28083611b59058e0e48163012e077c2f342bd82020af40e643f1a1560f7a063c0c507e2031a36cc5a90b460a321f8c9bd07e20bf631986b882c707240fd81631a361b64041809f1d1e0dc41b58e851d263a2417a850905fa41da374cf330a123c9a36fc2f506a11b762af8d4c8a7f14fc29a46db87ca)) (q (ReplayFast.packedGroup 6 0x31c0b5808d012a02040e580271b1a01fc0bb856a80ff051c6d54027818e05ac04c809500fe072c04581110312051c74780430bce303402a81511bfa398c054802d03ca009a0c4c1110086031c0b58099012a01540e581770102022c0dd8e81181a3a3c14885e7039a1aa4820869707ba37f4056818903cb04dc2934189808601dc06c8e6303b208f40168188837705dc818812d03b207bc0e386a9208242c43258253028a079411f81bb1e3508fe170816d0db2130a0f2cf4507ba38b2088c0c702d6072c088809500fe02040a38dcb005602940a88dfd03ca18fc02c41e582ee0134816901b0c4203a483b82f3083e0d2c28081e4804f009c0a88dfc804f05dc0268059004e18fc280902d0c4203a4179841f069607961b08e888223031c0b58095039605dc04081111d02372c148802b047d0446063816b03960444045418d85ca0b7c2fb4111828a020404c81e5031a0294015825b1c3e3ab40bb807f010201347a38111003a011479d80590c7e40b480d862101d241dc17a841f05cd04466568055022204d409985268223020403b807903b20ecc08884f51e75096e0bb8291047f1bac0e6418d9bd206346db41e582ee3d1414881cd0d5241041ee81451c5905ae04581e5018e072c045816b04b634ec0a88d09028e346c04e8d4701520b6c27c823e84b7051c0d68e79013a0dd4797425583de04dc838423f859a05542fc8d49047e4104074842506d2350a11fc08301021d2c2b486dc82d705ac0e580c70102022c11f8d1b013a351c0bb8d3f0522073435490b120ee352c2838724847f06b478d817701020a440e686a92162020483b8e79013a1ba41b58f2e82d7022c0e580c7010205aa0c6c2570c59031e0e580c7031a0af4724823f04aa366c01483df0c82421412d806b0a9a01b212dc117058109566ec81511c1a02a4030804d00863a840b8802d17460c8c31f86410c8a096c12a902d010e1884328865701d20fd41ab810302aa051c77f8e6f090605821abc11300ee07640c4818b0486134417e423f80560f7c32087af1c9202947508357018a08fc29f802b07be191432b863f010e40b405282ab01d2040408182950daa051c33e8e6f1eca05821abc11505810af606381cb031a0af40454349886a03d215ecef5057a3922183c8ed03290af610486611c1a01840268ea11e0205c45d1863f20361a740de85071e06054c77f83c50ad23bf20efc58f0939065e1188248831b031c0458d33020b06b477740c78396022c0828197018e390c1018063009a2e8c31f869d03be055472d40c7818e05440a3817704061abc0e3830700c601340c6863f0c8a1a7432b81551cc60af470183d71d710c1e1018063005a07846ba80a9069106365d183df00523642063c1470406013403190cf0c7e1a740bb90af038e07643228657203601543258253031a39e418380c71bc10c1e0a8804300ee044c0af82cf059a05543088438831b433c31f901b0c96094c101907702ee42bc0e381d90c8a195c32086530ca21ebc02680630d3a021c816805505b6054416681550c2210e41ab802b060e044c08a818d1cc50c1e0528103018e37f41838e90831b12240ec807700fa01141cd84ff031912260638e92831b02940bb818d018a061c49e418d822a063474244399fea04e409b81130bee30345e48cd907af0584054848886af37dc29a85070ad237e20cbc105032e072c1ab8d81040605dc35781c703c2390a1abce4f07ae38fc101817706ae10e431f8645203642bc32b864b18c2073221ccba31c850d5e10181770226390c1ab8ba303b2190403e80770ca2194c1cd8043008a36fc728818d1cb90b7616e85f6831b00b427a818d01820c821ebce4f040619841e3c1451bf50ed62e58613094a15521c6c029074e0f7c1a3d0f900d90af66c881171cc5065e04581cb020a0d1c101817700c601340cb86af039a0a446d5802907be18fc320864520361a74842865720ee0514740811700da05841eb8f450ad23d242838f46832f022c0e58105032e0d1a149c5670bed065e1c68203032e051474080e3041e031c6f4804300ee044c15e8ead040605dc5d1863f203642bc3259077039a16f4149825f1f7e0b5215ec053005a3ab2063c20302ee018c02680a5005604541ef82bd0c7e1904149901b0c421ebc325907709aa16f430280c6871b080c0bb82910d5e07321a3c20302ee0d1c70f8291039a1aa48558ba31c050d1e101913704ae02a47568203226e095c0bb8063009a00b45d1863f205a406c34e862101d241dc179841f068e0b9e28083611e7d065e0ec83571d5904160e5808b020a065c0f241df87a60f1472f85691cb1065e17383c70406077c67881471a36045c0cb8d2283bf080c03181471a36077c0aa8d490e4e189a0efc1471a36080c0bb8063009a044c0ef811503b233fc69181c7008641e403c910b0de6351c1d98d41007604442798d4a85cf0b9c0a38203035a0e3408b8e78871b065c75442e7828e054439081ad0406018c02686b105ce37f40aa8e2f071a41ac7c881c52162196c32b864b02be058412982cf096e0b3479785f90ad2157c719438d82aa0e32173c1ad0406018c73c81551e62189c1e983c505ce3cd21c6ce2f07a60f1471982e78ad23cba082c08b020a07960f28d0e8437013410d86711326192a0f2c1ad1c9904160e581770116) (ReplayFast.packedGroup 6 0x2e8620085a0973f100407886b0973b0304414472b8e560b625cac3ed17292e6e2a18aa08e43168c3904b9789a615442a04b95818216c47f54b9386660efa1abc5ad06ad2e463678f689713378c6e284b71bc92e1e2a188e496ff056c08e4a618b62176c1f6822714c12df62a18a8c96f317042aa440d9f9e1032394c5b90e51072604781c88cdf0264337408b8412022a037c03300dd1896026862486ab0f441aa437f81260dfa230c3f308c12dde30e8b9a871b024c1c64b75813a03aa15dc0e305751b0604d86c08d6b00a435a4b3980622ce2524c47f14912dce15a8fc296e301840328bed00c602145ef4b658c2a2d922e4c6110b91179e02185e696df183c7da4b6b8fa62d9e0308063076518e631c8f6c96cb0b1c3044b618b3a148a318c1db042d096e12d863096bb0ab40ad8dc696b312ac0704b558c26155239dc1710412065239cc03b09ea0c72328c479054e1612003c3c30a1213cc0b8852b0e761ce43508651202a406c3848351037a001c040818b0a9a0f6a263c1ff013e131a34bc04500ed193e327869703152d462c485830875049e0938078969b0fbc20546eb87de1baa31ec63d0bf9072601881c88d371a6c0de4b4985f2143a5a3c99303792d0e04d8736967f10940744b3b88e20eea59cc11b1671189603181770c492ce6047806c966f174c13c41c982360722588c59b083919967bf847f083901be0f3806e892f1874264440f892e199433942e38e1e103a16ec2e305b92bf60b8819495e706fc7b44ac78b3e164c21d4a9b82ee1b2a53ac20320ed1d363a68fc094e3079c8284a6da1aa198a532c5d714c318cc3ae4a5d89ba13ea50ac5a91429198610486608a4b1aec12245218a4a163c2904a5b8a4e06d252cca591c7a04646c54a59823604546bf4a578c2217da52ac3f708f61b72529c5ad0bf9294630f8fa2949301d41df438785f20e1a47ec8fd0bb9291e5238cf519d6045c6794a47948e33bc08c8d0a948f046c08a8cec84b70054002825a948700bc1ef8a3d863a241e329864085bf0b7c03642838b8e0a0c483469f844e1a7a15ec2f5057903b60ce900501d928de2e18fd094670ad47e18a3185aa289634c877882830a9c0a04a1d8d76090a50ac2a51ef9284e23985f68c171704305466f8c8a1bec337834e8c6318c40de41838b36167c0c143f187e21c22503c303072118262e686089407049c03b4a01862216824fec4631f311be605481150df127d61fa85dc93df0c441c949ed82d226624edc8611062276606088b293ab21dc29488748b9315842e485e0936716bc2eb499b8ba6168238ac5790af61c524ccc47909911dbe2e682c70edd25be26e8fa092c708d4067824e9227121c22c4157864e0ce401240198032055a487c2b505ad044608883de8c1b1724306490d817a1032483c61b093916062c0867b0815240e23f83ba91fb1d7c35d866291df435412147ef9462090a3f4cdc3022e355a3eac75f0d7626f23b8c3ef08191c5620682430d221c523b7c6150aa918ee2d9863a8edb3ebc3ba463b84be176c31d87668c5b16a4316476b823604546c147698d5a1dd23b1c5cb0aa91d6e8a4899101cd1d66022807a82ff05fc0c085a08eaf01ec15380788a1f01340b8862086ab143c1aa475381521cda3a8c393073211c4070474f83da01ea3a6c76f0eb91d2e1fa8f6a847f08fc1a7474980520e7c03647478a36069230cc6190bed040605481008e830d4c1ed473f814602a46a9473d8dc60b5a39bc04b14010bbe0fd821305de43c2399c3d10a0a0d42398c231054a092a395cfa90dc91ca615c8fe6828311fc03a81408e4b0fb439247278d0e1dda392c22f081a1c443ba47218c3617da070c3ff08cd0376070801901b91c7e1988fa08e330c54205470b8b461c2a389c07503f11c2e30b85f68e0b163c27d46f38ebe3f32230c49108c11bae387840a87f30fe420e46e985620a6236ec33b08391ac62e9843a8d5f174c13946ab8c3e088c2b746a9891612ea32dc227056a097a325c59b09f518b614e85f68c4f08c4126460586763e822cbc6d11f52198a2cac48108cd161630e85f68ad71cbc25c455f8bde15b22abc48708b914fe0308065061614d61f784fd9f8e1c7a27cc57f0535134630f89988987130c12140d381a61072161c4e10585130e2bd85da89130f9c2b6410b8216119a21cc5cb029a15521fad0e105ad0f7606a824e87af030409043c7a13e19fa1d9c2290535047e030805f02b6047a1abc6d106971d842ed430b87de117a179c04d0dfa419c4c9906b001a06f2173c47108d50b96022807885bf421437b42db805e025c1ef42c1874200d436b42bd805e096e1a8823f971a0f7a10dc03d00f107be1ff846d093e11920f2d0630ce1073631f83de831b0634818812d008607bc0b6837d0b4e130a099c1330bed072e0e583c5079e3d3a0e5cf5d07863d420c6c2df05c204b4021807906fa11ec2d3818c837711f42fb418984c609ac082c30d06161682063c063040a404203fc2a50491009e0e580c70102009c03f8d33012a39bc7248ea1028e04120b5c50900b2044647681bc820b05c477a808b028a3832045c25707ba40140ca407f81160414013c0c70396022c0b58055012a0264046802717d638fc72c8d8100fe36fc0219031025a179c0f784c3031a05b203fc1471c9e0f1c12b821a804f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x436239810c847f012c81d40038cde3e343158013000608fa395c72b0cc533d610f81b699cb184c2368ce499e70a8c12445c98b921832678c0c10cc533be15185f699db3eac33143f587ea1762674c6130bc617da672c4a10991338e2b1856c99bf0a9c03a8bbe99bb0cfc27f432d89be0cb47d04341868213fa541c5630d5525a6541896899b740643204cd98a32168266bc2b110d51bae3af86eb12ed334e14681b6961f17442914a458682291257dc04701bd2bd657d8af5161d32e62358024957332e455c4cd1837e1ba24b9c49f01c125a64b9854512d133360ed82d4999715342a38a4c950715342a38a829743173c5d04cc78bde15ba4a7c2b50562253a653c2b1052d04360868ca693370ffc4cd437f806a0dfa661c0a301d133061e581ca80d3008c0a68069008132ee367875508aa0a5a599cb33135d196e2dc865a8ea710943a94cb994ee0ab451a4cad85620b5a235c473080a04341c9846a85d32804174865a93ff32b44ff4b33966606fc53b4cb589f616741244cb189f6167426f84e1049e032c0124caf846608d40124a45854a0cb45224b37846e2cda630c437085a168259bc23900492ac62b1857094df16b463046038bfa180c2da8a6f05622ac231ec5ad0c7915e62bc840a948b03544f149ff948a0ae44ff4af589162bd2138d0c504e1278e4b1824f046600920c0c18103ad240e0ab85d3080208e42d045858bfe240c2fe447988f216124f0c1550966054c59b490397760ac44f1848713c1231e03a8902917f0ac414a48bd855a2232248c8bd118e124445f48cd919a120c4624cad856a0ac44f540f381e61ac2553ca9d090e2a9a655c6a50ee918662e38caa816711e430c40b1816202cc2d04cab847209c2653c40508cd328e2a2889e993b0a1c2684c99856a0b5231bc6371ed532563ba8bba938b28942ff498787de261a4c2c5491309039619780e489cb13944e24c9386521072647c09d1715322e3878c0299130f947f14c858c3e434a1a5c22f06961dd217ec187044e0bf260ec5431839320611385b90d5931fe2a38aaa98fb26942a38b2a98f3439c1ec45c982aa172263ac54b0a8626aa612c5b318490bf62df82fd140131c65b98fbb140122f6243848b117931be187839898db008c2034c69817a104a633c2890c15319602180de98c33dcc2ed40b9817203d2601c72f0ee6300a62fc0d1049d31761b981b2980716dc2458c0298b30aac5bc4c5588e61c2a296c6590a59314e0ab8fa0989f0ce47d04abd88fe1c2a4e2c1a10a45268622d899d890215524c5c5d106ba148a4bcc5b312f1254e2a3895292f33fa45a6497792ee15342a2898a92ef2af42a38976928f251c4e246eb8dd626742a2854712f125ee4bd89a09857089c2d9825c95d730ac5754c4d8b5a16cc2d78a2e93e716cc2d889f2877b0e641de4adb9f4a168256cc303072526b64d685450a8e26124d6c9ad0a9a2b6a2b5c4830ad63d92568cad115b12b162e881a309ba147a4cec99d0a9a2b12624c3eb0afe31224bdc5470a8a25ea518cbbb056a28c2625c33512dd31267e9841c988f41c41bb4c058c1e30125e8cbd10489311646c8acd8a96213a4d0cacd0a9a2682621c54b12e52bbe2438aee98770ad41174c39943e2a7415a8b1c95f712442438afa867b11ec039833d077d2be62488af8986f138427d4c338a8a2b02618c15b121d261e1f98986985f18dc2ec4c2b8a8e26322b9c54f041e15ca34fc2b50d3d30361078c0c980717f460184b89853087c5bb4c25844e1d547ec4c2187ca292235ec15b0d7930762a589ac983710946b54c19891617f2608c5431821305611385bd0c6526264c48c150a962ba260ac547131326242a1898a83d328040f482d491e323c42a18c1491e323c449e428f851e3daa60ac54b11e530462a38970981f150c478c54711e1301e30b8c0693a7019c091494b87ce13224a4c9491296152c4e94c0d82b20b62605c3e50ad9301e2e38285093925262a18547129124864908545125d30162e085e098070f542a7856c97ff151c2a2897697f7083c2b848eb8a8a23aa5fcc1871403089c120430f861e2802568c5450a8e260a4a3c5470a8a251a4c0c20f100525f64be8ad10a9615244c04ad19346153456849258a9a249256cc9ab0a9a2b624bec5450a86151c4be49c5929615344e24bf7841e07c25fac52913652fc606089138e2a244a5f7c01d00f12fb610f81f08d7b0ad435e4ac98a8a150c5644bdd97ba2caa5f5c5450a862b4a5f4c5450a8629fa5f3c31109cd2f960db8be3843607e25f0cbb107252f7e10f857497bb152456c451d8b9e14725edc3090725248e2a1854512452f662a18b20851f089c14743c787ae0f1c5b3453f818214fa5ebc15b119d149629285da97ab03340124bd19fb617725e7c15b10692bbe2458aee81a711ec19e80d2869716b41a5426f850209ba390c29f0e412f2e156874a96f3183c5bc4bc9856a1d2a2b5c71d0ad52f1e07b83b2978b008400e80de8c33168c30c4bc3a206176a5e0c54316292efe10f81f8977716e415a85fe977316cc2ec4bb786220e62532c4d30b5e29925dacfb306152ece3318fdb1f812ec618883031f4106060c084fa975f075c0118398975b0cc44b749138bb610363af86bb0e1e103235ec6bd1f7114d629a8912974b030441c45258a4a1d7a489c3ef1225) (ReplayFast.packedGroup 6 0x83403087539aa6050c381c9f91aa908366758d6113f23554106802d1aad08360a48d6b07a608340258703012e081e3a98d5c82f306640aa8d6b07a605346a9806119d6025410381791ad927ee3218d5293f333ac04a8d610ea6357436086b3215620d65d18d568ea7069c6af42078ea620d46b2417999d60204103820d1ab635840bc8151029a05546a88d530e7e35ac6ab802d07be0c8c31f864704a640b432c81a5167e14046b283651c8e14aa41ac061229e00bc1b28d628df720d428d86fa906b107c01183610df720d46b243678a360d820cec011033306ac6af4011802203b61b68d64802300440a28d50802335646b6850906e6358c17a81491ad60f3c1a886fd13261bec7c6801104ae051c6b04011833200441b3400d85ee3692005c04b04ae002c83590a5216200440ce400b8016003407648ed91da0f7a37ac3c50de9279e0ff869c93cb018c102906a930b23b40cd49798a1235b2410c02d104120d60aa8c1a904302641ef4751835a357a327c509037908560ed82148bf302041ed430d80c62a6a088c4631f2d00062838e5900020034088413d8a360c3409e85f906c104f6223813c8bf3008c2fc81a4827b146c186813d0bf30b2c2b1449b9096153445243f18a9626120bec54b0a92210a09ec43f0e8e05f40bd904b027a16a421543b9843e38f209ec13d0c220ee40d4836b0ae90ee63a3801f0036037c186813d05920a341ac814d02aa1d442fc817d02f6051c82581b70ad2087c61b83b91bf210aa1dcc28d06b2107c03b83f1062a0d0c1cd8b3b12f2193c1dc8de31bca2e2404e849a87e30fc421588351042209c0df8c5a827b0da418689e5027a15d24bcc825105620dc4bc882e93cb187c166430d8a360c3417989758dde158a4b0c94f12c2152c4b3ca2b155e0ab453549618a96257e4af89f9057228fa4afc2b5056227924a8c9fb056a279a215c433085616824a7c94f12a2258415c8974929f253c4af82ad12cd22f666b88bd1139335e66b887c957327fc55c4de19ed628aa6efc549130533f664588ba9733211441080c11075042e239810a8ddf1844701430d8a36158c3088e5d0a360d8400e86ef061a2e642b4821f00f601dc23f83b68773193c6e2430d9732146c72e83610dde0c347d08569043e0ee44be43f18c9e33f46f18ddf1bc200bc1f84e5d8a363974308856287e302641f88db69cbb146c70185629cb70bd43994db7873a36da07cc5a50b4e006c07c4e598416015a728d0e707b5004e009834e99af335c4364c8b974a21a227ec3ef09fa1162508ca11149e0ab4548440b87da322c20549e78562279a727c15b1fc139367b58fb11ed118b630f862c921f243c5b94e4b8c22302a71cc21f0add370e1118b769b7700a42988dc91b0f19a432447e98fd236ea6c2cd851c7204646e14a5994b2361a5b0c59316c1391e6ab84f51ac5390e111861f06f538fe2f78bde9623008c010823a8c0b11ec19d8b110c090b9e20182e69c7b0a8c0f849c5856227146564e3b83da41c2719c5ed0ae938c60b881989c43087c36d4e1f971a016246ad0150dd9233604c914882d700ac0b544918922233446a4e198ba209e2709c28719092e465c886e297ef0ab47b482d503722fda0ddc5a7054e06ea173c2e7029e1192706c8cf1c13150c4684e038b9612c42aa4d23851a06ba683c0491a0d08ae11582429a0f012c0278d06838b07ec0e24c058b4e17946914b6f980a05545b74b39866213fa035c11b0062023c035854d167135f601e807a95670ae411682948c9f2acc3278d7c9bfb0ebc021807a9bf711f420e419784fa065a6fcc5f30be204ea559c11b1af929062e784e506be00924fdcab314820ae44fd4a3d805e0bdc1d08a3d1b9302341ef46e19ed20ab43704dbd8502068c0d74a258c2a0b242aa490f944a243a6c3cd651b92045c6de4d7d9b0e04546be464f823238ea037c03303ce193c0374df5815203a26f9c0a90205281e2298a0682ff05fc0e7425b8a12096a6f4c2f907920d426edc22d052d376603180611af50bbe0b981db05dd18961018624860b008c010823b0609195632e86549073051409d46cb807e037a179c30906c1003e1798351001e0054365469b913a23540ad88388c4b189434d4dd5853e08740f84dcb88da12842334dc7815a03d231cc6391f3536fe1f68c2509d60a3a6dbc3c107b5077e1448db7049217bc0ef84fa9b6f167427d476987d218742b644e38b8e09fc7e8435f89c60d7c291473181aa1cc2300c7690c0131562f28c549b5713ec26e8a8298b30a7c110861f05d92fae2408c5905ad2f761e583c507a63d82174c5b905d11db62dc876d1f8504d65f58bdc826704d40994567810a2ebc2b385890be2119a2b3c567175e075c0e9802303d63edc1c94cdb8056029408a80950206336c1ef4da5873a1ce26cfc3af00f200741c84d9b8c2a0a842d381ba9b2b0aac4ce4d918c2215526c6c5b114d9360e20f845093030b644c084be9aff0ab46a44d758baa11426a6c0fd21e9352611482969a8342b41ef4d3f81ee431a69dc3351f4134e630f82210ae9143e1148632839b00b428781cc9a4711bc2fb4d0f845a0ab412e4d0b8c3e08842b74d0980f207e267fc17f03ad19be1e1866e998312046604c9d853a3272072c47b01c9317e1528c5e92e7185c36d406f812201ba315c46d12e5)) (q (ReplayFast.packedGroup 6 0x26dc2228866936f0a8c42f82a3054e208c433859502b616e414f82a3054e10fc12c89b71389165614f82a30b2a215a4d8c5b9057217d47f285db09021d7c07086cf1a7d165614f82a3054e10fc12c83ff0bea16544d849dd99da04724dbc54f0e7d26c6574829f0bde111c7108a8491ff2abc2a18ab691032e6c552486b862a13fa2cac59511fe2fc44f845958b66176c536875f0eba247c3678f6f0572431c2ca8fc284b317d44b3887f04b22154446876d10d6220c35e882684b30b34222828d04b226c44ee89eb0eda244a12cc85501ba089c3b68db51bba096415a89b714ed1db641380c111010826156822d0eda2dca102c209040a3b02602caf111a12fee4f7846495d32ba41cd8c3709fe0ce410f875713fd2d661588fe4887312ac21c8b5895d310fc15382a3088e15142a48ae892cf10c40a580e092bf257c4b34ae9927a21945958bf115d1165607b859497ab0ac46a44bc18b26162c5e04bcf8b262f062cc859f19fd26de47789b6845f0ae41174b8985723f0a58ecaf516392d962db8c1885cf0e3c173438787920e1a37dc61f0df52cee1e18276965311ec6494b1b805237221afc5cf06bd2c5e02f8dd894a70a94658460394a6180a4cdc5e513352c2e30b8c0a881f103c6614a71812229c257bc331076d2bc65e7889a953732b48708fcc89c30cec1968fa10b3613846fd80d317a9295e352825c8e4f122c61d87271f9518563af86cf1bb50b7e30a82de859315845b2416782ce0b2462c4a3f8bc6295a510c2a70e1509be0d1826e9297187423b894a943712a4671411d8182047250cc5431885247e54880c1123d284e256810a93f7087c61b89fb09fd27fe0eb81f293f7075c0f881f3054e188a4fcc3e908a1264652e856292f3179c10944d1853e32140a384d092eb018c85c410596220412483c5e5142523b60c7820f035d18960bb862485bf0b7c2aa48bd9f7e097241ac22d0ea9195601a831b0caa01b23b6c76d0ee61de435d86cf0d32198c65686f9194d1f563ea8fcc87a3013c1e84759856208ba3a9c1a30a32002c7f6823a80070f0c001475189ea36ea3a3c59d047208dc629473f8c2e38e2175c2c90ddd0b7e30a814905d50b4e049802905be0b4a2bcc01b003e036a177c5790bb50a4604d82d105220bba381c4f500b2241c18f43bd9f42137c1de46fb853e301203cc04300f109fe13f8fd48deb27fc51a463595ea2ca21e8ce5b07a218d236fc2c31f41198630e8f7882af30dc0ab84fe8c6328047dd8bba8b571374627426d8c6209b42d78b0b0c1a16cc1368a19059618c2136c63104da16ac30984a90bc104ee153813a8c6309b42d685af162e16cc51085b115ee18a61ae851583461482136c5af0b5a09b458b8b1b14ba16b45e0448f8462068c13843dd8546065a1dac1f303f217d45d783ba861b0c0c1cc42b3837e3bca136c5b10b5e16cc2b08a1b16162bc416583b4803b008400e80d8847f080c18640cb854608d4065824e842f179423882138b5233ba106c2a507b9081e7e682b503571d9c53786990a9e2fec16a419d99ae22f415a82b910fd06661d7807b003a0e4a0bdc3b10eb105e6718802d11d903b61e186de81d305ec13681a4811719148674057886a0bca007c399072611c4233400b8a2a3362000c00f1ad2022c00083c51ad6002c0cc8cea80030004675800b801603b2000c0011aaa003c6b4808b033235ac008d0cf0c92197c5ba4001801e35a4045800101d235640088143028e33ac6a98d6100c2082402b408b813202740bc400180163594000836d19d5000600080e91ab208240c98d61035627ea000c501001635940748d5906ca35b46b18001005e35bc8a7806500c2359c6a982f3029a25d2005c00f1ad2002c6a8814b1aa601840748d59009a05146aa809d02a2358410481530dea35aa005c00f1ad20f0c0748d59033a355404e800b084a35ac0aa814f1ac2354c39f820904ae018411f400b801e35a40ce8d55013a0f0c0748d59009a002c6b0814d1aa60184103901701d235640fe8d5d001e35a40ce8d5507860274001808a840f03a44bc8d588017003c6b4819d1aaa0f0c04e80e91ab208244bc800a833b003c6b483c301d2356400881430292051c6758d531ad6358404c84250c51022e3a88cea801f003c1ba8cea801f35b40748d59001e02546aa81450286051c6a88d531ac2095c381808b1f1a00143228058801f06740748d5906d23594284800f0412358451f81ab9322433a000c20b0001067604181991ad60f3c1b48d64833303a46ac815302aa35443308d6081d3081c074809b012e05e66aa819d19d503a66af81ab19d6355c3a98647207203a46b081791aa205146aa8631042e356c0ec8f7a82f3357c0d580e91ac207fc67587530c8e40e41068d6b215601240cc8d57106a021c816817913f235bc6aa814305661cfc1098b3f03b635947bb8d5a81d320d4816819902a2053451f8d510e7e35940bc80e91ade1bec3a342b3828a050c0a387031aa2354c39f8d6105660ab40748061020e123c8354a3f82a205340aa8d510e7e2cfc6b548358c7e28fc3a9c207012e20d20cccd570332081a381c14502861c0a0ccc19919d600b4129809707be18fc81689fb1abe09a46a883230ea527ee0a8814d0e0727ec6a8420d82aa05243814179841a051c0bc8d54947f0664675420d8332) (ReplayFast.packedGroup 6 0x3f12048c1770192002411481c900df09b4477406782ee032400486630d72427c114829705562f5435f86770e3600cc22185ef0242019c21f806f07460c2c22e843915cd01be0bb80c90012198c35c909f04520a5c1558bd50e36110c0e482a70bde10fc0378abb03de0fbc2e589a080df17d419883bc806705dc00482290192110c0e482a7053e17bc0198aa1126e2c2407e86630d721c6c84f829706ae2f541558a231646174c2aa848108b60fbc21f8ae48067110c14f85ef0a9200cc7108a7c806715240bb80090192110c2f786630d221d9c5fa80331c422b2a019c1770192002433186b9213e150c22181c9054e24e401980fd161900ce1148bd5052e0aac3068b268013110c441829f10fe0a9c41381c902ee03240ad800905b22f0c371857b143900260ad85ef041e00cc00482450d7e1a1c40184be8013056c26181ff09e602442ed857b04861afc33b86870246047c7e584bf078a0ea4538800900dd02463af87650d021aec3438123045612fc1d4806e8067056c26181ff041e07642ee8bd10ebe1d94340868702463f2c25f8067006602441ea83c507521b5c1da87ca82ef05dc22181c905460a7c06485ef10aa217442f885701fa056c5bf86890cee1cd4373825905ae21a415585cb0aaa071e2408fca82ef0a8c153882282eb051c70140c9887e05d40e482a70546032435888f681930a8c153844302ea217c06485d302ee0a7c42b8823042a056c43481c705460a542e48862852b0a8c14f88570b5e14a45e18861041e07ee4fd855c819305d406482a310a505d621f817483cb352414d82ab052a07ec22e4175853e05d40f2888e852b14f454641fb8902121c2aa8a9083cb0a7c1538b9d02eb05d421f80c103ca17bc4ec85491c42227a0f2c175018210fc1538b391946436a0e2cb39124105d6153843f105605dc11482a7038a0fbc0ba88330b5e176c3af870f0eaa2d3426584cd062a3e8441841c583920a9c41741758b9205dc114844303920a9c0ec81c503ca1e8c49d82b10b5a2a6c5ac8fcd14de124c3ea875f0ece1b3c65d8699052a05d429990ef03f6026c4ba41e5854e07242218177038a03242f78215121607942ed85af12860a3c4a08e210a92249a147c5f30bd630dc4b784dd1205079615381770392110c0e282150bde1d943b386870d3226041538443053e1a6a0e2c2290f3e1e84499893505622a6c5ac8fcd091a07940ae875f0ece029408186cf0d32400414a81c521dd062e3108693031508562438b58838f17743b286870bde27d46ca84ba82ef10fc15182a70c55032615380c9104e0a7c064887f04a6110c2f7888302b61d2c1558e03033903260e4829f054e03242d982a302ee071c48c88f507de0a3c61285db09da132c3af891d0e1e1c647d041c7818226e407e83ef045a16cc2ed875f0d9e20d414d853b10c905de22181c9053e0a9c06485b3054617d42f785db0ebe1c740e3883502ee2a1c48b80fd08be14e454641778bea0a7c15182a7088603242f781c907ee05dc44d41c787d605dc0e38af11549071e2d985db0eca1a1c3af86cf038e376c86382ab1c0622720e3c1c71236246422a84ba838f03f444941778baa02f42d985db0eca1a1c3af86cf0a86151410a8177038e03f45438a7b14aa2a620e3c253045a376c14d90c7055614f40e38a890dea10e425d41c7883a05b4146830d1cf105de0bb82ab0572071a10ac917123a1b7448a41c79c061a6a0bbc5b31052176c08a8614819308b42d9841f03b20ab42428f6b0e9618ec3af875d0ece028c66186cf0e3a1b0c34c866b0ce23da46ed825d05aa41e43d7903900c6045437c820302ee026c5a181c7070611641f78215051e0322242c41f055a08b47b5874b0c761d7c3b380a319861b3c34c90411ed2376c16a868f00c607ec08a86f901362d0c242816090cf087c27f8c370aea188e31189fe904b29a42a18a728edb150c432476381fa03044ee46f5953e2704548891f0b291ac645780c110b918ae3b6885489870b5c37186e50d761d8426145959fbe1dc224fc53d10c910e62408762881f22e441b80c110cd0d5e1568dda84b3056c65642099166150c45b41c9895a07220f7c92717e22afa0f2c35717a907260e483ff0bea03840a586b108ca2f6c2f78e20839317d42f78439087e0a9c151829f04b2165447d81c9055a0ac44858a110182244c22386f48393076414f82a3054e2ba421f825911f608a42ca82cd0bea259c229841f0bde26c40ac8209096a18ac0f7849f088a132407b828d01ba352470b8f1f1bba1b4467e840f03921d840418da11f9a07941d78a04841326c414f82a70d3626c447d8595053e0a8c153843f04b20ffc229841f0bea21cc0ad815d136e352407b84670902082441249b783b20a7c15182a7087e096447d82290b2a107c41281e58d9e1b8c34a87790da21a947d4865b1f3a2eec12182d51986082c0f248738452114c20f88730412120407080f71afe1b4434a8fa90d4a1de4121865b17760f4c20749b1853e0a8c153843f04b223ec114859507fe114c20f85f505ae1b8c37386bb0d9e1a1c1218d4901ee18ac2338481097626c4060893b041224124d8cae70412282247dc2a310a60a7c15182a7087e096447d89b110d123ee2ca829f05460a9c21f8259059a26dc4e488fb13ae111406e8c8b02da2d744e849b78546))) (q (q (ReplayFast.packedGroup 6 0x14e42998b008a7314e42e685af02b618445e185330a8a083c36d8ac08a73173430880f315fe14ce7b687650ece1a1c34c85328913122429b82bf0c2214e22b9cc0f1c42248a2b0c5d508a215761d182be8a732aac2a28c111c4229fa29bc2bf0a52184407984a71c4215242a18ad68a673f2c6ca8fbc8a4b151446c42bf8a2a233c28a88dd0a4a0afc43083dd069b212c2a388d8857f22140aecfcd0ece1a643af86cf05621f5454d90ef069a29bc0ae8537057d149624488968a2b14a407988e30a5203cc28a886307ba129a28ac5290a4a221a03cc07903f112ee0a38c9c894f152c4264489858a1aac07982810446070c0a4876f0ac509161228b0887ff0ffc5094429862a3e6a06bc0d70ab90b8e30e84888357083c2b740f38356068c1ae862916c2158407984a7095a2782079c5330b360d7407941c5994622da0d5c1ab085214540e28c29068a25220d5c1ab085214540e282e30892223c5ce891285c706ac2148515038a165444e41ab885214540e283e905c60aac25d853903563f3225dc3e90c3a05544f642e3897616b42148515038a165422485730412230441680c105c515ce2148515038a12ec2ca844904122e542b988308b2b0fa430e89ed090218f42a78768897710a428a81c5097614e622488c50b62237445d8ba505c512ee21488c5085214540e28f6d11ba1d7c35d83e9034618744f685d102a609e411284ba8a2b088c6de4429859618321a2c27d0a7107161a281c51526150c54a41c588520d1444081a3038910a61a288fe838b3f343ae87171ede16b41a58b6509160aac0e243458b2a3f343b38699068a0aac53782d50a9e083c28a83690ae10d161a288c10a86230a1a2cfcd0eba1c5c7b785ad1c1a068c5b2848b038b153c28a81c5068a386407184288b2b23742bfc54311cd14ee50c853a85df0b5437186e50e1e1d8427882ee8af70c94012452589e61f52171c5db0a4a23bc3af84f50afe0b8a2b9cf6d0ebe1c3c2b9427b84f61cc22b9c4f11f35157606780248a7731fc4b845398346174411882708a67068c4c544ed977615cc64c44c3853a384a15cc2b9045a16b40878f6b17961d7c3ae87670e521b3c361869907a62acc12e90ef013608fa25fc2a3080912f62f18d9a897713cc1204141828230341f541f7854e07da24fc14b107112662bc824e892716fc2c0448d82a210ea242c5cd05962d5213fc90d04fd07de03a81f688b7173430481550bc103fe07f900e88b3007c636431b85ea0c6a202c405049d115606a820d0b3e37ea21ccf8d0cdd0fe623783f888230f0c1a744058b3e10721fec2ad199a3da21f5c2a70e250ef630e8212849703541528dfb0b3e092a1ddcb210a922b3a1dac15302a22de21d1c2cb0ddd0e061c087e8822f0e8c08c81171b990e8e00081151b1d0e0e2f6856c8703361408d81151af10cee1d3803505ea03b446a831c8663017c0328d8085b30ff420e42c1858238941e58e2885830f3c1e48e2e853717942d08297880a100c01242619956098214ac3df163600ac000409f813e36da147c0610d3909b604b838105b5091657c8b228487169c24c410f9ed63dc45dd40e1821e12b4070422b8292155210acf8f1be907ee015809507bd07be13b802f1c3d0796031805f1b31072623b83e7023907162c9859d0a3d04761dd8697076d03f607e8ad30a9a269207ec54b1bbd024663a8c7c80cf0cec27f4033888e0a9c0048067024600ca033c4430012111c46980670012111c0e48b190a86048c589406780ce03f40e2406780ce0794060809102b600240e48447023a1a0c7d487110ee233c452f41e5887e002422388b8838b111c004888a82ef22f416b409183920a7c0048091088e2a72048c0910247087c0fd40918012024414f80c9955a150c55a409181920a7c04840c9853e0a9c033887f173a1652033c0c90886072415382a3053e215c42f882310ba215460380668193072415182a7001223e44e689b501fa0324091871d1f8a10fc4e3412380120a8c14f82a7088603244df88f9139e1cbc7e540c985460a7c22184810bde00240e489cd139e121c4eb85cb0aaa0aac15388f9137e056c39e82a3136a0a9c47c80fd0d9e1c7414b82990afe127c22f40918882223a037c5c91175019e07e815b10a60ab43668356806724fc2a18944801310fc0bb80c90012019c33186bf0cee00cc0e482a700de393c048406f819205dc019806703920a9c489800900de071449640918bde244c33186bb0dc61afc343892902b63ef412c872b05562b8c10785cb0aaa120425e83d50ab901be33186bf0cee150c4978e4f15c1019e0e4829f054e00cc0bb8009019217bc21f89130cc61ae484f871b04522a1c48b806701fa174c0f240678cc61afc33d82290ee21fbc4f8403382ee002411480c908860724153829f03b200cc0338a9712361f8c21f80fd15120fbc03789f70cc61d8c35c86bf0e36427c33b867b0616116c14b812108220f2c15b808f058101be14f81c908862a5c21f8a8907de00240bb80c9051e2a8c2d782290cc61ae431984cb09f5019e0bb8009045203240e48067012203f4037409182ee032400486630d7e19ec019844303920a9c499843f12560fbc435841080cf05dc06480090cc61ae484f871b0452110c15385ef052e0d5c5ea82ab0122019c482893b087e174c2aa892b0902) (ReplayFast.packedGroup 6 0x2ec08782a300e2002407881670bc61844121807882cf03c405d8071021e087c03c83e51561043e03880bb01e2175410f810f1a7238fc261410f817601c41f2829f1a16059c087429f87ca02ec10f807101e217542618d231ece07cc11ac1a500361d5a038c0090176312c2e480f1043e30a403883e5065e32242b88a490a9e05b4166819d14de1a6c73e8e6109ea2372038c0bb043e00242d380711c7e2efc14f83b9046a2f3c106821a853f02ec0388e3f043e34e417741a181b2009419282d880e302ec10f81a100e20a7c2a9410f853e087c08741a18546016a038c0bb0baa087c07884ab01e202ec2ea821f1a4606844ff821b19a5002605d85731a7214842c28009054e03c410f80710aea15c452986110a9e31342ed875f0ece1b3c34c82eb0d22182429486928c1329ac5fb8aae8b7f0dd40d84521817616140048c2900e20ee481381d7003e35d41ae8a40848b2bbc122405b843e07e41dc85a9046a409c5e7836b0a42093c02d856512f115560a981510aa9161605d821f0ae634e400482a705df03c42ea82ee82cf059c2b1457381760024153821f0aa70dd411a44c39a463d9c0f844ab854e0bba21dc54310e90cf66148d7480e30a9c0388bbe80f3087c1518079077104f659c81ce801302ec09e80091c4217bc19e8401877212640eb433d817604f40048e210bde03c42ea80bb066b087c177d0291a4501e67b385d0801302ec10f80090b520a8c1dc8bcf00f1002605d8c290baa0bbc004845080f301e412742ef8176175410f80f1051a2f92175c6af14dd08d681481b0827b087c14f8c89021f3754077c1d70036342205dc0bb087e02ec07780cd021e18f419e40ef8176042431e862b0177043c17580ef02ae18442548b39088618f427f831501e2057409e823509f6166c2c7855502a2053405d80bd0ae504f608782eb01de18441f484a913da2ce4221863d09fe0c54078815d027a176a077c5d508a20bac0ab810f0802172c27f80ef09620d9421d42eb85de0bac08784ab12f90bae6ba897d05d6043c30880f10db6083c37782ab0a7618dc31142eb85d6043a177c97d0c7a043c1778dc301e2184436d8443041e0574254894b02b22f0c29d42ef92fa043c30886db041e1a0c2ea82ef0556380c22842ef81e223c429d862313120bbc304415d8b5e16fa087c10f0d6203340ae89ad16721ac2066cd3b066a0d042cd80cd0585057631e86ab0d62043c30686b11b56057211ac59d046608d4629415d8d62043c36680f10c7a31340ab802108d6176c3ae896912f6130c7b786c3128e1614314815d0aa51b36358810f0e3e137c1f2847f15ee175422886bf87fe0e62358c63d0d6214a41a646b1909a151c46f46af81e2257c2948950821f18f408786ab8c3a0fa467146938a862cc2348c0f1145614a4517462b92fa14e61f2843f08f60cbc29c80e48c530ad45dd85510a0e30ac432410f8c5226b4314869101e218f462685db0eba25a44bd86c3098618ac08782b50e961544283815b1a1e2442315c5db0ece1a64078862b0abe09644f4462b9202151448446298d2218f40788b390c5613242948629145d13262648a2a8c572ce41f2869101e218aa348c63d15051a0e644897c8cf7088c0db46718b4a294231eca5d0c7a25f2068c2a500fe09440688cae8cdf02f4209463d991217241f28bad01e2188c31586298c5223fa315c62b0a7518ee3878f9b12ed18ae10386228c533dac4be875d07ca3dbc314820f0ae2153c5dd8c1d099118a67b587670d32326416a84c90a96253a311c62312ae150c4ad46238a8e152c51444998466126230ac9550a96282a306ca5309f6167462f45bf8b6216cc50b44c38c1a16fc2a2897f1502130c52545e188da1782255c61d07ce12a44f6410d89560432306ca2d0a8e2562042c2130772021402042b985722212304cbd70e9513265578b2d134e29ac261c1bf1c9912ee7b587670d32043c1e98bc921123262079c4bb098503c6079810901e2121426445e18b3612845fd45d197c606c2091c12317d913262648d7488b7184422d44c9874603c2252c4a5099103c607980f107d2297430e8ce28b7f2b5c2a689a88b2b26442b6455f8a8a151c4214275986e188c27f413d827a1d7a066c0cd1bf503c607980f102130cd427f40f786c20dda078c0f3186e03c410f812303ae07c2078c5d508a203cc59c815701ee1d1c20080f109fe0c5413a80bd021202ea13ac4130ebe3f344d640f781e62ce407b81cf89fe087c09182e503f103de2ea80f708a104f629b841281ef03cc0ab8c370e8e174c07880f71f0209f43578275032e073c0aa836f0abe04f45cf40f781e6055c20080f1167236ac3a380dd017603dc4d68fcd128e25dc3af891317e21b3c5cc90df173a334441345739fb2104e387841312ed158681381ae8abb151443245379732151c86f451586563e8224dc48b1f950afe7d380b081e703cc15f848589521212244c9a70a9a2b52079c515057e30a4079849b05c7158c17142bf89120afc30885e301e615840dd843f067b25f42f18611037611f41f280e5065e090c36d833d03a60bcc1df8377026e06a420e818305b1122615f853701e6122458f85610c22157456483e508f603941978e210a730bcc62383be891314dc15f8611091215cc49e45338a8a2292244c2bf0a6e12242e686110aba)) (q (ReplayFast.packedGroup 6 0x30dc23b8cdd03920fec01280e1073104360698623017730a4019c0bb01a60434037803301aa00242ea828d02da084c52e854308f50436065843a81ab035405dc0d301750356069806f0baa0acc21d40d3801216cc08685d70ece1a643ae86c31ede1d7c38786cf00de107c0e2820703aa0354069820d1f020c540ba8413099225dc11682ad06ae2f2c5a686f904bd083600485b30bae1d9c34c875d1ede25f40bac61d08ee0f9c27688e702ea129206ac06f087a034e037810d01a6075400485b30bae1d9c34c87650d0e30145e58bc905ae0aac4888a6311ce3f2c2e586111339034e10381c5001216cc2eb875f00de0a9406980d509f63e042ce8315049e2ce433740d5821a071462240d387ee115406a849f054a25f4069832913c5081e0e280090b6604342eb87670d321d7c36786bb10ca089c120889b109e0ff444441c580de0714103820d0066100210ec2bf01b5083621f806e838b07540378033043e00242d9810d0bae1d9c34c875f0d9e175415983eb17ee0712103c1d500de00cc10f810d0baa0a3410985c9036e0dd410388e683ab226c086c10d041a032c0aec5470a8a2ce4421410d801204340ae806f0baa0a3421f80dd05d6379a0aec20d00de175452e829e821b08340868f6b0ebe1c3c0ae82a51f0213ec18a859d18d2093a0aec5d500de08341598c3703aa00241468ef30a7a3ccc5d886be821b08342ea806f0566043424f815c821b0ae47b5875f0d9e1754037820d056630dc0ea8009051a3bcc10e853d1e662f845d88cdd07320434012421d80120b3421f829d04390ae6106860d0baa01bc10682b3186e0754004828d1de60ae41a084e1065a32e41cb853d1e650ae651c81bf12d50ace52e860d053f00cc109420d841a15c47b587670d321d7c367806f00662fdc14f4213843e130a09ec5e30c22084a042c5430a6501be03788c3027a01bc04288b710d618e20e2ca670a9229320b3c1a518b904f60378c450baa0214614845080df02142ea8451185202ec03785450a86228459c88c080df04f4042806f00b63dac3af870f001207140b383ed1ed61d7c2d9829f045a20d453284cf11ad0a7e2a18884838b07141f28207117618447108b391311059e2148f8082bb2ce44bb406f80de175409e808508a230a40ae84cf09a6059c52e8f6b0ebe1b3c25f41678a8e21320aec3ed184a151c41d406f827a057404285d513f2081c037415d8baa04f4042845113f230a410388b5108a216c45d84d30a96309445983f3167213ec2f088ae827b21b4042813d05721754228800900b60a346508c9f0226140432889f91e6e14ec4b78bad0b5601ec1b2837317c2369c7958d3d05a63cca09ec9f30012175c3af8085027a30a40ae81671f022ce418a863b0a8a29e20b3c13d185214ea0aec009010a1754146889909a614ec61b815d111e298442b413d810a35d2065c13d0196055a0aec96d056628ea042c109010902ee2a3883c810b021443c843b010b0424042829f0012059c1778c1102ba02ec18f832f17d10c7e23e85d70a8626ec28a8aa885df226c0b3c085053e057400485d702ce0bbc1928529080a134c23e831e864b101422a42ef82ce021423e829f02ba175415382ef01760a342a685730012175c2a1875d11ae134c1928c1506ca38742118f2a8ae711f400485d70a860c9446b851589a614522a6c54d065e150c619454d8012175c23e854d09a60c7e28a832482cf021414f815d0012175c3b386990ebe1b3c35d8167080a11544328acd14020c7c4d14405865e25f20b3c085053e057400485d70ece1a643af86bb017621947dc80bd028223642a488a681770a9c0b34085821202ec042820c817723645668085880a1754004829f010a02ec146844902da11ee1218e7a880b150c04240bb8ae20a8c0ae854310621514452847b065e101405e8449048602ea042c085001217541468c2902da301473d4085913602146028bcb11110ace0e882b28ae3150c44b45538bc618440dd454d8a862bfa294c54311ad14862a688a68a2b1d7c35d875d18923052272c54512a513266658964897f212c579888488eb10ec43c40858546169c30e847519d20b3404244ab81e22752252c61309490c462cd831080070254001449f948a1152173c47105cd11ae010846a87f7137c28a433180c20cc21a2c3fb16510cf602789de866f00b438142d3873e0b4a19ac09b13cd0c46188800e853f0ae402d85d5051a312c14f805b0baa0a9c19a432590ca25242a2854313860cbc610431f87fa299a177cdc7093d0ae602d85d5051a002415c80dd1bce114486f8c2905d7151c5cc42b980b617541468009089205b473d8c4b180a150c121c83117ae225a106c5430a8e212a087c04706f9016e121805b0b9e0d7427281d70771016e121833d0486043c12183dd054600242e482cd041a0cbc22a844902da087c02d85710a9e06747ba869b1d05083612182a30772087c813820d0ba1090e52e834504850a7e2e482cd00122584790429d856a3c82121c0f30a02172429d862304860a1e2a18acc84870ae426440d781ae0942106c20d08aa258c11983370af508765768a4f15222bcc4c7410f850e0a742d4821d19e62f3c0f840bb8bb62f0c3af820f0d02274c0fc4071802e197418f40098176002408782a300e2059e23e80d5097e0cdc19289e280e3) (ReplayFast.packedGroup 6 0x106c57d42618aea0dbc27f42518d1a40643479041015237d4081841f08a612ca127cac5004909362dc825d19563f0a122c28b09a108e67d084df072508c60278065079241aa0efc1df048a2c0a106c3c1073a1b1a009d02d202a10941e78013167d077e12282b28387051c0a48b78836f0c3c1c841a196720242070c605012101766e1828308a206dc02e82810386173407082c70462077c2fa81a1041a08e4056827283870b1414081c2841b0174126819f040e0832126c37305b106de11181b6840f164410341b7850206da125cecd079e3b4a0eac1e103a909260788f74822f045c72081170ed6370211bc5e508e21c82119c55110c908c615080e0844b0cac19f8b36843b0a9c62a401d803a0d120e1c223038632142b18cc6841b0dcc20e42078b3e09c20fcc3ed0b7616020e1c1c3028a09ba0efc237033e09c20e7c353219d01ce23f80731725071630f832f0cc906fe2a18878832f0094644811c82fb0aac05d4165827a024408e88a4827b024408e852482471b1435d84f3140104762a48543114d03fe03080fe81fb01043a940d7a1fe0eca048c091018306040914091821213fc19c83150182002427d8c370b3a163c06b85a508d6024206bc6eb0bb9030608481cf008200244bb89470182035c2a3892481c30b1c2e682de8183030438a840d0bad035e47588f28197079c6d140c988b23fb2048c2c3053501e62388a3e80b7178c67f40418082016c14480e10b86183c24780c880b7016c03c804114ba0f7404840798082172406440418082301c0208c670191010602080c907ba01e2020c04100f21844710407980f2016c0484077803601da03ccb39008301e406b8041180e01e406b804107ba032c03c80d700820f7402d81df15a1035e03c820700b6319c56840cf837e2caa03cc0cf044a01e413e80c9019e0a8c127821f01ad01e6067827d00f103ce2a288e4819f0a2406740d7827a04e40fc40cf80b62b42065c0fd00b7016c1ee81c480ff12bc085405b80b6032c7c081c500fe065c2f7836f19c501fe0658f81038a08c406581970bd6173413e8627008e01fc06780db015a0b2c13940cf8b52011c067841705861682065c05b038a032c4be821d038a08c4065807f041a25f40e280f10196174c11885a907ca035c07985a902f9035e1f2801b066601741bb816501ad03ce08e82310b5201dc1df86270af203cc186420d92fa0714065820d043b1cc429c420d92fa07146ba848505c505f62f485f5043a3f5206bc35901ad059e1f8848881e70b9c273899a819703cc13e80248193059c06580c882cf010414480f3004a2b4459c80c9819230a411940c981e60104144802511d203cc0208289004a083406480f300820a24012817d04660a8c10f83b903f206e40b380750269059e0128166846703cc020828905a505f607980410512009441240c981e6010414480c882cf20dc43d8b9104b1032601280c8821b142431240418082059c1248373049a08cc177404180820a9415185f5049204341f283bf20e201dc00d82ee821b010415280f3054609247c086ab0219059e02082a502fa09240b3841b02fb010407982a309fe05f422782d282fb0104152824b0af213fc12480f3059a0a8c2fa82ef20e20db41ba83bf034a25847908f1d02fa05b41218e7d1b12399c73f8509067504364b0810c8497010427f82a301e611341694249808217bc07080f30546297416941678af2059a116c021001d06fe53481bf1349035e273842a8083035c02085a90492166423c404181ae0344103824b008208b415c424b864e3e02116cb0b12f908965e083b8808303cc16680d7044a08b4020824b08fe03441808a150aca0eda125c0d701a2092c7e885c30ac5092e01181d707720c92116c30901a1089607982cd01ae0bac23f822500821c2c50a8565118e03441fd82d2844b0bac06b8225157a16347e8422581ae03cc17580d1004a0c0c125838f0046075c1dc837916720c7c2288225017a0942112c54f0626158c156835f031e09241128aeb04c213f4071848104590c4e2a18b1884c32ae4166826116663bb2175c2eb03be3f442c98cf312f90bae17580d701a20c94679859f0b3a0c4c1b98cf4864b03cc0128ad085d7035c03f859301ae0344181824b064a0baa194c5b90bfe295c3ba432581ae0ffc1ca42618b7209842ff85fd18722a9c2438bbb144d0c7e0128c7c85df06940d942d3804a024206bc0d7089e30a465a82b9812207160798024821b05f415c40d781ae092424c810d05a6071215cc2cd02da0ae2169c05d0b3a06dc0d981a505a6164c175cfd108a10b4e1ae851d0ad20dda15cc2431ce9035e124859d04a2106c7d080d7040f087c2b083b881af094420c82490b3216a406b8375040d035e12884190836035c83882b881af094420d824904660ddc0d981a506b6035a15cc3bf12f90ace8798b14855b28d45078a1f0a6a289a14fcb2f0a922b7214ecaf50c6a2c742418b0684bf150c46d422d8b26167c7f742138712009a106cbd91649081e29381b683ab267c4d741c98392141c2848f2c83933b342828ed6838b0df412841759e0a080c774410f817a034a086c10f04a103862e1828909390356254849681a70cbc1fc40bb8b9a3642037c5e508da0ef2019c59116a90096069887900de035401980bb021a009406984e4804b)))) (q (q (q (ReplayFast.packedGroup 6 0x3b2c01e8d29119a18fc81680a9967e0362038c0031ba6028c075403d81263b2c1b68ecd1daa00f40768071205a05140a48e07167e3b4a038c2f50dda0b6201ec0351b2600f41b68ecd01263b2c17a804f0006374c1cd81271c8a01840528070806b000c0498dd30286391408c803106ea34a47658039006a0e6c054412d967e109433986ff04ed024e0018dd3025a364c1b28ecd06de3b440188093023639941b98d29052a18fc0a28e0700260362096c3b115b104a638486a10a6103b60018dd3014602941598e06806303b4018812586da3b32018ced10006374c01883c3024a04d4765412586e603b676880031ba600c469483a90069036e0e48ed48153000c6e98e45023234a40528b1b0c7e021c08184530729010e01f80ed1d9a000c6e981250c7e191480a86570086044c08d8d931b3e118c76980130151010e1b78ecb1daa396c76b85691d8a036c0214125800607ec6e940ed8006374c1ba8d29005602546a08ecd06ea34a404a80031ba600ac722811507aa0de40b0836f07be336c765863f0ad640548168df504ee381c0a9824a81b7026c5d540af884a02a60a58e06811f0db40d9404b919a0d4c1064043829a3b22001c00308920ae461f8c3d0006012c6c98043011e012c6c98003026e30f461f8660811f194403d406d87360ec415183d88097000c08984b500da34a40258e65011a058c58d404b80da012c76581130006049472280eb098a34a47688029006a2c6c1cd839f0c7e3b3c0438a071be501b6161804b8096024c046803f1da1012e0898003096a012c1ba836d1da23b341e182a48097044c25a8d29071a3b442628e6502c21a3c8559148807f0dd46944035963602341a34003800602a461e8c3f006a3994098812f06ea296a01aced5000600fc6c980a9022602bc76580351d9a0bd41ba8d2916361ad431f90150e663b5c2b482c51d8900d66c9808f006a044c1b58d291636190484283ab00d900fe0548003007e02bc7658c3d187e179c6fe812d026e04a40ec8e650bee149c7228ed50aca3b140308ed70136080413683d1031900fe0578ecb01da3b3c02580ad007e34a476a818b01b6010c09c8d92831702bc76580ed009600fc694802f1d9e044c0c58d93163602341d083468317012c05680ed00823192025ce0700963b3a09cce9709ea28f2025c0af1d96000c1ba83691a523b341e481ef00060da4766804b084a04e4769415982923992080c02f0096025402991490c7e021c34e81551d920abc0a781011c8904e600183691d9a0f240578ecb06ea34a40178ed500ca04e431f90151bd207240aa8ec90292399419a85691d8904e602c8d28815f0dbc001408b813a073a01fc0ad007e0ab2023c38b1a51000e76880ed008e399404e80031d96022c694836d007e3b3402082f501ba1b2c0578113015a391470381391da605640af82cf0316107c228860b02aa3b2430c819c8317085459d41598d1e0944833860b1b062cea09cc09d096e004c806408b8152000c76588cd0c8a195c732809d01da30fc089838d1b2604dc09c8161096e3b4c14d870b08a1000e73280a90006062c703400386ca3b341b98d29013a03b4001841f084a1144769860b011612cc2298113200237cc068c14f1c8902a607682b8808f3b4407680a91d96011c1b983651a523b34068814901b63e1c76980a11c0e109421c8b3e81a33b446948099022604b40928d931c8a00a458d863f0c82021c842806d0e920e6c767830301a209bc0508a07020502a607680a91a520db4766804107860374089812d1b2600d409ac3a702b102a60248099119a18fc816808702923b4c0a28143028e0f147038e451d9237d40548643051e0adc4418483020d03b609a8ed1081230f461f841b08323b2c11c839b05a634a41b68ecd1daa0b7c07681c9077e06bc12a829285bf0bd437b865305b31ce474b42d3805e2334320865306423b54163c4f51d2d08e609a8ed10472113445480091da908e620d83a51d950636766836b1a5104d620d8ecb026a3b3c17b840906ea34a476a83371d2d04d620d818d1daa08e42268009026906361cd8409187e0dd420d8d291d9600bc16383691d9a0c6c32e864916360f7c6c98097031a3b12163cecb06ea34a47328095005e0da41ef8ecd0c82194c18d42c583ce3a5a161c3731d95062e0208173815a09ba0acc0931ca201b2075c1451c0d03660a48ed280e33b541cd807b03b206bc3a780711d2e3b0418b831902e6062a038c74f1d2e3b0401d84f502e601c2057c0af01b2037c08981290812364c1d38654803f03ac1b68ecd009e0dd476883c3013a007c1b98ecb1c8a374c05281151da612dc1528d9302b2081e0a88ec882b3018426380c71d8a3b04085c1ed03a103ae1b98ecb1c8a374c052811500c205640a98ed306ea0db47688ed51d9a092c04e84b7009e0a946c9803d01d603d40a882071d92131c0638ec51d8238ec3a78e970dbe042c23f84f50176125c0ef40eb813a107c59d90670e1203aa15cc04101b90ace0a58e44855b010406f42a5874e31e41bf429b885e0a6c76642a387823b3a14dc41f0862000c703406b8c824214035413f827e06e45e3429781e21d32112c5c70b4625bc26e833f044a30dc14d418383060a5a144ccdf10cd0a0e4ed8197081d0a0655c819712bd09f61e283cb1ebd09c6020886484df) (ReplayFast.packedGroup 6 0x1772008c053002220fc2a3888880a70244445404b8096150c37985470d9e0024020803100a63f043b3869900ba22144188bb304b2276444b8dd50df606e406b405d8a860104004854700960304029c031109620fc5d980bd01c22e62025c5470a86012c66f8b391095012e2a285430122229200fc0b7003d011e0788fc0808b134c0fc403f8c2e087c130403380660fa467240338942050c0a380331b95007600e844d007e042446d403f889a00745c3403d873604f200ec009021200f401f85dd0ebe007421f8045008e20c444288c10e3a353446485e508de18b402e4047808a007421f88c1007e09ec018888511b2363405e81c50109011600e843f118200f42ee875d1ede225c02288dd0eb22212022c449007a007401f843f118201142a9834c808b225c2ee87650d0e20c41218fcb0d5227d4240817d11b900fe012801d087e00fc08488c0807f00fc00e803d021216c42eb875f10ea20c438e86bb110a353402088c900621bec7dc810f12f900fe00e803d087e0094066887511823db47b884bd110a08bc46e401d823a039401f8041006200741cc80d3017a23f4021c543111100fe08e83e5065e2924143403d889200fc46788d1167200f201fc4491c1100f62a288a280730104018c76d10c22ce42ae885880030004236864b0062128c2324031976200c41c9402980520f2c1e98f5280533d441e68f58803f098c07a40018072187400f83e90886113c4cc8b77089200c42748041186e370c61480dd03a201f401e8001007e017c27d81ad034e0a3426f84dd13de06841b08157090a0284021808d00520a546dd863f1bde37dc6e88b491bad010e6818cf703aa33ea01fcde51bc6379c6e28b75001204a201ec0410a6d00e630e84c114ba286a01ace8d05a23d0a018c01f07ce00c423b80d4806318741f38594803f131430e856d14ba158c25481470e0a2d52009c47f054e01d409f81f680231844144400d8296054c05c846680070034694800300223b3c1b483651da23b547658099073a0bdc01a400d86da000e0068e65028a3b340068e651c0e000c21280d88007004c0088ecf1d9a000c3358701070e007c76984571c8a00340a18e648007381c0018cc31ba5007e00681588027000c6e98e07014600447678ecd0792003473280131d9604b406c40139c0e004c1b78ed080270e6c0088ecf001a39941cf839d1b263b2c02282e5024e044c72280031ba6028c0068e6500223b3c009866b2032040c22b80d88027000c6e980a31d9a00340548e64801b00340098ed1096e0044767801f1d9a00c4765804b06da34a200fc01f00623b2a00fc0111d9e0be400680131da212dc04e83cb073a012c1ec8d290e12007c83384108063004c0188d93001a3b4425b809d06e6011c3478709007a0582009c0111d9e000c6e980431d9600e4009837506d234a4766809507be42ac1184013802600fa00fc00d0902000c0578425003d004e04080031ba6010c765803900223b3c00683cb07be18fc1b48ecd057a004c70380531d8a15a406d405383fe081a021c0531c8a052c00680031ba6381c1b88d29005602541ef863f0026010a029c00d00223b3c0018dd308ae336c1b88d2880870d8c766403d822601b4172400d801a3b4a018c0031ba6046c018400d801a0044767808f1d9a0f2402780650006374c1b783731da234a404e802b07be011c31f8679205a0554764833513ca053c0a98e451c0e029408a85fb00a61b84073400d80223b3c0478ecd079201940018dd31d9600341ba8d29029e054c7228e07022a0402006c08f1d963b3476a80d100223b3c768809d0006374c01c82f90792013c03280a5022a00c46c9803d013e3b1474b8155001a3b2437680c70c423b040b7810a807b0e7401c82f90e121bc4278831c806b0b1c5214011807a00446c980351cca000c6e9811b008600c201ec0351cca00446c980031ba6046c1b48030802300441d78ed1006a39940388ed3096e0f1401e8ecd013a0e6c1ec836d011634a2038c03d1d9a00d473280031ba604441b68e451a52336c2298f96807b00d47328011075e3b441cd80711c8a01840438093007a0554764820503fe3b140f6807703a1024e01a8e6500e23914030803d00220ebc768839b0126292404381551d92074c10240878786013c6474071829e00f600883af1da2024c76583c3006a399404e839b0006374c7698071096e05841ec81150e12391483380af1675004600880351cca000c6e9803d1d9a3e644fe845306da391466d8d28807b00f46948d7d0436004401a8003029e04ec2398394807b00f476883c301263b2c17a804f0022120401a8e65013a000c6e9803906f2233415e863f202a021c59d85bb029e391403080a5022a1adc08185fb0c423d8c1f9822909ae3eb2008c0351cca00f4768809d1da612dc03881610226086c0088d2880e3024c765868f2156233469481250d16024c765868f2156233469490671da600d47328003167602bc009801f803e381a01ec0351cca0da402140358006374c0498ecb007230f461f80351b2600f41b48ecd06ea3b540758ed700e2396a075c3af0aca04cc5f7839280e3387c694403d81263b2c768803d1a52012404c88cd0c7e021c03880eb1d9a0c240a28e070292050c0a38ed31c8a1d6c76483c5051e0adc0838453073103ae07580710126)) (q (ReplayFast.packedGroup 6 0x1ba000c03300be0b3c012800100c2018c048881f008e1d7c36780ae800300cc00480010e8a1d842ee40018066017c1678025012200043c680650aee15f402e875f0d9e297402f8063103622fc3e940658066017c1678025012200043c6806500c615042a780a3103602a43af80468153017c03080630d9e1ba43e940a38066017c167824e800300cc02f806500c616bc5cb805d10361d7c2a3854500021a043d987f7102e337c08f87ac812300cc02f82cf004a0104034875f0d9e1d0c2e4878d00de02442a7845a8123019403180a280bf00cc05480910012017c0598bb90f8d017e01980a900be065c2a18047103e0b2406340b3806602a402380f10122017c059881a8123024402f40c797ea1e32059c2c913661e32054c05f01221d7c367804101521b3c2a1806e81532dac3de40a389a61502048c03300ca018c27f8fe3001202440c083ad1e0101be4328b670fad017e034805f0ebd01a601980090bb9017e3678041016500ce068877d014601a40328033008201bc069844100be1e843d287950f3a031c7b2405f80de010401980a90062017c40487e1023e19fc84f80cc80bf02a43c0805f00de028c3c3806100ca047c0ad867f0cee1c6c3738beb08b9034e02080310066034c06c878281a700cc034806100ca1e843cd830b018f1c8c34a8b670f2d01be051844b01460184032806f0cfe1c6c84f80c70616117c1f984450ff1031e0208033019a1eea037c04100d21dec06b878280bf1e4c037805f0f0d02ce3db8b670f91017e05980a30066017c0698001018d034e0308065101a0c2c23087fd087a2012063c06100ca150c405830b08961fea02fc0a300d2018402f87230d121a5400080c70a860484225804113b5031e054806100c61fac057c6e90fad01be019806900c2019403787ad0f42155c3918695015d01be01980a9018e047c070867e8067010c034877b00de028c06980d50066112c40b403380661e1a06ac0d300c2017c06a8041006600c41e388b081ab01bc030805f1002039436a867707ae0352072c06f16ce0352069c06f018e028c0308063023e19fc84f8b6705320aac06980d580821f02069c11f0d121cd40e38b78818f02a43c0406f814602a40308063016601bc3eb87eb0dd21b5433b811f089e204a037c0a301520184031806f018e185c06987c90f6e0a6455984e301c9034e03080630dd21ed42a282170f99031e0378b67018e150c3e940c7814601bc5b380a90f9202cc03280630002220c08f86850cee151433a86e70f9a2e5c618878d044a1f0a037c0b300ca018c36986d50cea19dc2a18b970f1a01bc063803080df02a452e87e7023e01bc40840c7814602a4030805f07ae29743f387fb023e112c40840b380d2019403187a9015e1b4c33a8543172e1e9c52e878c815f01a4054806100c61e5c3748798814701a43d580a90fda028c40a811f0cfe427c06387d880d301a43ec80a900d21fb402087bf015e1ec45b380d50d9e02f437181410fea151440e40af815e01a605480b300d2034a072c7c505621f0a06dcc6f16220e6203ac14f01b501a603480e500ea0cc406d844700d2017c0328075043a03942488db280eb039410e806901ce2c5c03a80db829a2de203ac2a7162e017c0318b83029a365c55e806300be2c5c0a58d711b3a2e0c7cc80db03ca109403a40e7843a2eba072c21d00d2018402f8063029e0cc45d78d7a80eb1f7c40382b10f9d01a615385a301ca183c48380e50c1e01040348b7100ea039c0dd80ed01d615243f940eb80c20194075830a81db15243f840eb81d615243dc40eb8e461a545b385490f99039e072860f008201a45b8806100ca039c3e9880b0f7a2d9c36a81bb0cfa0c2c3fd40e780d201d461b806100ca018c1ca81d71c9103961538c5500d22dc430b81bb00ea018403280e50fb6203c3fb880106161c8c2a4869510362d9c30687c081cb0a9c62a806916e2185c0dd807501ca038438680e70fe6151440640e780c201942ab84870e4619f434a877701ce1f243ee8b6717120fbc3db827f0f89039e03080650aae1c8c34a80630dd21dfa072c06100ca018c3f28809110622c45da86e880d3185c03440e180c2018c84f80e10fc2203c37487d081c3427c38d806100ca018c2ab845f09f21f6a06dc14b1f32168c2e28ac7036d01a609582a70b4601a42fb40b381b60a9c059806996e201a40a181d716e2052c0318bbd0576053c63540db8efa152c000878a81b314fc3c240d780c2017c1eb80308147028c0008818818f2d9c06340a981521e44020878501ae11343c140d780620194030830b0e461a545b3877e81ab165c5b340cd96ce1f42054c0cd0151027e145809e819b033406a80d7046e034a06bc24512f90356069822104ea34e2069c77d01a3151c3c740cd8542186c2d189068153179405487ab08e620742a18671103102a605480c780821efa054c0a90f6202be2a3881c815302a437d87fe8153018402f83d70cfe427c5b387d88147150c40e409f9c8619ea049c6071c95023e13282f0811b0a0c5d38ba90bed022e05c801f0b41021e05b8ba0810b150c582407d8082272a03bc147045501c630b8bde80db14b432340438022010c4428889007e151c41f404b80820a32008c043110a0044446888b1112012c000888280230044021888480bb03c42ec405381e2) (ReplayFast.packedGroup 6 0x431740298002414200fc3ed09161802007c00f1196150c464400f81820574465400d801a07840f38c56801b307c0ee8c22801700d4005800f001a15a400f40218bda17cc17686d8803f0f3c24083cb003e0da401080290b2209ac21b814b045a03d2014c3cf09020f2c00f836903b200840e9819900520154015814b04d20c44045842d18c202dc07e80e880570da401585230aca15542b1402b89020f3c1e580b3003d00a65c78c6303ba31ea010c1d91e0e06640658ea6803f007c1b48f26803f0da400f80b5015a394c6f58145070a3a2200fc05506d23c3c66281d902a23cfc010802b0052052c00f814501ea394c744825304d209ac76e864d03ea37ac77c8fa51d6216840f38f8b1b5a179c234402986d23c3c0ec805100523be2028c437085a01541b48cc502fd00ae02a8369198a0764015842d086e00a40bf8ef88057054479f8cc500aa052c00f814501ea394c744825304d209ac76e864d03ea37ac77c841515b50086011836903b20084014c1db1d6100860e88ef8801b003c0058035079e1204010800d079e0f4c1b48f13005637c40a280291d1900ae0ec8dfd1b62079c75a400d87a60f3c005800f0902008401a81d9001a3cb47ad8223028a3a340148df11bfa36c402081731d6a3d2c3a880f1010d00a61c2814b1cad00861b48028801f002c1e783d300ae002c24080bb00160f3c006800f0ad23842007c1d900d500361b4800b806a01541e583cf078a0f4c04180890016386c7168e371c4e00346dc806f179a07641798365086610fc223800f016210ac1238e0518ca037c6bb801b03c20744707400f9c4638d47d28e0f0012381427f84f5019d00361e283d31c6e0f3c71383cb1c5a2f3402a808301120764240802b001a003c6ff80210a02146c0518e0a80430bcc1b2842b13de0c445db847116722f9c00d8a03077d003e716800f1c6900361e283d31c6e0f3c71383cb1c5a38d40448481001a050c6ff800f801e0bcc2238009008d003e280851b1c1602440fd400d8b3e0c24007400b83b20f3c1e2848100a200347948cc1001601740a880a90296008472a405d890210dc223805d009628942b1405d84ce02a2005c05d1992002c02a814b06222d84630400b885a015400580b701f90176664805502960c4402e8edf04d21464045405d831e052c72a8b0f0043371c0a28ded070a3a2a006c05107960f140418089086a0d940068f2f1e4a0c24179802f06ce14040348002801b0d9421a805507960f1404180890042140428b85130a36003466a8f4d1dc6022c0178253130a0f7a006c3c507960154010851b0a0210d41b2808301123e5c5ed8471001a017403082530a02066c351866900c901767748edb01e23a7427a806d00c5014602a83cb079e0f141e9848100b900d602a83cb079e0f141e9848100a200d471b805d9e722f747ab8021086a0c240a5800f0b22166c05c82690a3d00d6028805f059e0f3c1e9808301120764240814506d20dbc7968e8d00523d2c01783df0c7e406c0a880351e2602bc6f8805d033236c2057c1a71dc2021c1298afd1d69021e0578dc680bf01441e783d300af0da47154051879e120402f805100ae021c1b48e10810f021c05dc3690581021e0ec836900d7066470081e71ae5015e028805f07960f3c035805706d23c1a02bc14502a20da402b8e7680d7014402f83cb079e12040a2806b06d2021c0ec8fa51cda3a2473881dd13de0ebc6c5408786d2021c059c14b0621021e787815100ad01ae043836900aa0b3c0a88145079e1204604806b00aa02cc0a28c0900aa318413180af888e012a043c055059e05441e583cf015e0da402b8c7b017610b4630808701fa2d8205dc055016702cc1348b0e80af0b4402b8f3e815f0da40a883cb079e02bc78782d11e7d02be02a82cf02a20f3c240805718f601ae0358c61015e02ce05985df009502be24080a98176158a035c15104c6012c5bc856280af0b440ec8057033236a202bc1e71d55014602f83cb079e0f1403580510152015402b80211e5d0146041808900a202a678881511e820b440a28e8a80a31404167805500a210d428d85170a260d94054802f07be18fc323901b0cb202bc0da80b38db2022a057c25303363ba4078852e81533c340a88f3d028a0b44743406b859e386c7168e2700d6146c02881b080d738d470a836505e6388c22382db0096191c07886590a6213d4702405f859e0f2c1e783c5010602242b4805f1c3638b471380a906ca069c71184471c1600bc025806b07be094c183406f8a02146c705806f203618fc5d18e0481530c241b2836705e6388c7058501005e028e1ef80918c7e406c037c1bd00d705c4702405f83b215a41e583cf078a020c044805f1e523cbc21a830905e60d941b385011e4a000c017806987be18fc80d81bd14ea05bc0e88ef080bf15a402a83cb078a020c0d3805f086a0d94030802100c6361c0324021886a0bcc1b08cd5004206241a440658a020024297406387be2e8c0178eae80c3052c02a83c50106120413e8ce11dd23afc17983110a02145c045825302f1017e2b483cf078a120466081d90ad23acc028814b0ace3bec0f08daf02f60dda02ec06b03f5011e472825f01e62ce445440338452143c2c086b909ee26f2009c0bd002500462ea8010800300042a180330ebe01a2019c0410d9e))) (q (q (ReplayFast.packedGroup 6 0x432029c0531a8e0f246a2405387860f046a1404b80da008c007801d008217242658046801338940e5800904ae024c79f4047808600c44c48623069a129c1f785bd006501160408099012a373474a8e8b02d639aa016c02d008a073c1ed40459d7e3a8c74e8eb30406096a016c02d1746018c32386490cb2197c1ed8043006208a40ba8001030e261c4238845092620f201ec1c30d2e23c452c8a470702045c1e180990e822e8a01cc0110b82184424e81ad06f500be2238010804b1704223806d0b9201042f1803d04de2f1407b4023804601b4017897c80470114238802f004a004402085e312e60f9430580230552069c03f8073030500be008802f07ca01c2017c21f00520dd401285c903e207cc11a81b0805301c40084025802200942578b78804b00440e98025008a07ac4b940258022170401781d302aa0534201839308d217d4239821f00dd004e2278010800300042984011808e000600e81a1010a004444b8789004a237444282b10026004401c80850001004e07885ad00520764124829707ea30bc1e98012805306840484013813600a2008c165050e012c045819700a61d7c36786bb00260042025c2871852322400e808b047a03740cb80f102da150c86f8c051b9d00a610080288027004c3314003800601f2024c003010d01160018078807b000c15f403580060412017c00300b500ae00183048047000c16e402180061682006cb470055000601280210046076400687670d321d743618f6f10ea1e244af889716e630ac64c81fd0001008e012800d0ebe1aec3b3869910ea257c42581e9112d008601288dc801b3f346f0400b83c62aca003c09b0051000e00183750095000e00181550015000e01785870b06001c29180030b4600345ab8c731952310404b81fd036a32dc28488e101e2065c01e852a801b023400584ad00062ddc2f6858b0be6001c005800d029227841768034801b1bbc04640078016053c0038b3d001a000c5a7800b0be617b40aa814916ae2d041768035033e075c0108b44801b000c0038b4f0016172400682cb033e05240a78b57168a2d0459e81d700430a445a5400d8b4e00940018007169e012c1f285f30b4606947b3801b004603e45a5839303e22d145ad8b6300f6076c59a83a11305001e2d3804b07ca000c2d285f30b4616a40038021004a01242e481a51ece238400d81f100f600344ae898d130626944a68227062e0112024c021005e160c2f6858900d50086003800b000617cc2f6815502920bb401080a8806b16942d18280800f012c00580030be617b40d180350292023c005814f02a6000c2f6856f0a9e094c1f283e907aa12041b78007009203c46438bd317e6025c19140498b46169402484b90e5a3dbc301829e809316942d183ba806b0e8c03b402f86d2012a005c0550096000c2d185a706d20dbc0058c83197e0b6c3239039005e2d444fc402f8006320c0a88cb30d820514609400b80060dbc1b485a30b4e27e420f8b5101c605440058c7718f600bc17a83cf069e1bfc32483df012a05145fe400b80160f3c01a8ca504ee2e3416d4035879e025c0ff80688017025c0248cbd19520b6c0ff90ab04da002c01a408d809601de2d185a713f1015602585a30b4e27e402a804b06d22d4202acb6900062d3c02585a30b4e27e420f843516be013c1e7836f16b609dc0a886ff16ae07fc02a809b028a2d02025c0031c6500f635086b304320b3c025400d800600345c28b7b03b62e02003c00716b600ec5a24007805e00b4616400380ee000c0d685a3000e011c0468c1716da02b404a9107096a192432f803d02ca0f8c1f08ce0811b168c02380f104461b62001c0770b46001c2d285a7193e30040018b53012a011c883802501e2191404686570226057c0cb8161059e257c460834b11b9000e2d185a9193e001c2d285870b06169c0d4800306da3244284852311c2019c255803111ae36fc45a4077815e001c2f885830b1617b42c48147029205140a1807704e6326c233808d02d2028a057c1a70b460b8402585830b1605140a38278815b168c2d38450814716942d1829d032e077a046c5f10b4a17cc2f685a30b4e16a406e808c801305c41838ba2800f002405181ad184e000c64f836d06ea32440038c968013168c02380ad001230d2056c223014606cc36c80f118a2094c10f841f015a15a4673820b15fa1a8c37f836906aa333a056c17116da169c01285a5070633842a78099174618fc324901b0cbe065439d80891eea0f6c1cd81668147069c11185a30b4e028c0238025059a02a60ce8c8c8147069c2d18c9f01e2011a045c54304e1017e210805e804b022c0124091850e0d32045c08b0baa0e8c228408b890a009200bc65f002d00960428024810f178c06481a4810b32240b2407d8082178c06d406d81822ce4036406f81de07c2033c067010e2b0a033c07d00de337c498806715be02145f8861711c102160428aff051201ba033c08500ce2bfa037c06f1329021e2a28b0480df151c582403f807e2a3c5be81a1151500fe5468b7d151600fc59c8bfe80db157c290884e80d712c42468e02808b265c02289aa8003000425d406980020cf2032c001201d018e000914e80c300040e6405f80022d0a02ec0010e6d015e0008b8a802f000400b4055800203ea028c0010d3900d6000906a8057) (ReplayFast.packedGroup 5 0xe41f68755180501460128041006201442a4854b008e122c4248e211145011e01288471c422282022c0410062230401b88cf09160142021c04100620074023802f008a22ec46e887d118a0fb426685bd006700cc0214045800200844714011808a0042028c227056a28cc476824c80233f44008404b94420042024c73f0021006600c895e808f182c00840458b8a004201fc019155500f600c88908073006401f40378032225a01ac019112900b600c889a8057006444e402980322262013c0191081006e00d882a804b185c0084021946e004200dc01b0006004c0108019116200fc393849b0e5a3dbc5b2854f002201b439f86148037006c03688b28037004400d88b1088a22b2011c2850021006e00d8021800222ea00dc041003200fc001854310ca283486d86bc8033027c00840178b6a16dc033401587da16dc319400f844e16e40bb400988e6003a002c5e5001d00060008003980e0042000c5c900221704011801d005e01245b780010ad216fa000c029007200442e085c900da008c00e802f03a6012400781b1076a070c5b780030ad2009403a802106c203dc00d8d07014200641cd803d022600240298055002e000404e8d1702e23452000c005002a015c1ed87090e0e199c35087010426070469b8cfb1a4200040c280c4801300440368023001e007401780410b92170402481b116de15a4012807500420d8407b801b00320e6c05083150006070c1da81d3004e02640044027805600dc00a800500b218fc80a8027010602541a88e950a1239aa013c037005a0f2402384db004d00ae7458f4f1dbe3acc04a806105fe011a010c0110b8201042f1803500560dda00dc011005e008c2e0801d0b9201242f1804100da06c45b780750ad2009400181c3076a074c007836101ee101c18a804b004208ec00d816f06860e6c00b80450012433c3238659006e3d54759800109d6011a01bc017008a433c31f901b005a02241e48f5f0c9e3b8a016d0cf0c7e4054683802d00a20bec0ba850306a100261cd80110b820ed4683802f004600742e48049008206c45b780750ad2000c0e9800f00120f0c01683db05f61c2438390670e020d44269821280130e6c0048e991dba20841e0874080130e6c01b808907820024758403780ae0f6c10187091d3e42ac41040179a0e014c02a80171a3234c4695809d0406015a00bc0171a9634cc68d8d2d0a12027411f401785f2016c68b8d0d1a3e33e404e80a5006e005c1ed405b85f2016c2848d1d1a6e344c6828043013a080c07f80371a4d016e6f486fd20ce264c38485f90379015669a8d2f1a8e34446808d251a9e351417c80a5006e)) (q (ReplayFast.packedGroup 4 0x742de82271166237401b8789003223040038a3117760ca401083ed0ee61dd43bc819119021aec353869909aa14347dc82d7084e030c05f809b092a0192004c00300da11d2002c005001100360b8800c8017007400d40078a9e012403680030c4601041198045001e013401f800b099a089c2ac855b0b6a0ad4019865b000e00a43718755084200bc011400f807e002c11385590ab6010c7ce8123001d01162a8802c808700fc2a78049004d00fe2a5800b8aa2002c036803e801701b415a82270a9e002c7ce86a50dca0b5401281aa801715642ad85b50a16002c36886a5008a196a005c5b50ab61564021850b009615440058a668097089c12082e918e21a7c35c82110c6602ac210805c808b0ad411386d10d2a1b3c7d486ad0ef21b8c7dc80a716e60b5c02f82d48087153c0214007921e001c519404380da012442540238a9e008a019c6a50dca00a616b800705a9003e2668227056a16d4007825d0d921a9433686e50a220b540278006804701b4012803d0082012401888c1108e061c2b7820f0d3d00460088023037d00860c9820106510046001806d0021005e012840a8013002402540118022004c00e80210086005c0208031005221c443a887710de13341f68032805301040188017044e01140288029006b1334012803d006a) (q (ReplayFast.packedGroup 3 0x14000800b119e230400c887511ba1e241f685b70916005c392822711b20934519860118e200ec05f81fd09b20032005c001005e002c2bf8011044e0ad42dc854b0a92011c2458017003e13bc638400b80da004c706400780da001a004c01d0411001e01b85430059001600e800f099a002400080310036005401c88bb0016001c3188021030e0fcc0028844802b007400d802f099a16f41138001004600ac01a801518521ae45fc80268047006c1f684cd0b7a00841f682270002009417e858110a20c5c71088aa8043001c6408c94803700bc00088c5007a001c31881870a92011a007c009000201b40018031005e) (ReplayFast.packedGroup 0 0xda00240368003000e00bc00980410062)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30388 : (runProg 6 (evenMask 217) (s30388,get4 s30388 0) p30388).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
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
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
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
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h46 h54 h64 h76 h79 h82 h84 h93 h100 h108 h116 h117 h120
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s30388 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4587,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z1139 7),Z5442,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2125 121),(R Z6310 u28 28),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7208 u82 82),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4816 u12 12) u76 76) u93 93),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1425 84),Z5603,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2401,Z6516,Z2401,Z2401⟩,⟨Z3452,Z7455,Z3452,Z3452⟩⟩,⟨⟨(R Z620 u15 15),Z4955,(R Z620 u15 15),(R Z620 u15 15)⟩,⟨(R u65 Z1689 65),(R Z5803 u117 117),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2613,Z6743,Z2613,Z2613⟩,⟨Z3663,(R Z7676 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u65 Z856 65),(R Z5264 u117 117),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1879,Z6054,Z1879,Z1879⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6926,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4734 u12 12) u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u120 Z1223 120),Z5487,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2202,(R Z6356 u82 82),Z2202,Z2202⟩,⟨Z3317,Z7266,Z3317,Z3317⟩⟩,⟨⟨Z387,(R (R Z4850 u12 12) u76 76),Z387,Z387⟩,⟨(R u126 Z1542 126),Z5632,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2430,(R (R Z6564 u28 28) u116 116),Z2430,Z2430⟩,⟨Z3505,(R Z7506 u82 82),Z3505,Z3505⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5002,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1738 u36 36),Z5841,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R Z2662 u116 116),(R Z6794 u82 82),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3739,(R (R Z7739 u28 28) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R u84 Z947 84),(R Z5294 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1931,(R Z6116 u82 82),Z1931,Z1931⟩,⟨(R u121 Z2964 121),(R Z6992 u28 28),(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4771 u12 12) u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5516 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2271 108),Z6414,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3352,Z7302,Z3352,Z3352⟩⟩,⟨⟨Z459,(R (R Z4870 u12 12) u76 76),Z459,Z459⟩,⟨(R Z1577 u15 15),Z5719,(R Z1577 u15 15),(R Z1577 u15 15)⟩,⟨(R u108 Z2485 108),Z6620,(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3570,(R Z7568 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z704,Z5046,Z704,Z704⟩,⟨Z1758,Z5970,Z1758,Z1758⟩,⟨(R Z2745 u61 61),Z6857,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3800,Z7777,Z3800,Z3800⟩⟩,⟨⟨Z1036,Z5351,Z1036,Z1036⟩,⟨(R u7 Z1981 7),(R Z6196 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3045 121),Z7063,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4311⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4793 u12 12) u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1367,(R Z5565 u93 93),Z1367,Z1367⟩,⟨(R Z2321 u61 61),Z6464,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3390,(R Z7402 u82 82),Z3390,Z3390⟩⟩,⟨⟨(R Z492 u76 76),(R (R Z4896 u12 12) u76 76),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1649,(R Z5764 u117 117),Z1649,Z1649⟩,⟨(R u121 Z2542 121),(R Z6682 u116 116),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3614,Z7617,Z3614,Z3614⟩⟩,⟨⟨(R (R Z780 u12 12) u15 15),(R Z5222 u93 93),(R (R Z780 u12 12) u15 15),(R (R Z780 u12 12) u15 15)⟩,⟨(R (R Z1817 u67 67) u103 103),Z6004,(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u120 Z2856 120),Z6892,(R u120 Z2856 120),(R u120 Z2856 120)⟩,⟨Z3860,Z7836,Z3860,Z3860⟩⟩,⟨⟨Z1082,(R Z5423 u93 93),Z1082,Z1082⟩,⟨(R (R Z2056 u36 36) u56 56),Z6252,(R (R Z2056 u36 36) u56 56),(R (R Z2056 u36 36) u56 56)⟩,⟨(R Z3119 u116 116),(R Z7131 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4623,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u7 Z1146 7),Z5466,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6322,Z2136,Z2136⟩,⟨Z3258,Z7221,Z3258,Z3258⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R (R Z4822 u12 12) u76 76) u93 93) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1435 84),Z5610,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2406,(R Z6528 u116 116),Z2406,Z2406⟩,⟨Z3458,Z7468,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z626 79),(R Z4962 u117 117),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨(R u65 Z1698 65),Z5817,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2623,Z6758,Z2623,Z2623⟩,⟨Z3691,Z7699,Z3691,Z3691⟩⟩,⟨⟨(R Z885 u20 20),Z5271,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1894,(R Z6064 u28 28),Z1894,Z1894⟩,⟨(R u121 Z2952 121),Z6937,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4025 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4738 u12 12) u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u57 Z1242 57),(R Z5495 u117 117),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2214 u44 44),(R (R Z6364 u28 28) u82 82),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3321,Z7275,Z3321,Z3321⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4857 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1547 u93 93),Z5638,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u79 Z2437 79),Z6574,(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3521,(R (R Z7525 u28 28) u82 82),Z3521,Z3521⟩⟩,⟨⟨Z683,Z5013,Z683,Z683⟩,⟨Z1743,Z5852,Z1743,Z1743⟩,⟨Z2668,(R Z6808 u28 28),Z2668,Z2668⟩,⟨Z3756,(R Z7749 u28 28),Z3756,Z3756⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5303 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u54 Z1940 54),(R Z6132 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7002,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4777 u12 12) u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1336 u82 82),(R Z5534 u93 93),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u108 (R u100 Z2279 100) 108),Z6426,(R u108 (R u100 Z2279 100) 108),(R u108 (R u100 Z2279 100) 108)⟩,⟨Z3359,Z7337,Z3359,Z3359⟩⟩,⟨⟨(R Z463 u12 12),(R (R Z4877 u12 12) u76 76),(R Z463 u12 12),(R Z463 u12 12)⟩,⟨(R u79 Z1589 79),Z5732,(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨Z2504,Z6634,Z2504,Z2504⟩,⟨Z3577,(R Z7588 u28 28),Z3577,Z3577⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z5202,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1777,Z5980,Z1777,Z1777⟩,⟨(R u62 (R u54 Z2789 54) 62),Z6871,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,⟨Z3820,Z7786,Z3820,Z3820⟩⟩,⟨⟨Z1047,Z5381,Z1047,Z1047⟩,⟨(R u7 Z1990 7),Z6210,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3055 121),Z7075,(R u121 Z3055 121),(R u121 Z3055 121)⟩,(R Z4371 u93 93)⟩⟩,⟨⟨⟨Z267,(R (R Z4798 u12 12) u76 76),Z267,Z267⟩,⟨Z1375,(R Z5575 u93 93),Z1375,Z1375⟩,⟨Z2345,Z6476,Z2345,Z2345⟩,⟨Z3422,Z7417,Z3422,Z3422⟩⟩,⟨⟨(R (R Z515 u12 12) u15 15),(R (R Z4903 u12 12) u76 76),(R (R Z515 u12 12) u15 15),(R (R Z515 u12 12) u15 15)⟩,⟨Z1654,(R Z5775 u117 117),Z1654,Z1654⟩,⟨Z2560,(R Z6712 u116 116),Z2560,Z2560⟩,⟨Z3619,(R Z7625 u116 116),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z788 79),Z5236,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z6018,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u120 Z2914 120),Z6896,(R u120 Z2914 120),(R u120 Z2914 120)⟩,Z3866⟩,⟨⟨(R u54 Z1089 54),(R (R Z5427 u93 93) u117 117),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u120 (R u100 Z2073 100) 120),Z6268,(R u120 (R u100 Z2073 100) 120),(R u120 (R u100 Z2073 100) 120)⟩,⟨(R u126 Z3198 126),Z7139,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R Z4453 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1196,Z5472,Z1196,Z1196⟩,⟨(R (R Z2161 u46 46) u58 58),Z6332,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z7241,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4829 u12 12) u76 76),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1461,Z5616,Z1461,Z1461⟩,⟨Z2413,(R Z6542 u28 28),Z2413,Z2413⟩,⟨Z3472,Z7476,Z3472,Z3472⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4975 u93 93) u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R u65 Z1704 65),Z5822,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2637,Z6774,Z2637,Z2637⟩,⟨Z3710,Z7713,Z3710,Z3710⟩⟩,⟨⟨Z932,Z5277,Z932,Z932⟩,⟨(R (R Z1919 u69 69) u103 103),Z6076,(R (R Z1919 u69 69) u103 103),(R (R Z1919 u69 69) u103 103)⟩,⟨(R u121 Z2956 121),(R Z6953 u82 82),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4745 u12 12) u76 76),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u121 Z1265 121),(R Z5504 u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2222 108),(R Z6380 u82 82),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3326,(R Z7281 u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4861 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1557,Z5645,Z1557,Z1557⟩,⟨(R u79 Z2446 79),Z6584,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3546,(R Z7546 u82 82),Z3546,Z3546⟩⟩,⟨⟨Z691,Z5024,Z691,Z691⟩,⟨(R u100 Z1750 100),(R Z5865 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R (R Z2692 u20 20) u36 36) u56 56),Z6822,(R (R (R Z2692 u20 20) u36 36) u56 56),(R (R (R Z2692 u20 20) u36 36) u56 56)⟩,⟨Z3762,(R Z7756 u28 28),Z3762,Z3762⟩⟩,⟨⟨(R (R u84 (R Z1019 u82 82) 84) u116 116),(R Z5313 u93 93),(R (R u84 (R Z1019 u82 82) 84) u116 116),(R (R u84 (R Z1019 u82 82) 84) u116 116)⟩,⟨Z1957,Z6160,Z1957,Z1957⟩,⟨(R u57 Z3021 57),Z7021,(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4247⟩⟩,⟨⟨⟨Z141,(R (R Z4783 u12 12) u76 76),Z141,Z141⟩,⟨(R Z1340 u82 82),(R Z5551 u93 93),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R Z6442 u116 116),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3376,Z7371,Z3376,Z3376⟩⟩,⟨⟨Z483,(R (R (R Z4885 u12 12) u76 76) u117 117),Z483,Z483⟩,⟨Z1614,(R Z5739 u117 117),Z1614,Z1614⟩,⟨(R u57 Z2515 57),(R Z6648 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3593,(R Z7592 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5209,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R Z1788 u36 36),Z5988,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2836,Z6884,Z2836,Z2836⟩,⟨Z3830,Z7820,Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5402,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨(R u7 Z1996 7),Z6224,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3059 121),(R (R Z7093 u82 82) u116 116),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R Z4391 u93 93)⟩⟩,⟨⟨⟨Z290,(R (R Z4804 u12 12) u76 76),Z290,Z290⟩,⟨Z1389,(R Z5580 u93 93),Z1389,Z1389⟩,⟨(R u126 Z2382 126),(R Z6496 u28 28),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3428,Z7437,Z3428,Z3428⟩⟩,⟨⟨Z535,Z4931,Z535,Z535⟩,⟨Z1658,Z5791,Z1658,Z1658⟩,⟨(R u54 Z2572 54),Z6725,(R u54 Z2572 54),(R u54 Z2572 54)⟩,⟨Z3635,(R Z7647 u28 28),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z814 1),Z5241,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1857 100),Z6028,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),Z6905,(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩,Z3881⟩,⟨⟨(R (R Z1124 u82 82) u118 118),Z5433,(R (R Z1124 u82 82) u118 118),(R (R Z1124 u82 82) u118 118)⟩,⟨(R u57 Z2091 57),Z6284,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 Z3205 126),Z7157,(R u126 Z3205 126),(R u126 Z3205 126)⟩,Z4515⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4687,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5481,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨(R u108 Z2175 108),(R Z6344 u116 116),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u126 Z3302 126),(R Z7251 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z4833 u12 12) u76 76),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5626,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R Z2425 u15 15),(R Z6552 u28 28),(R Z2425 u15 15),(R Z2425 u15 15)⟩,⟨Z3498,(R Z7494 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z657,Z4983,Z657,Z657⟩,⟨Z1730,(R Z5833 u117 117),Z1730,Z1730⟩,⟨Z2657,Z6786,Z2657,Z2657⟩,⟨Z3719,(R Z7721 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R Z941 u20 20),Z5284,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z6100,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2960 121),Z6975,(R u121 Z2960 121),(R u121 Z2960 121)⟩,Z4071⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4750 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u121 Z1277 121),(R Z5511 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2233,Z6404,Z2233,Z2233⟩,⟨Z3337,(R Z7293 u82 82),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4866 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1566,Z5652,Z1566,Z1566⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z6596 u116 116),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,⟨Z3563,(R Z7554 u82 82),Z3563,Z3563⟩⟩,⟨⟨Z696,(R Z5038 u117 117),Z696,Z696⟩,⟨(R u100 Z1754 100),Z5960,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u54 Z2725 54),Z6833,(R u54 Z2725 54),(R u54 Z2725 54)⟩,⟨Z3793,(R Z7762 u28 28),Z3793,Z3793⟩⟩,⟨⟨Z1023,Z5344,Z1023,Z1023⟩,⟨(R Z1973 u118 118),(R Z6180 u82 82),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R u57 Z3031 57),Z7048,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4271⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R (R Z4788 u12 12) u76 76),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z1360,(R Z5560 u93 93),Z1360,Z1360⟩,⟨(R (R Z2316 u46 46) u61 61),Z6452,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3384,Z7383,Z3384,Z3384⟩⟩,⟨⟨(R Z487 u76 76),(R (R (R Z4890 u12 12) u76 76) u117 117),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5748 u117 117),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2524 57),Z6662,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3608,Z7599,Z3608,Z3608⟩⟩,⟨⟨Z758,Z5217,Z758,Z758⟩,⟨(R u100 Z1793 100),Z5996,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2842,Z6888,Z2842,Z2842⟩,⟨Z3840,Z7831,Z3840,Z3840⟩⟩,⟨⟨Z1076,(R Z5418 u93 93),Z1076,Z1076⟩,⟨(R Z2052 u36 36),Z6236,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7112,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R Z4415 u93 93)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R (R Z4809 u12 12) u76 76) u117 117),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨Z1393,Z5599,Z1393,Z1393⟩,⟨(R u126 Z2390 126),Z6504,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3445,(R Z7447 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z605,Z4950,Z605,Z605⟩,⟨(R u1 Z1672 1),Z5796,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2607 u116 116) u118 118),Z6735,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩,⟨Z3645,Z7667,Z3645,Z3645⟩⟩,⟨⟨(R u65 Z849 65),Z5260,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1871,Z6044,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6918 u82 82),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z3886⟩,⟨⟨(R (R Z1128 u82 82) u118 118),Z5437,(R (R Z1128 u82 82) u118 118),(R (R Z1128 u82 82) u118 118)⟩,⟨(R u121 Z2115 121),Z6300,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z7162,Z3211,Z3211⟩,Z4555⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4595,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1141 7),Z5456,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),(R Z6312 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7209 u82 82),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4819 u12 12) u76 76) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1427,(R Z5604 u117 117),Z1427,Z1427⟩,⟨Z2402,Z6522,Z2402,Z2402⟩,⟨Z3454,(R Z7459 u116 116),Z3454,Z3454⟩⟩,⟨⟨(R Z621 u15 15),Z4958,(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u65 Z1692 65),Z5806,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2616,Z6745,Z2616,Z2616⟩,⟨Z3666,Z7677,Z3666,Z3666⟩⟩,⟨⟨(R Z859 u82 82),Z5266,(R Z859 u82 82),(R Z859 u82 82)⟩,⟨Z1885,Z6056,Z1885,Z1885⟩,⟨(R u121 Z2949 121),Z6927,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4735 u12 12) u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5488,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨Z2204,(R Z6358 u82 82),Z2204,Z2204⟩,⟨Z3318,Z7267,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4852 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 Z1544 126),Z5633,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u79 Z2431 79),(R Z6568 u28 28),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3506,(R Z7507 u82 82),Z3506,Z3506⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5006,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u100 Z1739 100),Z5842,(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R Z2663 u116 116),(R Z6800 u82 82),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3741,(R Z7742 u28 28),Z3741,Z3741⟩⟩,⟨⟨(R u84 Z952 84),(R Z5299 u117 117),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u54 Z1934 54),Z6120,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6994 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4093⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4773 u12 12) u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5517 u93 93) u117 117),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u100 Z2273 100) 108),Z6416,(R u108 (R u100 Z2273 100) 108),(R u108 (R u100 Z2273 100) 108)⟩,⟨Z3353,(R Z7314 u82 82),Z3353,Z3353⟩⟩,⟨⟨Z460,(R (R (R Z4872 u12 12) u76 76) u117 117),Z460,Z460⟩,⟨(R Z1578 u15 15),Z5720,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨Z2495,Z6628,Z2495,Z2495⟩,⟨Z3572,Z7572,Z3572,Z3572⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5050,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1763,Z5972,Z1763,Z1763⟩,⟨(R u62 (R u54 Z2777 54) 62),Z6863,(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,⟨Z3803,Z7781,Z3803,Z3803⟩⟩,⟨⟨Z1038,Z5367,Z1038,Z1038⟩,⟨(R u7 Z1984 7),Z6200,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3046 121),(R Z7068 u82 82),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4794 u12 12) u76 76),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1370,(R (R Z5568 u93 93) u117 117),Z1370,Z1370⟩,⟨Z2336,Z6466,Z2336,Z2336⟩,⟨Z3412,(R Z7405 u82 82),Z3412,Z3412⟩⟩,⟨⟨Z493,(R (R Z4897 u12 12) u76 76),Z493,Z493⟩,⟨Z1650,Z5767,Z1650,Z1650⟩,⟨(R u121 Z2547 121),Z6688,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3615,Z7618,Z3615,Z3615⟩⟩,⟨⟨(R Z782 u15 15),(R Z5227 u93 93),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨(R u100 Z1845 100),Z6006,(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R (R Z2877 u87 87) u103 103) u117 117),Z6893,(R (R (R Z2877 u87 87) u103 103) u117 117),(R (R (R Z2877 u87 87) u103 103) u117 117)⟩,Z3861⟩,⟨⟨(R u54 Z1083 54),(R Z5424 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u100 Z2067 100),(R Z6256 u28 28),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7132 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4627,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z1148 7),Z5467,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6324,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3259,Z7222,Z3259,Z3259⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z4824 u12 12) u76 76) u93 93),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u84 Z1438 84),Z5611,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2407,Z6532,Z2407,Z2407⟩,⟨Z3469,Z7469,Z3469,Z3469⟩⟩,⟨⟨(R u79 Z629 79),Z4965,(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R u65 Z1700 65),Z5818,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2626,Z6764,Z2626,Z2626⟩,⟨Z3696,Z7706,Z3696,Z3696⟩⟩,⟨⟨(R Z887 u20 20),(R Z5273 u117 117),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1895,Z6068,Z1895,Z1895⟩,⟨(R u121 Z2953 121),Z6939,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4027 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4741 u12 12) u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u57 Z1244 57),Z5498,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 Z2217 108),(R Z6368 u82 82),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3322,Z7277,Z3322,Z3322⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4858 u12 12) u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1553,(R Z5639 u117 117),Z1553,Z1553⟩,⟨Z2439,Z6576,Z2439,Z2439⟩,⟨Z3522,(R Z7532 u82 82),Z3522,Z3522⟩⟩,⟨⟨Z687,Z5014,Z687,Z687⟩,⟨Z1744,(R Z5858 u117 117),Z1744,Z1744⟩,⟨(R (R (R Z2689 u20 20) u36 36) u56 56),Z6811,(R (R (R Z2689 u20 20) u36 36) u56 56),(R (R (R Z2689 u20 20) u36 36) u56 56)⟩,⟨Z3757,(R (R Z7752 u28 28) u116 116),Z3757,Z3757⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5308 u117 117),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u54 Z1943 54),Z6136,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z3018,Z7003,Z3018,Z3018⟩,Z4115⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4778 u12 12) u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1337,(R Z5537 u93 93),Z1337,Z1337⟩,⟨(R u108 Z2280 108),Z6428,(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨Z3372,Z7347,Z3372,Z3372⟩⟩,⟨⟨Z472,(R (R (R Z4879 u12 12) u76 76) u117 117),Z472,Z472⟩,⟨(R u79 Z1598 79),Z5733,(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2507,Z6636,Z2507,Z2507⟩,⟨Z3579,(R Z7589 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R Z5204 u117 117),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1779,Z5982,Z1779,Z1779⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6872 u116 116),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,⟨Z3821,Z7802,Z3821,Z3821⟩⟩,⟨⟨Z1048,Z5385,Z1048,Z1048⟩,⟨(R u7 Z1992 7),Z6212,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z3056 121),Z7076,(R u121 Z3056 121),(R u121 Z3056 121)⟩,(R Z4377 u93 93)⟩⟩,⟨⟨⟨Z268,(R (R (R Z4799 u12 12) u76 76) u93 93),Z268,Z268⟩,⟨Z1377,(R Z5576 u93 93),Z1377,Z1377⟩,⟨Z2346,Z6484,Z2346,Z2346⟩,⟨Z3424,Z7418,Z3424,Z3424⟩⟩,⟨⟨(R (R Z518 u12 12) u15 15),Z4926,(R (R Z518 u12 12) u15 15),(R (R Z518 u12 12) u15 15)⟩,⟨Z1655,(R Z5784 u117 117),Z1655,Z1655⟩,⟨Z2564,Z6713,Z2564,Z2564⟩,⟨Z3620,Z7637,Z3620,Z3620⟩⟩,⟨⟨(R u79 Z794 79),Z5237,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u100 Z1851 100),Z6020,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u120 Z2924 120),Z6898,(R u120 Z2924 120),(R u120 Z2924 120)⟩,Z3868⟩,⟨⟨Z1104,(R Z5429 u93 93),Z1104,Z1104⟩,⟨Z2083,Z6270,Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z7152,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R Z4455 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4659 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1203 u20 20),Z5473,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6338,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨(R u126 Z3293 126),Z7242,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4830 u12 12) u76 76),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1464,Z5619,Z1464,Z1464⟩,⟨Z2415,(R Z6544 u28 28),Z2415,Z2415⟩,⟨Z3488,(R Z7477 u116 116),Z3488,Z3488⟩⟩,⟨⟨Z652,(R Z4978 u93 93),Z652,Z652⟩,⟨Z1706,Z5826,Z1706,Z1706⟩,⟨Z2651,(R Z6777 u116 116),Z2651,Z2651⟩,⟨Z3713,Z7717,Z3713,Z3713⟩⟩,⟨⟨Z935,Z5278,Z935,Z935⟩,⟨(R (R (R Z1920 u69 69) u103 103) u117 117),Z6080,(R (R (R Z1920 u69 69) u103 103) u117 117),(R (R (R Z1920 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2957 121),(R Z6961 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4047 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4746 u12 12) u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u121 Z1270 121),(R Z5505 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2223 108),(R Z6392 u82 82),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3327,Z7282,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4862 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1558,Z5646,Z1558,Z1558⟩,⟨(R Z2448 u103 103),Z6590,(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3547,(R Z7547 u82 82),Z3547,Z3547⟩⟩,⟨⟨Z692,Z5029,Z692,Z692⟩,⟨(R u100 Z1751 100),(R Z5871 u117 117),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u54 Z2720 54),Z6823,(R u54 Z2720 54),(R u54 Z2720 54)⟩,⟨Z3763,(R (R Z7757 u28 28) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R (R u84 (R Z1020 u82 82) 84) u116 116),(R Z5323 u117 117),(R (R u84 (R Z1020 u82 82) 84) u116 116),(R (R u84 (R Z1020 u82 82) 84) u116 116)⟩,⟨Z1963,Z6168,Z1963,Z1963⟩,⟨(R u57 Z3022 57),Z7024,(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4251⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R Z4784 u12 12) u76 76),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z1341,(R Z5552 u93 93),Z1341,Z1341⟩,⟨Z2295,(R Z6444 u116 116),Z2295,Z2295⟩,⟨Z3378,Z7377,Z3378,Z3378⟩⟩,⟨⟨Z484,(R (R Z4887 u12 12) u76 76),Z484,Z484⟩,⟨(R (R Z1627 u28 28) u30 30),Z5741,(R (R Z1627 u28 28) u30 30),(R (R Z1627 u28 28) u30 30)⟩,⟨(R u57 Z2518 57),Z6652,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3594,(R Z7594 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5211,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R Z1789 u36 36),(R Z5990 u28 28),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2837,Z6885,Z2837,Z2837⟩,⟨Z3833,Z7822,Z3833,Z3833⟩⟩,⟨⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R Z5404 u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u7 Z1997 7),(R Z6226 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3060 121),(R Z7097 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4399 u93 93)⟩⟩,⟨⟨⟨Z291,(R (R Z4806 u12 12) u76 76),Z291,Z291⟩,⟨Z1390,(R (R Z5582 u93 93) u117 117),Z1390,Z1390⟩,⟨(R u126 Z2384 126),Z6498,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3430,Z7438,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z538 79),(R Z4933 u117 117),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1659,(R Z5792 u117 117),Z1659,Z1659⟩,⟨(R u54 Z2573 54),Z6732,(R u54 Z2573 54),(R u54 Z2573 54)⟩,⟨Z3641,(R (R Z7650 u28 28) u116 116),Z3641,Z3641⟩⟩,⟨⟨(R u1 Z817 1),(R Z5243 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z6032,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u120 (R Z2928 u118 118) 120),Z6910,(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩,Z3882⟩,⟨⟨(R (R Z1125 u82 82) u118 118),Z5434,(R (R Z1125 u82 82) u118 118),(R (R Z1125 u82 82) u118 118)⟩,⟨(R u57 Z2095 57),(R Z6286 u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3206 126),Z7158,(R u126 Z3206 126),(R u126 Z3206 126)⟩,Z4523⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4691,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1208 u20 20) u56 56),Z5483,(R (R Z1208 u20 20) u56 56),(R (R Z1208 u20 20) u56 56)⟩,⟨(R u108 Z2177 108),Z6348,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u126 Z3303 126),(R Z7252 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z4834 u12 12) u76 76) u117 117),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5628 u117 117),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2426 u15 15),(R Z6558 u28 28),(R Z2426 u15 15),(R Z2426 u15 15)⟩,⟨Z3500,(R Z7495 u82 82),Z3500,Z3500⟩⟩,⟨⟨Z663,Z4984,Z663,Z663⟩,⟨(R Z1734 u36 36),(R Z5834 u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2658,Z6787,Z2658,Z2658⟩,⟨Z3733,(R Z7735 u28 28),Z3733,Z3733⟩⟩,⟨⟨(R Z942 u20 20),Z5286,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1924,Z6104,Z1924,Z1924⟩,⟨(R u121 Z2961 121),Z6976,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4083⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4768 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1282 u93 93),(R Z5512 u93 93),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2241,Z6408,Z2241,Z2241⟩,⟨Z3339,(R Z7297 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z436,(R (R Z4867 u12 12) u76 76),Z436,Z436⟩,⟨Z1568,Z5710,Z1568,Z1568⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z6600,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3564,(R (R Z7555 u82 82) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z701,Z5041,Z701,Z701⟩,⟨Z1755,Z5964,Z1755,Z1755⟩,⟨(R u54 Z2726 54),(R Z6842 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,⟨Z3794,Z7770,Z3794,Z3794⟩⟩,⟨⟨Z1025,Z5346,Z1025,Z1025⟩,⟨(R Z1974 u118 118),Z6184,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u57 Z3032 57),(R Z7054 u82 82),(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4283⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),(R (R Z4789 u12 12) u76 76),(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨Z1361,(R Z5561 u93 93),Z1361,Z1361⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z6454 u28 28),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3385,Z7385,Z3385,Z3385⟩⟩,⟨⟨(R Z488 u76 76),(R (R Z4892 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1637,(R Z5749 u117 117),Z1637,Z1637⟩,⟨(R u57 Z2525 57),Z6664,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3609,Z7607,Z3609,Z3609⟩⟩,⟨⟨Z774,(R Z5218 u117 117),Z774,Z774⟩,⟨(R u100 Z1794 100),Z5998,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2843,Z6889,Z2843,Z2843⟩,⟨Z3854,(R Z7832 u116 116),Z3854,Z3854⟩⟩,⟨⟨Z1077,(R Z5420 u93 93),Z1077,Z1077⟩,⟨(R (R Z2053 u36 36) u56 56),(R Z6240 u82 82),(R (R Z2053 u36 36) u56 56),(R (R Z2053 u36 36) u56 56)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7122,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,(R Z4419 u93 93)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z4811 u12 12) u76 76),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨Z1421,Z5600,Z1421,Z1421⟩,⟨(R u126 Z2391 126),Z6506,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3446,(R (R Z7451 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z606,Z4951,Z606,Z606⟩,⟨(R u1 Z1675 1),Z5800,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2608 u82 82) u116 116) u118 118),Z6736,(R (R (R Z2608 u82 82) u116 116) u118 118),(R (R (R Z2608 u82 82) u116 116) u118 118)⟩,⟨Z3647,Z7668,Z3647,Z3647⟩⟩,⟨⟨(R u65 Z851 65),Z5261,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1873,(R Z6046 u82 82),Z1873,Z1873⟩,⟨(R u57 Z2941 57),Z6920,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z3975 u12 12) u76 76)⟩,⟨⟨(R u7 Z1132 7),Z5438,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u121 Z2117 121),Z6304,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3231,Z7182,Z3231,Z3231⟩,Z4567⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4607 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z1143 7),Z5462,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6316,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3246,(R Z7210 u82 82),Z3246,Z3246⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4820 u12 12) u76 76) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1429 84),Z5606,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2403,Z6524,Z2403,Z2403⟩,⟨Z3455,Z7462,Z3455,Z3455⟩⟩,⟨⟨(R Z623 u15 15),Z4959,(R Z623 u15 15),(R Z623 u15 15)⟩,⟨(R u65 Z1694 65),(R Z5807 u117 117),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2619,(R Z6746 u116 116),Z2619,Z2619⟩,⟨Z3689,(R Z7680 u116 116),Z3689,Z3689⟩⟩,⟨⟨Z873,Z5267,Z873,Z873⟩,⟨Z1888,Z6058,Z1888,Z1888⟩,⟨(R u121 Z2950 121),(R Z6932 u82 82),(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4736 u12 12) u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1235,(R Z5490 u117 117),Z1235,Z1235⟩,⟨Z2207,(R Z6360 u82 82),Z2207,Z2207⟩,⟨Z3319,Z7272,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4853 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 Z1545 126),(R Z5634 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2433,Z6570,Z2433,Z2433⟩,⟨Z3517,(R Z7516 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z679,(R Z5008 u117 117),Z679,Z679⟩,⟨(R u100 Z1740 100),(R Z5848 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R Z2664 u116 116),(R Z6801 u82 82),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3750,(R Z7743 u28 28),Z3750,Z3750⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5301,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u54 Z1936 54),Z6128,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6995 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4774 u12 12) u76 76),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5519 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2274 108),Z6420,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3355,(R Z7322 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4875 u12 12) u76 76),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u79 Z1585 79),(R Z5728 u117 117),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u108 Z2498 108),Z6630,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3574,(R Z7578 u28 28),Z3574,Z3574⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5052 u117 117),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1765,(R Z5974 u82 82),Z1765,Z1765⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6864,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,⟨Z3805,Z7782,Z3805,Z3805⟩⟩,⟨⟨Z1044,(R Z5369 u117 117),Z1044,Z1044⟩,⟨(R u7 Z1986 7),Z6204,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z3047 121),(R Z7072 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩,Z4319⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R (R Z4795 u12 12) u76 76) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1372,(R Z5571 u93 93),Z1372,Z1372⟩,⟨Z2342,Z6468,Z2342,Z2342⟩,⟨Z3413,(R Z7413 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z509,(R (R (R Z4899 u12 12) u76 76) u117 117),Z509,Z509⟩,⟨Z1652,Z5768,Z1652,Z1652⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3616,Z7620,Z3616,Z3616⟩⟩,⟨⟨(R (R Z783 u12 12) u15 15),(R (R Z5231 u93 93) u117 117),(R (R Z783 u12 12) u15 15),(R (R Z783 u12 12) u15 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z6008,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u120 Z2912 120),Z6894,(R u120 Z2912 120),(R u120 Z2912 120)⟩,Z3863⟩,⟨⟨(R u54 Z1086 54),(R Z5425 u93 93),(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u120 (R u100 Z2068 100) 120),Z6260,(R u120 (R u100 Z2068 100) 120),(R u120 (R u100 Z2068 100) 120)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7134 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,Z4443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4635 u117 117),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z1149 7),(R Z5469 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6326,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3260,Z7232,Z3260,Z3260⟩⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4825 u12 12) u76 76) u93 93),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1443 u76 76),(R Z5613 u117 117),(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2409,(R Z6534 u28 28),Z2409,Z2409⟩,⟨Z3470,Z7473,Z3470,Z3470⟩⟩,⟨⟨Z632,(R Z4968 u93 93),Z632,Z632⟩,⟨(R u65 Z1701 65),(R Z5819 u117 117),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2629,Z6766,Z2629,Z2629⟩,⟨Z3707,Z7707,Z3707,Z3707⟩⟩,⟨⟨(R Z888 u20 20),Z5275,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1897,Z6072,Z1897,Z1897⟩,⟨(R u121 Z2954 121),Z6940,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4742 u12 12) u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u57 Z1248 57),(R Z5499 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2219 108),(R Z6370 u82 82),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3324,Z7278,Z3324,Z3324⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4859 u12 12) u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1554,Z5641,Z1554,Z1554⟩,⟨(R u79 Z2440 79),Z6578,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3524,(R Z7533 u82 82),Z3524,Z3524⟩⟩,⟨⟨Z689,Z5015,Z689,Z689⟩,⟨Z1746,(R Z5859 u117 117),Z1746,Z1746⟩,⟨(R (R Z2690 u20 20) u36 36),Z6812,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩,⟨Z3758,(R Z7753 u28 28),Z3758,Z3758⟩⟩,⟨⟨(R u84 Z1013 84),(R Z5309 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1951,Z6144,Z1951,Z1951⟩,⟨(R u57 Z3019 57),Z7016,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4119⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4779 u12 12) u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1338 u82 82),(R (R Z5538 u93 93) u117 117),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u108 (R u100 Z2282 100) 108),Z6432,(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨Z3373,(R Z7356 u28 28),Z3373,Z3373⟩⟩,⟨⟨Z473,(R (R Z4882 u12 12) u76 76),Z473,Z473⟩,⟨(R (R Z1601 u87 87) u93 93),(R Z5734 u117 117),(R (R Z1601 u87 87) u93 93),(R (R Z1601 u87 87) u93 93)⟩,⟨(R u57 Z2509 57),Z6644,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7590 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5206,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1782,Z5984,Z1782,Z1782⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6873,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,⟨Z3823,Z7803,Z3823,Z3823⟩⟩,⟨⟨Z1049,Z5395,Z1049,Z1049⟩,⟨(R u7 Z1993 7),Z6214,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3057 121),Z7077,(R u121 Z3057 121),(R u121 Z3057 121)⟩,(R Z4379 u93 93)⟩⟩,⟨⟨⟨Z269,(R (R Z4800 u12 12) u76 76),Z269,Z269⟩,⟨Z1381,(R (R Z5577 u93 93) u117 117),Z1381,Z1381⟩,⟨(R u126 Z2377 126),(R Z6488 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3425,Z7427,Z3425,Z3425⟩⟩,⟨⟨(R Z519 u15 15),Z4928,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1656,(R Z5785 u117 117),Z1656,Z1656⟩,⟨(R u54 Z2567 54),Z6715,(R u54 Z2567 54),(R u54 Z2567 54)⟩,⟨Z3632,(R Z7643 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z810 u72 72) u76 76),Z5238,(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z6022 u116 116),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),(R Z6899 u116 116),(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩,Z3875⟩,⟨⟨Z1105,(R Z5430 u93 93),Z1105,Z1105⟩,⟨(R u57 Z2086 57),Z6272,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3200 126),Z7153,(R u126 Z3200 126),(R u126 Z3200 126)⟩,Z4463⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4667,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5474,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u108 Z2166 108),Z6340,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u126 Z3294 126),Z7243,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4831 u12 12) u76 76),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5621 u117 117),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2418,(R Z6548 u28 28),Z2418,Z2418⟩,⟨Z3489,(R Z7481 u116 116),Z3489,Z3489⟩⟩,⟨⟨Z653,Z4980,Z653,Z653⟩,⟨Z1712,Z5827,Z1712,Z1712⟩,⟨Z2652,(R Z6779 u82 82),Z2652,Z2652⟩,⟨Z3715,Z7718,Z3715,Z3715⟩⟩,⟨⟨(R Z938 u20 20),Z5280,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R (R (R Z1921 u69 69) u103 103) u117 117),Z6084,(R (R (R Z1921 u69 69) u103 103) u117 117),(R (R (R Z1921 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z2958 121),Z6965,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4059⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4747 u12 12) u76 76) u117 117),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u121 Z1271 121),Z5508,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2224 108),(R (R Z6394 u82 82) u116 116),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3328,(R Z7285 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4863 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1560,(R Z5648 u117 117),Z1560,Z1560⟩,⟨Z2454,Z6592,Z2454,Z2454⟩,⟨Z3548,(R Z7551 u82 82),Z3548,Z3548⟩⟩,⟨⟨Z693,Z5035,Z693,Z693⟩,⟨(R u100 Z1752 100),Z5954,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u54 Z2722 54),Z6824,(R u54 Z2722 54),(R u54 Z2722 54)⟩,⟨Z3764,(R Z7758 u28 28),Z3764,Z3764⟩⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z5338 u93 93),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1965,Z6172,Z1965,Z1965⟩,⟨(R u57 Z3029 57),(R Z7043 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4259 u93 93)⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),(R (R (R Z4785 u12 12) u76 76) u93 93),(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z1355,(R Z5558 u93 93),Z1355,Z1355⟩,⟨Z2308,Z6448,Z2308,Z2308⟩,⟨Z3380,Z7378,Z3380,Z3380⟩⟩,⟨⟨Z485,(R (R Z4888 u12 12) u76 76),Z485,Z485⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5742,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2521 57),Z6654,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3595,(R (R Z7595 u28 28) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5212,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R Z1790 u36 36),(R Z5992 u28 28),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2839,Z6886,Z2839,Z2839⟩,⟨Z3835,(R Z7825 u116 116),Z3835,Z3835⟩⟩,⟨⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5414 u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z2030,(R Z6228 u116 116),Z2030,Z2030⟩,⟨Z3071,Z7101,Z3071,Z3071⟩,(R (R Z4405 u93 93) u117 117)⟩⟩,⟨⟨⟨Z293,(R (R Z4807 u12 12) u76 76),Z293,Z293⟩,⟨Z1391,(R (R Z5583 u93 93) u117 117),Z1391,Z1391⟩,⟨(R u126 Z2386 126),Z6500,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3441,(R Z7444 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R (R Z543 u67 67) u76 76),Z4939,(R (R Z543 u67 67) u76 76),(R (R Z543 u67 67) u76 76)⟩,⟨(R u1 Z1663 1),Z5794,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2576,Z6733,Z2576,Z2576⟩,⟨Z3642,Z7654,Z3642,Z3642⟩⟩,⟨⟨(R u1 Z821 1),Z5246,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z6036,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),Z6911,(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩,Z3883⟩,⟨⟨(R Z1126 u118 118),Z5435,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u57 Z2097 57),Z6292,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 Z3209 126),Z7160,(R u126 Z3209 126),(R u126 Z3209 126)⟩,Z4547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4715 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1219 84),(R Z5484 u117 117),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2187,(R Z6352 u82 82),Z2187,Z2187⟩,⟨(R u126 (R u120 Z3304 120) 126),(R (R Z7255 u28 28) u116 116),(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4837 u12 12) u76 76),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u126 Z1539 126),Z5630,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R Z2427 u15 15),(R Z6560 u28 28),(R Z2427 u15 15),(R Z2427 u15 15)⟩,⟨Z3501,(R Z7496 u82 82),Z3501,Z3501⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4985,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1735 u36 36),Z5837,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R Z2660 u116 116),(R Z6791 u116 116),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3735,(R Z7736 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z943,(R Z5288 u117 117),Z943,Z943⟩,⟨Z1925,Z6108,Z1925,Z1925⟩,⟨(R u121 Z2962 121),Z6979,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4769 u12 12) u76 76),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1288,(R Z5513 u93 93),Z1288,Z1288⟩,⟨(R u108 Z2269 108),(R Z6410 u28 28),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3341,Z7300,Z3341,Z3341⟩⟩,⟨⟨Z440,(R (R Z4868 u12 12) u76 76),Z440,Z440⟩,⟨Z1571,(R Z5713 u117 117),Z1571,Z1571⟩,⟨(R (R Z2478 u46 46) u64 64),Z6602,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3566,(R Z7556 u82 82),Z3566,Z3566⟩⟩,⟨⟨Z702,(R Z5043 u117 117),Z702,Z702⟩,⟨Z1756,Z5966,Z1756,Z1756⟩,⟨(R u54 Z2729 54),(R (R Z6846 u28 28) u116 116),(R u54 Z2729 54),(R u54 Z2729 54)⟩,⟨Z3795,Z7771,Z3795,Z3795⟩⟩,⟨⟨Z1027,(R Z5348 u117 117),Z1027,Z1027⟩,⟨(R Z1975 u118 118),Z6188,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3033 57),Z7061,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4291⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),(R (R Z4791 u12 12) u76 76),(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨(R Z1363 u28 28),(R (R Z5562 u93 93) u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6456 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3386,(R Z7386 u116 116),Z3386,Z3386⟩⟩,⟨⟨(R Z489 u76 76),(R (R Z4893 u12 12) u76 76),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1643,Z5752,Z1643,Z1643⟩,⟨(R u121 Z2535 121),Z6672,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3610,Z7612,Z3610,Z3610⟩⟩,⟨⟨Z778,Z5220,Z778,Z778⟩,⟨(R u100 Z1799 100),Z6000,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2848 u56 56),Z6890,(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3858,Z7834,Z3858,Z3858⟩⟩,⟨⟨Z1079,(R Z5421 u93 93),Z1079,Z1079⟩,⟨(R Z2054 u56 56),Z6244,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7128 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,Z4431⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z4812 u12 12) u76 76),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u84 Z1422 84),Z5601,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2393 126),Z6508,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3447,Z7453,Z3447,Z3447⟩⟩,⟨⟨Z609,(R Z4952 u93 93),Z609,Z609⟩,⟨(R u1 Z1677 1),Z5801,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R (R Z2611 u82 82) u118 118),(R Z6738 u28 28),(R (R Z2611 u82 82) u118 118),(R (R Z2611 u82 82) u118 118)⟩,⟨Z3649,Z7673,Z3649,Z3649⟩⟩,⟨⟨(R u65 Z853 65),Z5262,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1874,(R Z6048 u82 82),Z1874,Z1874⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z3983 u12 12) u76 76)⟩,⟨⟨(R u7 Z1135 7),(R Z5439 u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2119 121),Z6306,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7196,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩,(R Z4575 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4619,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z1145 7),Z5463,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2131,Z6320,Z2131,Z2131⟩,⟨Z3257,(R Z7217 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4821 u12 12) u76 76) u93 93),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z1431 84),Z5609,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2404,(R Z6526 u116 116),Z2404,Z2404⟩,⟨Z3456,Z7463,Z3456,Z3456⟩⟩,⟨⟨(R Z625 u15 15),Z4961,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨(R u65 Z1695 65),Z5816,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2620,Z6757,Z2620,Z2620⟩,⟨Z3690,(R Z7690 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z882,Z5268,Z882,Z882⟩,⟨Z1893,Z6060,Z1893,Z1893⟩,⟨(R u121 Z2951 121),(R Z6936 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨Z35,(R (R (R Z4737 u12 12) u76 76) u93 93),Z35,Z35⟩,⟨(R u57 Z1239 57),Z5492,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u44 44),(R (R Z6362 u28 28) u82 82),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3320,Z7273,Z3320,Z3320⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4855 u12 12) u76 76) u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1546 126),Z5636,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u79 Z2434 79),Z6572,(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3519,(R (R Z7524 u28 28) u82 82),Z3519,Z3519⟩⟩,⟨⟨Z680,Z5011,Z680,Z680⟩,⟨(R u100 Z1741 100),(R Z5849 u117 117),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2665,(R (R Z6804 u82 82) u116 116),Z2665,Z2665⟩,⟨Z3754,(R Z7748 u28 28),Z3754,Z3754⟩⟩,⟨⟨(R u84 Z1001 84),Z5302,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1937,(R Z6130 u28 28),Z1937,Z1937⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z6999 u28 28) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4099⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4775 u12 12) u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1317,(R Z5520 u93 93),Z1317,Z1317⟩,⟨(R u108 (R u100 Z2276 100) 108),Z6424,(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3357,Z7326,Z3357,Z3357⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4876 u12 12) u76 76),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1586,Z5731,Z1586,Z1586⟩,⟨Z2500,Z6632,Z2500,Z2500⟩,⟨Z3575,Z7582,Z3575,Z3575⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),Z5197,(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1776,(R Z5976 u82 82),Z1776,Z1776⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6869,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,⟨Z3806,(R Z7785 u116 116),Z3806,Z3806⟩⟩,⟨⟨Z1046,Z5380,Z1046,Z1046⟩,⟨(R u7 Z1987 7),Z6208,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3048 121),Z7073,(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4347⟩⟩,⟨⟨⟨Z247,(R (R Z4797 u12 12) u76 76),Z247,Z247⟩,⟨Z1373,(R (R Z5573 u93 93) u117 117),Z1373,Z1373⟩,⟨Z2344,Z6472,Z2344,Z2344⟩,⟨Z3415,Z7414,Z3415,Z3415⟩⟩,⟨⟨(R (R Z514 u12 12) u15 15),(R (R (R Z4900 u12 12) u76 76) u117 117),(R (R Z514 u12 12) u15 15),(R (R Z514 u12 12) u15 15)⟩,⟨Z1653,Z5773,Z1653,Z1653⟩,⟨(R Z2556 u117 117),(R Z6710 u116 116),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3618,Z7622,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z787 79),(R Z5234 u93 93),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1848 100),Z6012,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u120 Z2913 120),Z6895,(R u120 Z2913 120),(R u120 Z2913 120)⟩,Z3864⟩,⟨⟨Z1088,(R Z5426 u93 93),Z1088,Z1088⟩,⟨(R u120 Z2070 120),Z6264,(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u126 Z3195 126),(R (R Z7135 u28 28) u116 116),(R u126 Z3195 126),(R u126 Z3195 126)⟩,Z4447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1182,Z5471,Z1182,Z1182⟩,⟨(R (R Z2160 u44 44) u58 58),Z6328,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨(R u126 Z3291 126),Z7233,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4828 u12 12) u76 76),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1458,Z5615,Z1458,Z1458⟩,⟨Z2412,(R Z6536 u28 28),Z2412,Z2412⟩,⟨Z3471,Z7474,Z3471,Z3471⟩⟩,⟨⟨(R u79 Z638 79),(R Z4971 u93 93),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u65 Z1703 65),Z5821,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,Z6773,Z2632,Z2632⟩,⟨Z3708,Z7712,Z3708,Z3708⟩⟩,⟨⟨Z917,Z5276,Z917,Z917⟩,⟨Z1902,Z6074,Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z6941,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4035 u12 12) u76 76) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4743 u12 12) u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u57 Z1254 57),Z5502,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2220 108),(R Z6376 u82 82),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3325,Z7280,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4860 u12 12) u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1555,Z5642,Z1555,Z1555⟩,⟨(R u79 Z2443 79),Z6580,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3545,(R Z7541 u82 82),Z3545,Z3545⟩⟩,⟨⟨Z690,(R Z5017 u117 117),Z690,Z690⟩,⟨(R u100 Z1749 100),Z5862,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R (R Z2691 u20 20) u36 36) u56 56),Z6813,(R (R (R Z2691 u20 20) u36 36) u56 56),(R (R (R Z2691 u20 20) u36 36) u56 56)⟩,⟨Z3759,(R Z7754 u28 28),Z3759,Z3759⟩⟩,⟨⟨(R (R u84 (R Z1018 u82 82) 84) u116 116),Z5312,(R (R u84 (R Z1018 u82 82) 84) u116 116),(R (R u84 (R Z1018 u82 82) 84) u116 116)⟩,⟨Z1954,Z6148,Z1954,Z1954⟩,⟨(R u57 Z3020 57),Z7017,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4221⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z4780 u12 12) u76 76) u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1339 u82 82),(R Z5550 u93 93),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u108 (R u100 Z2285 100) 108),Z6440,(R u108 (R u100 Z2285 100) 108),(R u108 (R u100 Z2285 100) 108)⟩,⟨Z3375,Z7364,Z3375,Z3375⟩⟩,⟨⟨Z476,(R (R Z4883 u12 12) u76 76),Z476,Z476⟩,⟨Z1606,Z5736,Z1606,Z1606⟩,⟨(R u57 Z2512 57),(R Z6646 u116 116),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,(R Z7591 u28 28),Z3591,Z3591⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5208 u93 93),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R Z1787 u36 36),Z5986,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2825,(R Z6876 u116 116),Z2825,Z2825⟩,⟨Z3824,Z7818,Z3824,Z3824⟩⟩,⟨⟨(R (R (R Z1070 u69 69) u87 87) u93 93),Z5401,(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u7 Z1995 7),Z6216,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3058 121),(R Z7080 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R Z4387 u93 93)⟩⟩,⟨⟨⟨Z270,(R (R Z4803 u12 12) u76 76),Z270,Z270⟩,⟨Z1388,(R Z5579 u93 93),Z1388,Z1388⟩,⟨(R u126 Z2380 126),Z6492,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3427,Z7428,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z532 79),Z4929,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1657,Z5790,Z1657,Z1657⟩,⟨Z2570,Z6716,Z2570,Z2570⟩,⟨Z3633,(R Z7646 u28 28),Z3633,Z3633⟩⟩,⟨⟨Z811,Z5239,Z811,Z811⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z6024 u116 116),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z6900,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩,Z3880⟩,⟨⟨Z1116,Z5432,Z1116,Z1116⟩,⟨(R u57 Z2089 57),Z6276,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3203 126),(R Z7156 u116 116),(R u126 Z3203 126),(R u126 Z3203 126)⟩,Z4467⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4671,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1206 u56 56),Z5476,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2171,(R Z6342 u116 116),Z2171,Z2171⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z7248 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4832 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5625,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2423 u15 15),(R Z6550 u28 28),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3491,(R (R Z7491 u28 28) u82 82),Z3491,Z3491⟩⟩,⟨⟨Z654,Z4981,Z654,Z654⟩,⟨Z1729,Z5831,Z1729,Z1729⟩,⟨Z2656,Z6780,Z2656,Z2656⟩,⟨Z3716,Z7720,Z3716,Z3716⟩⟩,⟨⟨(R Z940 u20 20),Z5283,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z1922 u69 69) u117 117),Z6092,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2959 121),Z6973,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4749 u12 12) u76 76),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u121 Z1276 121),(R Z5510 u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2225 108),(R Z6400 u82 82),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3333,Z7286,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z4864 u12 12) u76 76) u117 117),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1564,(R Z5649 u117 117),Z1564,Z1564⟩,⟨Z2463,(R Z6594 u116 116),Z2463,Z2463⟩,⟨Z3550,(R Z7552 u82 82),Z3550,Z3550⟩⟩,⟨⟨Z695,Z5036,Z695,Z695⟩,⟨(R u100 Z1753 100),Z5956,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u54 Z2723 54),(R Z6827 u116 116),(R u54 Z2723 54),(R u54 Z2723 54)⟩,⟨Z3789,(R (R Z7761 u28 28) u116 116),Z3789,Z3789⟩⟩,⟨⟨(R (R u84 (R Z1022 u82 82) 84) u116 116),(R Z5339 u93 93),(R (R u84 (R Z1022 u82 82) 84) u116 116),(R (R u84 (R Z1022 u82 82) 84) u116 116)⟩,⟨(R Z1971 u118 118),Z6176,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u57 Z3030 57),Z7047,(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4263⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4786 u12 12) u76 76),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1358,(R Z5559 u93 93),Z1358,Z1358⟩,⟨Z2310,Z6450,Z2310,Z2310⟩,⟨Z3382,Z7382,Z3382,Z3382⟩⟩,⟨⟨Z486,(R (R Z4889 u12 12) u76 76),Z486,Z486⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5743 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u57 Z2522 57),Z6656,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3596,(R Z7596 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u79 Z754 79),Z5216,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z5994,Z1791,Z1791⟩,⟨Z2840,(R Z6887 u82 82),Z2840,Z2840⟩,⟨Z3837,Z7826,Z3837,Z3837⟩⟩,⟨⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),Z5417,(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨Z2032,Z6232,Z2032,Z2032⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7105 u116 116),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,(R (R Z4407 u93 93) u117 117)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z4808 u12 12) u76 76),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1392,(R Z5586 u93 93),Z1392,Z1392⟩,⟨(R u126 Z2388 126),Z6502,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3443,(R Z7446 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z599,Z4944,Z599,Z599⟩,⟨(R u1 Z1666 1),Z5795,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u54 Z2579 54),(R Z6734 u82 82),(R u54 Z2579 54),(R u54 Z2579 54)⟩,⟨Z3644,Z7661,Z3644,Z3644⟩⟩,⟨⟨(R u1 Z823 1),Z5258,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R u100 Z1867 100) u116 116),Z6040,(R (R u100 Z1867 100) u116 116),(R (R u100 Z1867 100) u116 116)⟩,⟨(R u57 Z2939 57),Z6912,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z3885⟩,⟨⟨(R (R Z1127 u82 82) u118 118),Z5436,(R (R Z1127 u82 82) u118 118),(R (R Z1127 u82 82) u118 118)⟩,⟨(R u121 Z2112 121),(R Z6296 u82 82),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7161 u116 116),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩,Z4551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4719 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u120 (R u84 Z1221 84) 120),Z5486,(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨Z2189,(R Z6354 u82 82),Z2189,Z2189⟩,⟨(R u126 (R u120 Z3305 120) 126),Z7259,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4849 u12 12) u76 76),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1541 126),Z5631,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2428,(R (R Z6562 u28 28) u116 116),Z2428,Z2428⟩,⟨Z3503,(R Z7505 u82 82),Z3503,Z3503⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4990,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1736 u36 36),(R Z5839 u117 117),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R Z2661 u116 116),(R Z6793 u82 82),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3737,(R Z7738 u28 28),Z3737,Z3737⟩⟩,⟨⟨(R u84 Z945 84),Z5290,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1928,Z6112,Z1928,Z1928⟩,⟨(R u121 Z2963 121),Z6986,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4089⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4770 u12 12) u76 76) u93 93),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1296,(R Z5515 u93 93),Z1296,Z1296⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z6412 u28 28),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨Z3351,Z7301,Z3351,Z3351⟩⟩,⟨⟨Z450,(R (R Z4869 u12 12) u76 76),Z450,Z450⟩,⟨(R Z1574 u15 15),Z5716,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),Z6618,(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,⟨Z3569,(R (R Z7559 u82 82) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z703,Z5045,Z703,Z703⟩,⟨Z1757,Z5968,Z1757,Z1757⟩,⟨Z2735,Z6850,Z2735,Z2735⟩,⟨Z3799,Z7776,Z3799,Z3799⟩⟩,⟨⟨Z1032,Z5350,Z1032,Z1032⟩,⟨(R Z1976 u118 118),Z6192,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u57 Z3034 57),Z7062,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4307⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4792 u12 12) u76 76),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z5564 u93 93),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6460,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3388,Z7387,Z3388,Z3388⟩⟩,⟨⟨(R Z490 u76 76),(R (R (R Z4894 u12 12) u76 76) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1646,Z5756,Z1646,Z1646⟩,⟨(R u121 Z2541 121),Z6680,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,Z7613,Z3613,Z3613⟩⟩,⟨⟨(R (R Z779 u12 12) u15 15),Z5221,(R (R Z779 u12 12) u15 15),(R (R Z779 u12 12) u15 15)⟩,⟨Z1805,Z6002,Z1805,Z1805⟩,⟨(R Z2849 u56 56),(R Z6891 u28 28),(R Z2849 u56 56),(R Z2849 u56 56)⟩,⟨Z3859,(R Z7835 u116 116),Z3859,Z3859⟩⟩,⟨⟨(R u54 Z1080 54),(R Z5422 u93 93),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R (R Z2055 u36 36) u56 56),Z6248,(R (R Z2055 u36 36) u56 56),(R (R Z2055 u36 36) u56 56)⟩,⟨(R u108 Z3107 108),(R Z7129 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4435⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R (R Z4813 u12 12) u76 76) u93 93),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1424,Z5602,Z1424,Z1424⟩,⟨(R u126 Z2394 126),Z6512,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3451,Z7454,Z3451,Z3451⟩⟩,⟨⟨Z618,Z4953,Z618,Z618⟩,⟨(R u1 Z1678 1),Z5802,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2612 u82 82) u116 116) u118 118),Z6742,(R (R (R Z2612 u82 82) u116 116) u118 118),(R (R (R Z2612 u82 82) u116 116) u118 118)⟩,⟨Z3651,Z7675,Z3651,Z3651⟩⟩,⟨⟨(R u65 Z854 65),Z5263,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1876,Z6052,Z1876,Z1876⟩,⟨(R u57 Z2947 57),Z6925,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z3995 u12 12) u76 76) u93 93)⟩,⟨⟨(R u7 Z1137 7),Z5441,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2121 121),Z6308,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7197,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩,Z4583⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30388 ok30388)
