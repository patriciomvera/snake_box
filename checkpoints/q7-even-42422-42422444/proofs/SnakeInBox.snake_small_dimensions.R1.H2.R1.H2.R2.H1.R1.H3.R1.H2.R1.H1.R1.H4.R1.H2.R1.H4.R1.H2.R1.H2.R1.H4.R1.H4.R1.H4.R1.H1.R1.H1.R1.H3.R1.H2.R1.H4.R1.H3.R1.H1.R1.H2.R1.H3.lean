import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s27724 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136348502523915) (lf 57349) (lf 57349)) (node (lf 11611185285) (lf 9150638988642703196188) (lf 11611185285) (lf 11611185285)) (node (lf 1630279) (lf 9372063008604333998182) (lf 1630279) (lf 1630279)) (node (lf 16040943823) (lf 1071965575314260038) (lf 16040943823) (lf 16040943823))) (node (node (lf 352267) (lf 1008905279020367879) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 8264961099116549947444) (lf 1433647) (lf 1433647)) (node (lf 5302214727) (lf 8191210127429340741640) (lf 5302214727) (lf 5302214727)) (lf 69826438225983)) (node (node (lf 12013723795) (lf 119856096297036) (lf 12013723795) (lf 12013723795)) (node (lf 846777897163571348) (lf 8265096208204882935862) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16711950537) (lf 7453367388276404027404) (lf 16711950537) (lf 16711950537)) (lf 3375389)) (node (node (lf 121506572230797) (lf 6641602571436743295004) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 9371954905720602493000) (lf 1564735) (lf 1564735)) (node (lf 1892579) (lf 7305766419586253045782) (lf 1892579) (lf 1892579)) (lf 3391829))) (node (node (node (lf 1597573) (lf 85770967367708) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 7822239236948668891180) (lf 15503515811) (lf 15503515811)) (node (lf 44535120453701) (lf 828743704423596040) (lf 44535120453701) (lf 44535120453701)) (node (lf 17181819056) (lf 7674737355146901635140) (lf 17181819056) (lf 17181819056))) (node (node (lf 774698310208405636) (lf 100064886882358) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819226795) (lf 98961818484788) (lf 12819226795) (lf 12819226795)) (node (lf 1712209) (lf 936823496263729160) (lf 1712209) (lf 1712209)) (lf 17249067257)) (node (node (lf 99516339626117) (lf 1053958870097805396) (lf 99516339626117) (lf 99516339626117)) (node (lf 101717107859607) (lf 9150485886046581620800) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 7674521155976508391444) (lf 122610245066955) (lf 122610245066955)) (lf 3195179)) (node (node (lf 6375596055) (lf 8486313007608072929308) (lf 6375596055) (lf 6375596055)) (node (lf 17114325167) (lf 1053962166686400588) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365639) (lf 7453250302382673575962) (lf 61029808365639) (lf 61029808365639)) (lf 3408225))) (node (node (node (lf 1409392645) (lf 819749693805658123) (lf 1409392645) (lf 1409392645)) (node (lf 12416589961) (lf 9150485875051465343020) (lf 12416589961) (lf 12416589961)) (node (lf 13490512009) (lf 7453160220494521352200) (lf 13490512009) (lf 13490512009)) (node (lf 135255098540210) (lf 999913473465630800) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1695879) (lf 105562176585792) (lf 1695879) (lf 1695879)) (node (lf 106114751766673) (lf 1144013269855027252) (lf 106114751766673) (lf 106114751766673)) (node (lf 6107619411) (lf 8781316788803793485836) (lf 6107619411) (lf 6107619411)) (lf 3326211)) (node (node (lf 100615985488019) (lf 1008926172358901850) (lf 100615985488019) (lf 100615985488019)) (node (lf 136901614297269) (lf 981890277923536960) (lf 136901614297269) (lf 136901614297269)) (node (lf 53332690034775) (lf 7453340371076686266388) (lf 53332690034775) (lf 53332690034775)) (lf 3424567)) (node (node (lf 532497) (lf 8486367050803601473564) (lf 532497) (lf 532497)) (node (lf 1153027620231151792) (lf 9371927890719907987540) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 9076870067985174806694) (lf 7305766428382346068006) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3260783))) (node (node (node (lf 1105927) (lf 819754097288069172) (lf 1105927) (lf 1105927)) (node (lf 26941055131685) (lf 8265123224305089069100) (lf 26941055131685) (lf 26941055131685)) (node (lf 1053962173398212746) (lf 7231889363602151653384) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 17114783927)) (node (node (lf 9731940489) (lf 109960223096904) (lf 9731940489) (lf 9731940489)) (node (lf 1499315) (lf 8043645207327418089526) (lf 1499315) (lf 1499315)) (node (lf 14832804037) (lf 8781397853597086302220) (lf 14832804037) (lf 14832804037)) (lf 3162383)) (node (node (lf 10537361555) (lf 1053965465221333003) (lf 10537361555) (lf 10537361555)) (node (lf 12013887643) (lf 1053952271081635912) (lf 12013887643) (lf 12013887643)) (node (lf 1008928926708908190) (lf 6125057705276382412822) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3227975)) (node (node (lf 11476983971) (lf 8265096193911231774748) (lf 11476983971) (lf 11476983971)) (node (lf 14161633475) (lf 1117021358502264918) (lf 14161633475) (lf 14161633475)) (node (lf 130857656139946) (lf 8191246174918057443370) (lf 130857656139946) (lf 130857656139946)) (lf 3539321)))) (node (node (node (node (lf 548869) (lf 810733704162213916) (lf 548869) (lf 548869)) (node (lf 99517413499013) (lf 7379508371979579588652) (lf 99517413499013) (lf 99517413499013)) (node (lf 56630687948871) (lf 5682227753418909384712) (lf 56630687948871) (lf 56630687948871)) (node (lf 16040911023) (lf 122058139566174) (lf 16040911023) (lf 16040911023))) (node (node (lf 1400971) (lf 1035926877187244043) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 864790089602433076) (lf 7449485359) (lf 7449485359)) (node (lf 7449731143) (lf 7453367386077380771848) (lf 7449731143) (lf 7449731143)) (lf 141304358953183)) (node (node (lf 7748434236364146507923) (lf 136348502523980) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307680295) (lf 1035927976699150390) (lf 34638307680295) (lf 34638307680295)) (node (lf 16644833480) (lf 8781541968785162420236) (lf 16644833480) (lf 16644833480)) (lf 3178785)) (node (node (lf 990895282651873420) (lf 7822194192156302082076) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 11732417495893667069982) (lf 116554004594764) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15772475619) (lf 8191237156723686408214) (lf 15772475619) (lf 15772475619)) (lf 3359063))) (node (node (node (lf 1597575) (lf 1008892087498440732) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 9150404810258172526636) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535120453641) (lf 7453151213295266594824) (lf 44535120453641) (lf 44535120453641)) (node (lf 974947) (lf 7674755370644922777670) (lf 974947) (lf 974947))) (node (node (lf 647215) (lf 100061329932299) (lf 647215) (lf 647215)) (node (lf 16040583343) (lf 1116991671688069172) (lf 16040583343) (lf 16040583343)) (node (lf 12396644407632502259728) (lf 6051198665889813790732) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2105593)) (node (node (lf 810733704834072708) (lf 1144030862645379156) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 105015642841239) (lf 1008911876090331200) (lf 105015642841239) (lf 105015642841239)) (node (lf 999920078253867162) (lf 7453178241490100633620) (lf 999920078253867162) (lf 999920078253867162)) (lf 3211569)) (node (node (lf 14966579355) (lf 7084369465202851627036) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588483047582) (lf 1053965465221333068) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407143526599) (lf 891802893152731172) (lf 131407143526599) (lf 131407143526599)) (lf 3359079))) (node (node (node (lf 4630683653) (lf 94563100622855) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275464) (lf 1008900880974053420) (lf 101166882275464) (lf 101166882275464)) (node (lf 14027399305) (lf 8781325793804024987656) (lf 14027399305) (lf 14027399305)) (lf 8121147479)) (node (node (lf 7600842271574581133446) (lf 105562445103168) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450129) (lf 9371927873127721943092) (lf 1450129) (lf 1450129)) (node (lf 14295916739) (lf 6125012663782550487052) (lf 14295916739) (lf 14295916739)) (lf 3383707)) (node (node (lf 100066162565254) (lf 1053962168632688730) (lf 100066162565254) (lf 100066162565254)) (node (lf 12953526453) (lf 8634058116775067467840) (lf 12953526453) (lf 12953526453)) (node (lf 52232909938767) (lf 7453376399873705295892) (lf 52232909938767) (lf 52232909938767)) (lf 3309887)) (node (node (lf 10625756967207314882576) (lf 7822320292945868685340) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 4765294659) (lf 9150621005030519259220) (lf 4765294659) (lf 4765294659)) (node (lf 1621361843598311496) (lf 8191246172719034187814) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 3359091))) (node (node (node (lf 581639) (lf 864790093830291508) (lf 581639) (lf 581639)) (node (lf 3288703013) (lf 8634085127377715462188) (lf 3288703013) (lf 3288703013)) (node (lf 5436448843) (lf 7453277314084833198088) (lf 5436448843) (lf 5436448843)) (lf 206716307161192)) (node (node (lf 14026940553) (lf 981894678989979720) (lf 14026940553) (lf 14026940553)) (node (lf 1466515) (lf 900819986804178998) (lf 1466515) (lf 1466515)) (node (lf 52232641470535) (lf 7453250294686092181516) (lf 52232641470535) (lf 52232641470535)) (lf 3293455)) (node (node (lf 120407194820755) (lf 1144037459715145824) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366039781530) (lf 9371900862525073948744) (lf 103366039781530) (lf 103366039781530)) (node (lf 1144036915530023070) (lf 7231871356900223533078) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3457353)) (node (node (lf 15235113123) (lf 9371900838335818137628) (lf 15235113123) (lf 15235113123)) (node (lf 46734412128261) (lf 9150593986731289870426) (lf 46734412128261) (lf 46734412128261)) (node (lf 876589) (lf 7305793455477668479024) (lf 876589) (lf 876589)) (lf 3359103)))) (node (node (node (node (lf 548875) (lf 864776894657298443) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 8043591158634331406380) (lf 1368103) (lf 1368103)) (node (lf 98531217821735768159698950) (lf 7453115184498247565320) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 140203773485263) (lf 7674737351848366751806) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 80999653353768227677749252) (lf 1116991671687872523) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8633941016587685855284) (lf 4228243495) (lf 4228243495)) (node (lf 14966989007) (lf 7453376393276635529224) (lf 14966989007) (lf 14966989007)) (lf 140204310388959)) (node (node (lf 5704491029) (lf 139646433067019) (lf 5704491029) (lf 5704491029)) (node (lf 11437512784544503578662) (lf 8634085132875273601078) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275530) (lf 8781559983183671934988) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3195173)) (node (node (lf 253979) (lf 8486276978811053899804) (lf 253979) (lf 253979)) (node (lf 12953575583) (lf 1053958868151468108) (lf 12953575583) (lf 12953575583)) (node (lf 1851588) (lf 8191246163922941165590) (lf 1851588) (lf 1851588)) (lf 3359067))) (node (node (node (lf 1335443) (lf 1053928083772227612) (lf 1335443) (lf 1335443)) (node (lf 12416508069) (lf 8265006130714777223212) (lf 12416508069) (lf 12416508069)) (node (lf 57729259970569) (lf 8781316786604770230280) (lf 57729259970569) (lf 57729259970569)) (node (lf 679987) (lf 8191291226307494019142) (lf 679987) (lf 679987))) (node (node (lf 1302673) (lf 1008906378532012043) (lf 1302673) (lf 1302673)) (node (lf 1369121227842879504) (lf 8486457135990288580660) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 15101206729) (lf 828743704692031500) (lf 15101206729) (lf 15101206729)) (lf 2105537)) (node (node (lf 7822230220957683957892) (lf 123151745466379) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 135801968320663) (lf 1144019866924712000) (lf 135801968320663) (lf 135801968320663)) (node (lf 15101305051) (lf 747678908983590932) (lf 15101305051) (lf 15101305051)) (lf 3326257)) (node (node (lf 999903581552459926) (lf 8264961085922410414108) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 106115691421881) (lf 1117019159478976588) (lf 106115691421881) (lf 106115691421881)) (node (lf 135805726941351) (lf 855785095410728998) (lf 135805726941351) (lf 135805726941351)) (lf 3309929))) (node (node (node (lf 11074084997) (lf 954857684640038923) (lf 11074084997) (lf 11074084997)) (node (lf 10994736874783047434250) (lf 8043735273822407524396) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 99739700883462732043010058) (lf 828753600028393480) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 8523800631)) (node (node (lf 3288473613) (lf 1008911876090232843) (lf 3288473613) (lf 3288473613)) (node (lf 3557187619) (lf 9371954894725486215220) (lf 3557187619) (lf 3557187619)) (node (lf 981901281160872082) (lf 693631315408535564) (lf 981901281160872082) (lf 981901281160872082)) (lf 3293449)) (node (node (lf 172041) (lf 1117012562409111563) (lf 172041) (lf 172041)) (node (lf 1116998273120780468) (lf 8634085138372831739968) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 105785658223678075989245982) (lf 7674755343157132083220) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3522881)) (node (node (lf 3422855203) (lf 9150485866255372320796) (lf 3422855203) (lf 3422855203)) (node (lf 6644359235) (lf 1035947767908483158) (lf 6644359235) (lf 6644359235)) (node (lf 7181262891) (lf 8191291208715307974694) (lf 7181262891) (lf 7181262891)) (lf 3539315))) (node (node (node (lf 1630343) (lf 98965375254580) (lf 1630343) (lf 1630343)) (node (lf 95119232770189) (lf 9150620983040286703660) (lf 95119232770189) (lf 95119232770189)) (node (lf 5436448781) (lf 936849886690279432) (lf 5436448781) (lf 5436448781)) (lf 16712130745)) (node (node (lf 1543675923) (lf 1053952273028038728) (lf 1543675923) (lf 1543675923)) (node (lf 1387137825643986964) (lf 954863182198439990) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 65426780905495) (lf 8781415867995595816972) (lf 65426780905495) (lf 65426780905495)) (lf 3326231)) (node (node (lf 1286173) (lf 1117019159478976523) (lf 1286173) (lf 1286173)) (node (lf 1548461) (lf 1053952271081717832) (lf 1548461) (lf 1548461)) (node (lf 15101321437) (lf 747680008495218710) (lf 15101321437) (lf 15101321437)) (lf 3342667)) (node (node (lf 1315075282931302404) (lf 9150566931048665137180) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 117111478853827) (lf 9150639022727563657306) (lf 117111478853827) (lf 117111478853827)) (node (lf 69826438291535) (lf 891817192172601406) (lf 69826438291535) (lf 69826438291535)) (lf 3473791)))) (node (node (node (node (lf 1106053) (lf 85771235721244) (lf 1106053) (lf 1106053)) (node (lf 10847144907794593103878) (lf 9371756731943835041836) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1035937878814244998) (lf 6051198663690790535176) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 17248936113) (lf 936853183077679166) (lf 17248936113) (lf 17248936113))) (node (node (lf 95118293082253) (lf 864791188308672523) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 8043681235024925491252) (lf 11879702695) (lf 11879702695)) (node (lf 16040714443) (lf 8781541966586139164680) (lf 16040714443) (lf 16040714443)) (lf 1153061708850118878)) (node (node (lf 46732801122309) (lf 981901273039798283) (lf 46732801122309) (lf 46732801122309)) (node (lf 101717107957911) (lf 9150639002936354357302) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 6124994653782087483412) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3211559)) (node (node (lf 2080595991) (lf 7379508363183486566428) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117023) (lf 128649974693964) (lf 140200686117023) (lf 140200686117023)) (node (lf 1892455) (lf 936831192845123606) (lf 1892455) (lf 1892455)) (lf 3162463))) (node (node (node (lf 872488965) (lf 1116978478823964700) (lf 872488965) (lf 872488965)) (node (lf 12416508041) (lf 900814489246040108) (lf 12416508041) (lf 12416508041)) (node (lf 13490512069) (lf 6493929528659879837704) (lf 13490512069) (lf 13490512069)) (node (lf 2023603) (lf 8191291228506517274698) (lf 2023603) (lf 2023603))) (node (node (lf 1433739) (lf 1144014369970962486) (lf 1433739) (lf 1433739)) (node (lf 1450159) (lf 981883680853770292) (lf 1450159) (lf 1450159)) (node (lf 1008921229322158224) (lf 7453151215494289850380) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195139)) (node (node (lf 3691241495) (lf 136348502523990) (lf 3691241495) (lf 3691241495)) (node (lf 9076626847213796245654) (lf 8486457142587358347328) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101304989) (lf 909828289731313684) (lf 15101304989) (lf 15101304989)) (lf 3506485)) (node (node (lf 532509) (lf 864776895462899740) (lf 532509) (lf 532509)) (node (lf 141300197744817) (lf 1144050653250650188) (lf 141300197744817) (lf 141300197744817)) (node (lf 1108016365720846502) (lf 936849888703545382) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457387))) (node (node (node (lf 13221601413) (lf 1116987274648551468) (lf 13221601413) (lf 13221601413)) (node (lf 15772016811) (lf 1035922479141011500) (lf 15772016811) (lf 15772016811)) (node (lf 129207314800843) (lf 8191102041038283653128) (lf 129207314800843) (lf 129207314800843)) (lf 17114800375)) (node (node (lf 5435957257) (lf 1053947873035026443) (lf 5435957257) (lf 5435957257)) (node (lf 12282405043) (lf 9150639001836842729524) (lf 12282405043) (lf 12282405043)) (node (lf 1531270608053633044) (lf 7305658327697637818380) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3244301)) (node (node (lf 85232590831888008332066826) (lf 1144034161448697946) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12684976283) (lf 9371999937318829768768) (lf 12684976283) (lf 12684976283)) (node (lf 140202833862863) (lf 936830093333495828) (lf 140202833862863) (lf 140202833862863)) (lf 3227973)) (node (node (lf 11208532131) (lf 1053928081825824796) (lf 11208532131) (lf 11208532131)) (node (lf 15235326147) (lf 1035951066443415638) (lf 15235326147) (lf 15235326147)) (node (lf 131407411962027) (lf 936849888971980842) (lf 131407411962027) (lf 131407411962027)) (lf 3424633))) (node (node (node (lf 900799099506311300) (lf 98965106901044) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 792728653582860428) (lf 819754093328646196) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 5436465227) (lf 7231979435594699227144) (lf 5436465227) (lf 5436465227)) (lf 2105533)) (node (node (lf 10403094675) (lf 116557292929100) (lf 10403094675) (lf 10403094675)) (node (lf 103916265447589) (lf 1053942375476985910) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 101164465848332) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3244315)) (node (node (lf 1946329101) (lf 1117021359777448042) (lf 1946329101) (lf 1946329101)) (node (lf 12953559197) (lf 8634058121173113978952) (lf 12953559197) (lf 12953559197)) (node (lf 17248821457) (lf 891813891356016662) (lf 17248821457) (lf 17248821457)) (lf 3244369)) (node (node (lf 99517413499043) (lf 9150593952646429409308) (lf 99517413499043) (lf 99517413499043)) (node (lf 117111478853765) (lf 9150639026026098540640) (lf 117111478853765) (lf 117111478853765)) (node (lf 13503584176538181550126) (lf 107764488405060) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 100064618266635))))) (node (node (node (node (node (lf 90117) (lf 774704900767711243) (lf 90117) (lf 90117)) (node (lf 1417381) (lf 9371999917527620468764) (lf 1417381) (lf 1417381)) (node (lf 47833655337027) (lf 9372063010803357253738) (lf 47833655337027) (lf 47833655337027)) (node (lf 16040943791) (lf 111063023288394) (lf 16040943791) (lf 16040943791))) (node (node (lf 614411) (lf 1008905281637974068) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 8486322028001467220020) (lf 3288719403) (lf 3288719403)) (node (lf 6375989323) (lf 855758702970912776) (lf 6375989323) (lf 6375989323)) (lf 1720444884563640414)) (node (node (lf 14161207443) (lf 123151745384459) (lf 14161207443) (lf 14161207443)) (node (lf 828761849185206420) (lf 8486457137089800208438) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 15034122440) (lf 7453376395475658784780) (lf 15034122440) (lf 15034122440)) (lf 3391773)) (node (node (lf 846763051944411276) (lf 7084324429206577840156) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 69823350956087) (lf 9150620998433449492552) (lf 69823350956087) (lf 69823350956087)) (node (lf 1925347) (lf 855766399552307222) (lf 1925347) (lf 1925347)) (lf 3424597))) (node (node (node (lf 1138823) (lf 85767678558219) (lf 1138823) (lf 1138823)) (node (lf 12282355879) (lf 8043600165833586163756) (lf 12282355879) (lf 12282355879)) (node (lf 57729259987013) (lf 7010429355525432049672) (lf 57729259987013) (lf 57729259987013)) (node (lf 15973613744) (lf 891820485338775620) (lf 15973613744) (lf 15973613744))) (node (node (lf 774704907479523466) (lf 954863185621057590) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16040452267) (lf 981883680853688372) (lf 16040452267) (lf 16040452267)) (node (lf 53331750395977) (lf 999873891047030792) (lf 53331750395977) (lf 53331750395977)) (lf 2105599)) (node (node (lf 117108525670533) (lf 1053958870366240852) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669479) (lf 954868679756578880) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 8191029990041315360788) (lf 122610245066907) (lf 122610245066907)) (lf 3260715)) (node (node (lf 6375858207) (lf 8633886960198017777692) (lf 6375858207) (lf 6375858207)) (node (lf 17114325151) (lf 1117012562409111628) (lf 17114325151) (lf 17114325151)) (node (lf 56631493189671) (lf 909828290133966874) (lf 56631493189671) (lf 56631493189671)) (lf 3440993))) (node (node (node (lf 2483134469) (lf 864785695515344940) (lf 2483134469) (lf 2483134469)) (node (lf 101166882275492) (lf 954857684640301100) (lf 101166882275492) (lf 101166882275492)) (node (lf 14027399365) (lf 7674521149379438624776) (lf 14027399365) (lf 14027399365)) (node (lf 2023543) (lf 1071971067906293840) (lf 2023543) (lf 2023543))) (node (node (lf 1433759) (lf 105558217064459) (lf 1433759) (lf 1433759)) (node (lf 12953460909) (lf 8265123228703135580212) (lf 12953460909) (lf 12953460909)) (node (lf 5839151171) (lf 6051207673089068548108) (lf 5839151171) (lf 5839151171)) (lf 3449251)) (node (node (lf 819742003734659206) (lf 1008926169741606923) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12953526455) (lf 1053947873035206720) (lf 12953526455) (lf 12953526455)) (node (lf 69825498701915) (lf 7305793440084505690132) (lf 69825498701915) (lf 69825498701915)) (lf 3522871)) (node (node (lf 794641) (lf 8633941003393546321948) (lf 794641) (lf 794641)) (node (lf 1153027620231119024) (lf 8634085149367948017748) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 66527500755017) (lf 855775195645329446) (lf 66527500755017) (lf 66527500755017)) (lf 3285391))) (node (node (node (lf 73735) (lf 819754091852234763) (lf 73735) (lf 73735)) (node (lf 26941055131661) (lf 8634058105779951190060) (lf 26941055131661) (lf 26941055131661)) (node (lf 1053962173196812426) (lf 7305676339897124077576) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 16577781943)) (node (node (lf 11879456909) (lf 954873081225707592) (lf 11879456909) (lf 11879456909)) (node (lf 12282388643) (lf 8633941017687197483062) (lf 12282388643) (lf 12282388643)) (node (lf 14832803989) (lf 828755799320117260) (lf 14832803989) (lf 14832803989)) (lf 3211535)) (node (node (lf 120407060603027) (lf 1117015861950873696) (lf 120407060603027) (lf 120407060603027)) (node (lf 104466222563498) (lf 1117002666804346952) (lf 104466222563498) (lf 104466222563498)) (node (lf 1144037465621479582) (lf 7305649325995941199894) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3260743)) (node (node (lf 12013854883) (lf 8486457122796149047324) (lf 12013854883) (lf 12013854883)) (node (lf 15235375299) (lf 1144050653250650198) (lf 15235375299) (lf 15235375299)) (node (lf 130857655943338) (lf 891806191687614506) (lf 130857655943338) (lf 130857655943338)) (lf 3187075)))) (node (node (node (node (lf 548871) (lf 819740903148535836) (lf 548871) (lf 548871)) (node (lf 12148121765) (lf 810742496027377708) (lf 12148121765) (lf 12148121765)) (node (lf 98530627489893313900199942) (lf 6272523563778688778248) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17114718415) (lf 130854232637544) (lf 17114718415) (lf 17114718415))) (node (node (lf 1663115) (lf 1053941277911760948) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 7822284277342989189172) (lf 3154468903) (lf 3154468903)) (node (lf 7449862223) (lf 7674728314962298044424) (lf 7449862223) (lf 7449862223)) (lf 141304358953151)) (node (node (lf 1220629) (lf 136347495530507) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 1053942375477067830) (lf 30239992635415) (lf 30239992635415)) (node (lf 136354475966664) (lf 7674755338759085572108) (lf 136354475966664) (lf 136354475966664)) (lf 3277089)) (node (node (lf 8117414155484147122316) (lf 774704903586414620) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11732696719620923834398) (lf 981901273039798348) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15772442819) (lf 882787997316579350) (lf 15772442819) (lf 15772442819)) (lf 3408215))) (node (node (node (lf 1204363) (lf 1008892084880637963) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 9371765739143089799212) (lf 127005875364007) (lf 127005875364007)) (node (lf 57729259986953) (lf 7674512142180183867400) (lf 57729259986953) (lf 57729259986953)) (node (lf 974931) (lf 8191264204709729747014) (lf 974931) (lf 974931))) (node (node (lf 81605370723245044590002182) (lf 981884783385329718) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1450033) (lf 1144013269854945332) (lf 1450033) (lf 1450033)) (node (lf 123709085573321) (lf 6124985642184786214924) (lf 123709085573321) (lf 123709085573321)) (lf 17249018081)) (node (node (lf 954848892909928580) (lf 119855827861590) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 105015642742935) (lf 1035933474257207360) (lf 105015642742935) (lf 105015642742935)) (node (lf 999920078253801626) (lf 828752501322055700) (lf 999920078253801626) (lf 999920078253801626)) (lf 3244337)) (node (node (lf 12819095703) (lf 819740899189112860) (lf 12819095703) (lf 12819095703)) (node (lf 1581121) (lf 1117015860944044108) (lf 1581121) (lf 1581121)) (node (lf 131407143526567) (lf 999889284209819684) (lf 131407143526567) (lf 131407143526567)) (lf 3457383))) (node (node (node (lf 4630814725) (lf 94567060308012) (lf 4630814725) (lf 4630814725)) (node (lf 101166882259080) (lf 1035922479140929580) (lf 101166882259080) (lf 101166882259080)) (node (lf 936859236700815496) (lf 7453178234893030866952) (lf 936859236700815496) (lf 936859236700815496)) (lf 8121147447)) (node (node (lf 1187857) (lf 981890280943468608) (lf 1187857) (lf 1187857)) (node (lf 12953460881) (lf 8486511179185817124916) (lf 12953460881) (lf 12953460881)) (node (lf 14295916691) (lf 6272586616372495335436) (lf 14295916691) (lf 14295916691)) (lf 3178761)) (node (node (lf 819742003734659206) (lf 1053962166686400523) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 136902151184565) (lf 9150566950839874437184) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364451415) (lf 7674737328758622568468) (lf 69825364451415) (lf 69825364451415)) (lf 3350935)) (node (node (lf 1335331) (lf 900805693153017884) (lf 1335331) (lf 1335331)) (node (lf 5033730115) (lf 9371981933915436531796) (lf 5033730115) (lf 5033730115)) (node (lf 197920146923592) (lf 891803992664358950) (lf 197920146923592) (lf 197920146923592)) (lf 3391859))) (node (node (node (lf 1122439) (lf 900818890580885556) (lf 1122439) (lf 1122439)) (node (lf 97318390292645) (lf 9150593961442522431532) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921869) (lf 882806691161735176) (lf 44535388921869) (lf 44535388921869)) (lf 206716307161192)) (node (node (lf 14027202705) (lf 1008916276754251848) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 8486403093894271664182) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 7674611223571009454092) (lf 47834326425623) (lf 47834326425623)) (lf 3326223)) (node (node (lf 14698143899) (lf 1144037459110920203) (lf 14698143899) (lf 14698143899)) (node (lf 104465551409306) (lf 981894675970048072) (lf 104465551409306) (lf 104465551409306)) (node (lf 1843297) (lf 7305658333195195957270) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 8338730055520019054755) (lf 1053928081825906716) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 97926090784102505085681668) (lf 9371954915616207143002) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 630829) (lf 8191246178216592326704) (lf 630829) (lf 630829)) (lf 3383707)))) (node (node (node (node (lf 286739) (lf 900805696441352220) (lf 286739) (lf 286739)) (node (lf 56628540137507) (lf 8264952087519248678956) (lf 56628540137507) (lf 56628540137507)) (node (lf 127007486189767) (lf 630578721601978376) (lf 127007486189767) (lf 127007486189767)) (node (lf 140203773485231) (lf 891817186803892286) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 81000833945388945089052676) (lf 1116991672963498036) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 900818886621462580) (lf 7449468967) (lf 7449468967)) (node (lf 16040730831) (lf 7674737322161552801800) (lf 16040730831) (lf 16040730831)) (lf 140204310388927)) (node (node (lf 5704425477) (lf 116557292945492) (lf 5704425477) (lf 5704425477)) (node (lf 11437512784544503578646) (lf 9371954895824997842998) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224275482) (lf 8781650055176219508748) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3227941)) (node (node (lf 253975) (lf 8633850931400998748188) (lf 253975) (lf 253975)) (node (lf 17114341567) (lf 1117009263874179148) (lf 17114341567) (lf 17114341567)) (node (lf 1851556) (lf 891795196571336726) (lf 1851556) (lf 1851556)) (lf 3391835))) (node (node (node (lf 1597587) (lf 1053928081825431563) (lf 1597587) (lf 1597587)) (node (lf 11208532105) (lf 8633941012189639344172) (lf 11208532105) (lf 11208532105)) (node (lf 57729796874249) (lf 6051207670890045292552) (lf 57729796874249) (lf 57729796874249)) (node (lf 1666396739890462770) (lf 936857581124190278) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 1433745) (lf 1035927978913873974) (lf 1433745) (lf 1433745)) (node (lf 1369129474381430800) (lf 8634031088580233429044) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 123709085524113) (lf 7010429357724455305228) (lf 123709085524113) (lf 123709085524113)) (lf 17248821441)) (node (node (lf 954862087519248516) (lf 126452897726550) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 7010591510958326464662) (lf 954868679890862144) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832853205) (lf 828759098391920660) (lf 14832853205) (lf 14832853205)) (lf 3375413)) (node (node (lf 532511) (lf 8633895967397272535068) (lf 532511) (lf 532511)) (node (lf 106115691421873) (lf 1144040757645852748) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407143297191) (lf 882806693175001126) (lf 131407143297191) (lf 131407143297191)) (lf 3342697))) (node (node (node (lf 13221568645) (lf 981879282806915083) (lf 13221568645) (lf 13221568645)) (node (lf 11745468587) (lf 8265096202707324796972) (lf 11745468587) (lf 11745468587)) (node (lf 99740291179273090748661770) (lf 7231871349203642138632) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 7986798679)) (node (node (lf 5435957261) (lf 1035933476472012864) (lf 5435957261) (lf 5435957261)) (node (lf 3557187603) (lf 8634112153373526245428) (lf 3557187603) (lf 3557187603)) (node (lf 1744981) (lf 7305649320498383061004) (lf 1744981) (lf 1744981)) (lf 3326217)) (node (node (lf 153933104447496) (lf 1117012563684425818) (lf 153933104447496) (lf 153933104447496)) (node (lf 12819341483) (lf 9371954901322555981888) (lf 12819341483) (lf 12819341483)) (node (lf 123710025195727) (lf 8191264177221939052564) (lf 123710025195727) (lf 123710025195727)) (lf 3547567)) (node (node (lf 2886000675) (lf 981870486714155036) (lf 2886000675) (lf 2886000675)) (node (lf 13356277955) (lf 1053962166686400598) (lf 13356277955) (lf 13356277955)) (node (lf 61030076604459) (lf 999890383721447462) (lf 61030076604459) (lf 61030076604459)) (lf 3252619))) (node (node (node (lf 1122313) (lf 954862086109429812) (lf 1122313) (lf 1122313)) (node (lf 103915728511141) (lf 9150638997438796218412) (lf 103915728511141) (lf 103915728511141)) (node (lf 5167947789) (lf 999900281473581064) (lf 5167947789) (lf 5167947789)) (lf 17249018041)) (node (node (lf 1812111379) (lf 1117002667811340360) (lf 1812111379) (lf 1812111379)) (node (lf 169328347742228) (lf 100061330112566) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104422856248672326) (lf 7453277316283856453644) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3408153)) (node (node (lf 1946378261) (lf 1144040758250029158) (lf 1946378261) (lf 1946378261)) (node (lf 1548445) (lf 1117002666804428872) (lf 1548445) (lf 1548445)) (node (lf 15101321425) (lf 7305703369191469744150) (lf 15101321425) (lf 15101321425)) (lf 3391821)) (node (node (lf 1315079680977813508) (lf 9371927859933582409756) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 13490495683) (lf 9372063002007264231514) (lf 13490495683) (lf 13490495683)) (node (lf 69826438291503) (lf 104465953521726) (lf 69826438291503) (lf 69826438291503)) (lf 3506559)))) (node (node (node (node (lf 1138821) (lf 954848891969896476) (lf 1138821) (lf 1138821)) (node (lf 10847144912193109417990) (lf 7084369473998944649260) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1035941177416278150) (lf 6124985639985762959368) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16040730801) (lf 999903577860980798) (lf 16040730801) (lf 16040730801))) (node (node (lf 95118293049477) (lf 900819990092513334) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819243183) (lf 8265042163909842763828) (lf 12819243183) (lf 12819243183)) (node (lf 14966972615) (lf 8191264170624869285896) (lf 14966972615) (lf 14966972615)) (lf 1153061708850118846)) (node (node (lf 99516339626131) (lf 1008922873824018516) (lf 99516339626131) (lf 99516339626131)) (node (lf 105015777091751) (lf 900825483691229248) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610379350219) (lf 6493929535256949604372) (lf 122610379350219) (lf 122610379350219)) (lf 3227943)) (node (node (lf 4228112411) (lf 810733699934355484) (lf 4228112411) (lf 4228112411)) (node (lf 12819292335) (lf 136347495612492) (lf 12819292335) (lf 12819292335)) (node (lf 61029942616135) (lf 999881587628425238) (lf 61029942616135) (lf 61029942616135)) (lf 3277151))) (node (node (node (lf 1409359877) (lf 1144000076319801372) (lf 1409359877) (lf 1409359877)) (node (lf 12416589989) (lf 8043681230626878980140) (lf 12416589989) (lf 12416589989)) (node (lf 110514274869385) (lf 828744803935240200) (lf 110514274869385) (lf 110514274869385)) (node (lf 1859795) (lf 999910174930747466) (lf 1859795) (lf 1859795))) (node (node (lf 1695883) (lf 900825487650652224) (lf 1695883) (lf 1695883)) (node (lf 12953460911) (lf 1008905279020646452) (lf 12953460911) (lf 12953460911)) (node (lf 1728595) (lf 7674512144379207122956) (lf 1728595) (lf 1728595)) (lf 3252619)) (node (node (lf 5838921751) (lf 136347495612427) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 8634031095177303195712) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832803997) (lf 936849887495585812) (lf 14832803997) (lf 14832803997)) (lf 3522869)) (node (node (lf 794653) (lf 864776896133988380) (lf 794653) (lf 794653)) (node (lf 869299194305118384) (lf 981901273039814740) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1071983720075411622) (lf 999900283486847014) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539307))) (node (node (node (lf 11074183301) (lf 1116987273641295883) (lf 11074183301) (lf 11074183301)) (node (lf 15771984035) (lf 1053936877918928940) (lf 15771984035) (lf 15771984035)) (node (lf 129207314768067) (lf 747672311913824264) (lf 129207314768067) (lf 129207314768067)) (lf 16712130791)) (node (node (lf 401425) (lf 1116998269764829248) (lf 401425) (lf 401425)) (node (lf 1482931) (lf 9371999930721760002100) (lf 1482931) (lf 1482931)) (node (lf 1531270608053633044) (lf 7453232280287582666764) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260685)) (node (node (lf 10404368998033136959498) (lf 1035951068658057312) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12819259563) (lf 954873077803089992) (lf 12819259563) (lf 12819259563)) (node (lf 140202833862815) (lf 999880488116797460) (lf 140202833862815) (lf 140202833862815)) (lf 3342661)) (node (node (lf 11476967587) (lf 1116978477548535836) (lf 11476967587) (lf 11476967587)) (node (lf 13624729795) (lf 1117015860944044118) (lf 13624729795) (lf 13624729795)) (node (lf 131407411765419) (lf 999900283755282474) (lf 131407411765419) (lf 131407411765419)) (lf 3449251))) (node (node (node (lf 1138699) (lf 98961818288139) (lf 1138699) (lf 1138699)) (node (lf 846773498580123788) (lf 7822239241346715402292) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 5436465223) (lf 7305766411889671651336) (lf 5436465223) (lf 5436465223)) (lf 1810621)) (node (node (lf 12013707411) (lf 116553870311435) (lf 12013707411) (lf 12013707411)) (node (lf 103916265447573) (lf 1116992771199696950) (lf 103916265447573) (lf 103916265447573)) (node (lf 15101239497) (lf 7453340366678639755276) (lf 15101239497) (lf 15101239497)) (lf 3277083)) (node (node (lf 1279038238836817932) (lf 1144042957273284714) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 12685058221) (lf 9150566955237920948296) (lf 12685058221) (lf 12685058221)) (node (lf 1153045214564942032) (lf 999900282413105174) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3260753)) (node (node (lf 11611185315) (lf 9371954881531346681884) (lf 11611185315) (lf 11611185315)) (node (lf 13490495621) (lf 9371999954911015813216) (lf 13490495621) (lf 13490495621)) (node (lf 110621361574202983892762670) (lf 936857586492899398) (lf 110621361574202983892762670) (lf 110621361574202983892762670)) (lf 116557292929035))))) (node (node (node (node (node (lf 155653) (lf 810733703893778460) (lf 155653) (lf 155653)) (node (lf 1482917) (lf 9372062967922403770396) (lf 1482917) (lf 1482917)) (node (lf 56630687899719) (lf 5460866824533992112136) (lf 56630687899719) (lf 56630687899719)) (node (lf 17114718439) (lf 999913478834339920) (lf 17114718439) (lf 17114718439))) (node (node (lf 1155211) (lf 1008905279020367883) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 8633895980591412068404) (lf 3288719399) (lf 3288719399)) (node (lf 7449731147) (lf 8781505937789120135176) (lf 7449731147) (lf 7449731147)) (lf 1720444884563640382)) (node (node (lf 12013756563) (lf 126450682920971) (lf 12013756563) (lf 12013756563)) (node (lf 846776247694688404) (lf 8634031089679745056822) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 16644833492) (lf 8191246158425383026700) (lf 16644833492) (lf 16644833492)) (lf 3440925)) (node (node (lf 990878240020267148) (lf 7379472334386467536924) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 69823350956063) (lf 9371981927318366765128) (lf 69823350956063) (lf 69823350956063)) (node (lf 1859779) (lf 7305793441184017317910) (lf 1859779) (lf 1859779)) (lf 3490133))) (node (node (node (lf 1204359) (lf 981870489734168604) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 8264961094718503436332) (lf 15503581351) (lf 15503581351)) (node (lf 40136939708425) (lf 7231790284410349322248) (lf 40136939708425) (lf 40136939708425)) (node (lf 140753461969072) (lf 936856481612562500) (lf 140753461969072) (lf 140753461969072))) (node (node (lf 774704907278172292) (lf 954863182198259723) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12819226791) (lf 1008905279020564532) (lf 12819226791) (lf 12819226791)) (node (lf 101553310987325458780586000) (lf 5534689831825006821388) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 17249067233)) (node (node (lf 117110136348821) (lf 1117009264881107028) (lf 117110136348821) (lf 117110136348821)) (node (lf 135802102669463) (lf 105558888251456) (lf 135802102669463) (lf 135802102669463)) (node (lf 122610245001371) (lf 675621314945531924) (lf 122610245001371) (lf 122610245001371)) (lf 3309867)) (node (node (lf 10671579287) (lf 9150395794262824747036) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833775) (lf 1144034160575987788) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808136231) (lf 101165405372442) (lf 61029808136231) (lf 61029808136231)) (lf 3490145))) (node (node (node (lf 4630618117) (lf 864785690750451723) (lf 4630618117) (lf 4630618117)) (node (lf 96768164659336) (lf 94563771973676) (lf 96768164659336) (lf 96768164659336)) (node (lf 114912455598217) (lf 8191029983444245594120) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523817079) (lf 1071978764487688286) (lf 8523817079) (lf 8523817079))) (node (node (lf 1695903) (lf 954868683179196480) (lf 1695903) (lf 1695903)) (node (lf 11879686289) (lf 8486484157588052852788) (lf 11879686289) (lf 11879686289)) (node (lf 5839151123) (lf 7305586270103599759372) (lf 5839151123) (lf 5839151123)) (lf 3514795)) (node (node (lf 86871553228934) (lf 1035947770123173978) (lf 86871553228934) (lf 86871553228934)) (node (lf 136902151184567) (lf 8265123235300205346880) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332690001999) (lf 7453367392674450538516) (lf 53332690001999) (lf 53332690001999)) (lf 3244351)) (node (node (lf 794689) (lf 9371810766343270563868) (lf 794689) (lf 794689)) (node (lf 1153027620096901296) (lf 9150593983432754987092) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 197920146923622) (lf 882796793409601574) (lf 197920146923622) (lf 197920146923622)) (lf 3309935))) (node (node (node (lf 188423) (lf 864790093561856052) (lf 188423) (lf 188423)) (node (lf 24741897609229) (lf 9150566939844758159404) (lf 24741897609229) (lf 24741897609229)) (node (lf 8634058124478159274122) (lf 765686710423339016) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1144050661371723958)) (node (node (lf 14026940557) (lf 109960223178824) (lf 14026940557) (lf 14026940557)) (node (lf 12282388627) (lf 900819986133090358) (lf 12282388627) (lf 12282388627)) (node (lf 14295802005) (lf 7010528436916257636364) (lf 14295802005) (lf 14295802005)) (lf 3244303)) (node (node (lf 14698127515) (lf 1117015860944044043) (lf 14698127515) (lf 14698127515)) (node (lf 104466222563482) (lf 954873077937373256) (lf 104466222563482) (lf 104466222563482)) (node (lf 9371954918371161129118) (lf 738672809240461334) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293511)) (node (node (lf 15235080355) (lf 8634031075386093895708) (lf 15235080355) (lf 15235080355)) (node (lf 1613893) (lf 8486511200076538052698) (lf 1613893) (lf 1613893)) (node (lf 129207784521898) (lf 909820590197129258) (lf 129207784521898) (lf 129207784521898)) (lf 3219847)))) (node (node (node (node (lf 155659) (lf 819740897712504843) (lf 155659) (lf 155659)) (node (lf 11611185285) (lf 7822230229749414133804) (lf 11611185285) (lf 11611185285)) (node (lf 98531217785703672605851654) (lf 7231754255613330292744) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 17114718383) (lf 7305793463174249873470) (lf 17114718383) (lf 17114718383))) (node (node (lf 1155085) (lf 1053941278180196404) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 8043645206227906461748) (lf 4228243499) (lf 4228243499)) (node (lf 14027448523) (lf 8191237149027105013768) (lf 14027448523) (lf 14027448523)) (lf 141304358887647)) (node (node (lf 5704425491) (lf 136348770959436) (lf 5704425491) (lf 5704425491)) (node (lf 34638307581975) (lf 8265123229802647207990) (lf 34638307581975) (lf 34638307581975)) (node (lf 1794139) (lf 8191264172823892541452) (lf 1794139) (lf 1794139)) (lf 3326241)) (node (node (lf 990895282651824268) (lf 8043555121041219354652) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 12953575607) (lf 1008922871206674508) (lf 12953575607) (lf 12953575607)) (node (lf 15772442787) (lf 7453376400973216923670) (lf 15772442787) (lf 15772442787)) (lf 3424599))) (node (node (node (lf 1335435) (lf 1035913685262712860) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 864785691555921964) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57729796874309) (lf 8191020976244990836744) (lf 57729796874309) (lf 57729796874309)) (node (lf 974899) (lf 909835983359918150) (lf 974899) (lf 974899))) (node (node (lf 1187979) (lf 981884780365135883) (lf 1187979) (lf 1187979)) (node (lf 35737416622125) (lf 954862082821095476) (lf 35737416622125) (lf 35737416622125)) (node (lf 14027448521) (lf 6272559594774731063308) (lf 14027448521) (lf 14027448521)) (lf 17249018049)) (node (node (lf 954862087519248530) (lf 119852807929867) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 135802505322663) (lf 1053947873035124800) (lf 135802505322663) (lf 135802505322663)) (node (lf 990912328639266970) (lf 738671709728833556) (lf 990912328639266970) (lf 990912328639266970)) (lf 3260721)) (node (node (lf 14966579351) (lf 7822239228152575868956) (lf 14966579351) (lf 14966579351)) (node (lf 4362592305) (lf 1144037459110920268) (lf 4362592305) (lf 4362592305)) (node (lf 127008828350631) (lf 828755801064947750) (lf 127008828350631) (lf 127008828350631)) (lf 3178857))) (node (node (node (lf 9463472261) (lf 94563100622859) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1116987273641558060) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 7674539163777948139528) (lf 1663051) (lf 1663051)) (lf 8523800679)) (node (node (lf 1140957193) (lf 981890277923356683) (lf 1140957193) (lf 1140957193)) (node (lf 1466419) (lf 8634085131775761973300) (lf 1466419) (lf 1466419)) (node (lf 14698569923) (lf 7305604284502109274124) (lf 14698569923) (lf 14698569923)) (lf 3211529)) (node (node (lf 188437) (lf 1053962168901124186) (lf 188437) (lf 188437)) (node (lf 16711622837) (lf 9371927879724791709760) (lf 16711622837) (lf 16711622837)) (node (lf 69825364418639) (lf 8191246162823429537812) (lf 69825364418639) (lf 69825364418639)) (lf 3408193)) (node (node (lf 2617548835) (lf 8265042150715703230492) (lf 2617548835) (lf 2617548835)) (node (lf 5033746499) (lf 9150639019429028773972) (lf 5033746499) (lf 5033746499)) (node (lf 1925227) (lf 909818391173873702) (lf 1925227) (lf 1925227)) (lf 3424627))) (node (node (node (lf 1237127) (lf 98965106819124) (lf 1237127) (lf 1237127)) (node (lf 97318390292621) (lf 9371954890327439704108) (lf 97318390292621) (lf 97318390292621)) (node (lf 42336231399437) (lf 891813890416492552) (lf 42336231399437) (lf 42336231399437)) (lf 25233924214)) (node (node (lf 936845489248239752) (lf 1035937874518523976) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 169328347856932) (lf 8633977046484216512566) (lf 169328347856932) (lf 169328347856932)) (node (lf 65427317907527) (lf 8191120057635816423436) (lf 65427317907527) (lf 65427317907527)) (lf 3227927)) (node (node (lf 14698111123) (lf 1053968763756265483) (lf 14698111123) (lf 14698111123)) (node (lf 1581245) (lf 1008916274136924232) (lf 1581245) (lf 1581245)) (node (lf 6510338129) (lf 7674593214670058078230) (lf 6510338129) (lf 6510338129)) (lf 3195211)) (node (node (lf 1351717) (lf 1116978477548617756) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 9150621008329054142554) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1957999) (lf 891809490222497840) (lf 1957999) (lf 1957999)) (lf 3408255)))) (node (node (node (node (lf 548899) (lf 85770967285788) (lf 548899) (lf 548899)) (node (lf 56628540203047) (lf 8633886968994110799916) (lf 56628540203047) (lf 56628540203047)) (node (lf 927851487757353094) (lf 5534689829625983565832) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9372022478413690945710) (lf 8781541996272953114686) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 81000834017446539126980612) (lf 1144013270459334708) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 7822320306140008218676) (lf 7449600047) (lf 7449600047)) (node (lf 13893198023) (lf 8191246156226359771144) (lf 13893198023) (lf 13893198023)) (lf 140204310257855)) (node (node (lf 5704687637) (lf 116554004594699) (lf 5704687637) (lf 5704687637)) (node (lf 11437512780695877238806) (lf 9150620988537844842550) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1558297154224209946) (lf 1071933684510949388) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3309861)) (node (node (lf 516127) (lf 9150359765465805717532) (lf 516127) (lf 516127)) (node (lf 140200686117047) (lf 1144030862041055308) (lf 140200686117047) (lf 140200686117047)) (node (lf 15168209060) (lf 8781541974282720559126) (lf 15168209060) (lf 15168209060)) (lf 3440987))) (node (node (node (lf 1597603) (lf 1116978478555529244) (lf 1597603) (lf 1597603)) (node (lf 12416589991) (lf 9150449846254446313516) (lf 12416589991) (lf 12416589991)) (node (lf 12101532530700077023300) (lf 6124994647185017716744) (lf 12101532530700077023300) (lf 12101532530700077023300)) (node (lf 2023651) (lf 999907975907491910) (lf 2023651) (lf 2023651))) (node (node (lf 1695889) (lf 1035927976698888203) (lf 1695889) (lf 1695889)) (node (lf 11879702701) (lf 9150539922645040398388) (lf 11879702701) (lf 11879702701)) (node (lf 14027399313) (lf 7231790286609372577804) (lf 14027399313) (lf 14027399313)) (lf 3162371)) (node (node (lf 1237015) (lf 126450683002891) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 8043735284817523802176) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14832853149) (lf 855785094202769428) (lf 14832853149) (lf 14832853149)) (lf 3391797)) (node (node (lf 794655) (lf 9371765730346996776988) (lf 794655) (lf 794655)) (node (lf 106115691389105) (lf 1117021358502264908) (lf 106115691389105) (lf 106115691389105)) (node (lf 135805189808295) (lf 891813892429758502) (lf 135805189808295) (lf 135805189808295)) (lf 3391851))) (node (node (node (lf 10000375941) (lf 1035922479140667403) (lf 10000375941) (lf 10000375941)) (node (lf 11611234467) (lf 8634031084182186917932) (lf 11611234467) (lf 11611234467)) (node (lf 99740291233317385855918090) (lf 7305658325498614562824) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 7986798647)) (node (node (lf 139273) (lf 1035933474257109003) (lf 139273) (lf 139273)) (node (lf 3691405347) (lf 9150620987438333214772) (lf 3691405347) (lf 3691405347)) (node (lf 186922681647172) (lf 6272640659568023879692) (lf 186922681647172) (lf 186922681647172)) (lf 3178765)) (node (node (lf 1269787) (lf 1144034161180262490) (lf 1269787) (lf 1269787)) (node (lf 12819341467) (lf 9150620994035402981440) (lf 12819341467) (lf 12819341467)) (node (lf 140202833862875) (lf 909808495569223700) (lf 140202833862875) (lf 140202833862875)) (lf 3178821)) (node (node (lf 3422871587) (lf 1008892084881031196) (lf 3422871587) (lf 3422871587)) (node (lf 13624713411) (lf 1117012562409111638) (lf 13624713411) (lf 13624713411)) (node (lf 13355938164155175485482) (lf 8781650069469870669862) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 3375481))) (node (node (node (lf 9740205138888510980100) (lf 954862082686615563) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 97318390243469) (lf 9371999926323713490988) (lf 97318390243469) (lf 97318390243469)) (node (lf 12248998395249496195084) (lf 101164197412872) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 140754200477880)) (node (node (lf 1812127763) (lf 1117002668079775816) (lf 1812127763) (lf 1812127763)) (node (lf 101716973740181) (lf 981884780365316150) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104422856248672278) (lf 891813890684928012) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3162395)) (node (node (lf 1946378253) (lf 1144040757645852683) (lf 1946378253) (lf 1946378253)) (node (lf 12953559221) (lf 1144024264971305032) (lf 12953559221) (lf 12953559221)) (node (lf 17248821471) (lf 792716004769005590) (lf 17248821471) (lf 17248821471)) (lf 3178833)) (node (node (lf 11611185315) (lf 8486511165991677591580) (lf 11611185315) (lf 11611185315)) (node (lf 14295802051) (lf 9150621011627589025888) (lf 14295802051) (lf 14295802051)) (node (lf 13503584176538450182190) (lf 891820490707484740) (lf 13503584176538450182190) (lf 13503584176538450182190)) (lf 3539327)))) (node (node (node (node (lf 1204357) (lf 954848888546885643) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 7379517379178834346028) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177349128326) (lf 6272559592575707807752) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 17248690353) (lf 1071961172301643838) (lf 17248690353) (lf 17248690353))) (node (node (lf 6346382602072256233604) (lf 900819985864507403) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040468655) (lf 8633977045384704884788) (lf 16040468655) (lf 16040468655)) (node (lf 16040714439) (lf 909801898499457032) (lf 16040714439) (lf 16040714439)) (lf 1153061708849987774)) (node (node (lf 117108525670547) (lf 1035944471588290644) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015777091735) (lf 900825484362317888) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610379350171) (lf 828744804740546580) (lf 122610379350171) (lf 122610379350171)) (lf 3260711)) (node (node (lf 6375596059) (lf 8043591149838238384156) (lf 6375596059) (lf 6375596059)) (node (lf 12819292319) (lf 139646433149004) (lf 12819292319) (lf 12819292319)) (node (lf 61029942616103) (lf 1071939182069088278) (lf 61029942616103) (lf 61029942616103)) (lf 3318163))) (node (node (node (lf 2483101701) (lf 1144000075715018763) (lf 2483101701) (lf 2483101701)) (node (lf 11879620745) (lf 8265042159511796252716) (lf 11879620745) (lf 11879620745)) (node (lf 14027399367) (lf 7010438362724686807048) (lf 14027399367) (lf 14027399367)) (node (lf 1859763) (lf 8781650089261079969866) (lf 1859763) (lf 1859763))) (node (node (lf 1302663) (lf 900825483422728203) (lf 1302663) (lf 1302663)) (node (lf 12953460909) (lf 1035926877187522612) (lf 12953460909) (lf 12953460909)) (node (lf 5839167571) (lf 8191020978444014092300) (lf 5839167571) (lf 5839167571)) (lf 3293443)) (node (node (lf 47832446984211) (lf 139647037456470) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 9150539929242110165056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927827197329564) (lf 999900282278887444) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3359031)) (node (node (lf 6509797393) (lf 8043645193033766928412) (lf 6509797393) (lf 6509797393)) (node (lf 9445602264933595545776) (lf 1008922871206690900) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108012517094375590) (lf 101166210678822) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162479))) (node (node (node (lf 13221666949) (lf 1116987274916986924) (lf 13221666949) (lf 13221666949)) (node (lf 8633859947400709554314) (lf 1116987273641639980) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 981897982089117834) (lf 8781397851398063046664) (lf 981897982089117834) (lf 981897982089117834)) (lf 16712130743)) (node (node (lf 663569) (lf 1116998270033264704) (lf 663569) (lf 663569)) (node (lf 12148170915) (lf 864791189114060854) (lf 12148170915) (lf 12148170915)) (node (lf 186922681532436) (lf 8191102043237306908684) (lf 186922681532436) (lf 186922681532436)) (lf 3293453)) (node (node (lf 10671595675) (lf 1035951066443415563) (lf 10671595675) (lf 10671595675)) (node (lf 12819259547) (lf 109956934762568) (lf 12819259547) (lf 12819259547)) (node (lf 140202699612319) (lf 6125012669280108625942) (lf 140202699612319) (lf 140202699612319)) (lf 3162439)) (node (node (lf 12013838499) (lf 1144000075715411996) (lf 12013838499) (lf 12013838499)) (node (lf 14161600707) (lf 1053968763756265558) (lf 14161600707) (lf 14161600707)) (node (lf 129207851638955) (lf 101166479114282) (lf 129207851638955) (lf 129207851638955)) (lf 3473785))) (node (node (node (lf 106507) (lf 981883683873701940) (lf 106507) (lf 106507)) (node (lf 846771849111306380) (lf 819754093999734836) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6376005711) (lf 7453340364479616499720) (lf 6376005711) (lf 6376005711)) (lf 17181671612)) (node (node (lf 14161191059) (lf 9328836684) (lf 14161191059) (lf 14161191059)) (node (lf 101716973625493) (lf 1144014369366573110) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950549) (lf 8191210129628363997196) (lf 16711950549) (lf 16711950549)) (lf 3293467)) (node (node (lf 86322065875085) (lf 1144042956669141003) (lf 86322065875085) (lf 86322065875085)) (node (lf 12685058205) (lf 9371927884122838220872) (lf 12685058205) (lf 12685058205)) (node (lf 1859683) (lf 101165136936982) (lf 1859683) (lf 1859683)) (lf 3342673)) (node (node (lf 12148056227) (lf 8634112140179386712092) (lf 12148056227) (lf 12148056227)) (node (lf 14295801989) (lf 9372063005305799114848) (lf 14295801989) (lf 14295801989)) (node (lf 16040943847) (lf 999907981276201030) (lf 16040943847) (lf 16040943847)) (lf 9060401163))))) (node (node (node (node (node (lf 286725) (lf 810733698323546123) (lf 286725) (lf 286725)) (node (lf 1351813) (lf 7084360466799689891884) (lf 1351813) (lf 1351813)) (node (lf 56630687883331) (lf 5534653800828964536328) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040911055) (lf 114361558171728) (lf 16040911055) (lf 16040911055))) (node (node (lf 1269899) (lf 1035926879402246196) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 7379562419573154644020) (lf 4228259887) (lf 4228259887)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (lf 1720444884563509310)) (node (node (lf 14161240211) (lf 128652189450316) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 981884780365398070) (lf 1499191) (lf 1499191)) (node (lf 16644735176) (lf 891789699013197836) (lf 16644735176) (lf 16644735176)) (lf 3522845)) (node (node (lf 990895282651873428) (lf 774704902915325980) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 69823216672815) (lf 9150639012831959007304) (lf 69823216672815) (lf 69823216672815)) (node (lf 1859747) (lf 7674728322658879438870) (lf 1859747) (lf 1859747)) (lf 3539285))) (node (node (node (lf 1335431) (lf 981870486713761803) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 8633895976193365557292) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874311) (lf 7305577260705321746440) (lf 57729796874311) (lf 57729796874311)) (node (lf 17181573296) (lf 999906876395864132) (lf 17181573296) (lf 17181573296))) (node (node (lf 647185) (lf 100064618528822) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 1053941275965358132) (lf 16040452263) (lf 16040452263)) (node (lf 12396576851988690042896) (lf 5682263784414951669772) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 17249067201)) (node (node (lf 117110136283269) (lf 1117009263874179083) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015642841255) (lf 981890277923455040) (lf 105015642841255) (lf 105015642841255)) (node (lf 999920078253867210) (lf 7305604288900155785236) (lf 999920078253867210) (lf 999920078253867210)) (lf 3178801)) (node (node (lf 12819095707) (lf 9371756723147742019612) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 1035951066443415628) (lf 140200551833759) (lf 140200551833759)) (node (lf 108203214782563847118798918) (lf 828753601907441700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3514795))) (node (node (node (lf 2483200005) (lf 900814492534374444) (lf 2483200005) (lf 2483200005)) (node (lf 101166211170440) (lf 981879282807177260) (lf 101166211170440) (lf 101166211170440)) (node (lf 13490495625) (lf 675614717875765256) (lf 13490495625) (lf 13490495625)) (lf 8121147495)) (node (node (lf 1695919) (lf 105562176667712) (lf 1695919) (lf 1695919)) (node (lf 1581233) (lf 8634058110177997701172) (lf 1581233) (lf 1581233)) (node (lf 14698586323) (lf 675616916899020812) (lf 14698586323) (lf 14698586323)) (lf 3547567)) (node (node (lf 100065692762246) (lf 1035947767908483083) (lf 100065692762246) (lf 100065692762246)) (node (lf 16711622839) (lf 8486484164185122619456) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701911) (lf 7674728321559367811092) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 6510092305) (lf 900805692481929244) (lf 6510092305) (lf 6510092305)) (node (lf 1597507) (lf 9371954912317672259668) (lf 1597507) (lf 1597507)) (node (lf 197919140266056) (lf 7453376409769309945894) (lf 197919140266056) (lf 197919140266056)) (lf 3482023))) (node (node (node (lf 319495) (lf 864790088797028363) (lf 319495) (lf 319495)) (node (lf 26941055082509) (lf 9371927868729675431980) (lf 26941055082509) (lf 26941055082509)) (node (lf 44535388921925) (lf 7305703361494888349704) (lf 44535388921925) (lf 44535388921925)) (lf 2039929)) (node (node (lf 11879456905) (lf 109960491614280) (lf 11879456905) (lf 11879456905)) (node (lf 1466531) (lf 7822320307239519846454) (lf 1466531) (lf 1466531)) (node (lf 990909030104334484) (lf 7305676342096147333132) (lf 990909030104334484) (lf 990909030104334484)) (lf 3260687)) (node (node (lf 10671579283) (lf 1117015862219309152) (lf 10671579283) (lf 10671579283)) (node (lf 104466222497946) (lf 8043735289215570313288) (lf 104466222497946) (lf 104466222497946)) (node (lf 1144037465621381278) (lf 828753600967917590) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3342663)) (node (node (lf 12013887651) (lf 9150539909450900865052) (lf 12013887651) (lf 12013887651)) (node (lf 46734412161093) (lf 8634085152666482901082) (lf 46734412161093) (lf 46734412161093)) (node (lf 876621) (lf 101166881767472) (lf 876621) (lf 876621)) (lf 3416479)))) (node (node (node (node (lf 286731) (lf 864776899422322716) (lf 286731) (lf 286731)) (node (lf 12148056197) (lf 810742496698466348) (lf 12148056197) (lf 12148056197)) (node (lf 98531217821735768226848774) (lf 7305541231908302716936) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140203773485287) (lf 882809987549134910) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 42334217805837) (lf 1116991672695062580) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 8265006135112823734324) (lf 7449468971) (lf 7449468971)) (node (lf 14027448519) (lf 882780300735184904) (lf 14027448519) (lf 14027448519)) (lf 141304358887615)) (node (node (lf 3557007381) (lf 139647037456460) (lf 3557007381) (lf 3557007381)) (node (lf 11437260579116744491030) (lf 9371927874227233570870) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909840411) (lf 909804097522712588) (lf 52232909840411) (lf 52232909840411)) (lf 3178789)) (node (node (lf 1302559) (lf 8264916049926136627228) (lf 1302559) (lf 1302559)) (node (lf 12953575599) (lf 1035944469373550668) (lf 12953575599) (lf 12953575599)) (node (lf 15235326117) (lf 7674737329858134196246) (lf 15235326117) (lf 15235326117)) (lf 3490135))) (node (node (node (lf 1597579) (lf 1035913683047514123) (lf 1597579) (lf 1597579)) (node (lf 11879637157) (lf 7822284272944942678060) (lf 11879637157) (lf 11879637157)) (node (lf 44535120437257) (lf 666607518621007880) (lf 44535120437257) (lf 44535120437257)) (node (lf 811091) (lf 8781560015069509140550) (lf 811091) (lf 811091))) (node (node (lf 1187975) (lf 1008906381149601846) (lf 1187975) (lf 1187975)) (node (lf 11215908654132681342992) (lf 8265096207105371308084) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 15101206735) (lf 6493920523659648335884) (lf 15101206735) (lf 15101206735)) (lf 2105569)) (node (node (lf 954862087049461892) (lf 123154362794070) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 135802505322647) (lf 1116998268757835840) (lf 135802505322647) (lf 135802505322647)) (node (lf 999919527894007962) (lf 828753600833699860) (lf 999919527894007962) (lf 999919527894007962)) (lf 3309873)) (node (node (lf 14966841503) (lf 819740899860201500) (lf 14966841503) (lf 14966841503)) (node (lf 175926223028272) (lf 1053968763756265548) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805726941383) (lf 828759099599880230) (lf 135805726941383) (lf 135805726941383)) (lf 3228009))) (node (node (node (lf 10000343173) (lf 94567328743468) (lf 10000343173) (lf 10000343173)) (node (lf 10994466657705893576714) (lf 1144008871808434220) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 58829979623499) (lf 693629116385280008) (lf 58829979623499) (lf 58829979623499)) (lf 8523800663)) (node (node (lf 139277) (lf 1008911878707740736) (lf 139277) (lf 139277)) (node (lf 3691421747) (lf 9150593965840568942644) (lf 3691421747) (lf 3691421747)) (node (lf 14698569875) (lf 7453178237092054122508) (lf 14698569875) (lf 14698569875)) (lf 3227913)) (node (node (lf 188425) (lf 1117012563415990362) (lf 188425) (lf 188425)) (node (lf 16711688377) (lf 8486511185782886891584) (lf 16711688377) (lf 16711688377)) (node (lf 105785658228184424664121374) (lf 891794097059708948) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3440961)) (node (node (lf 2885984291) (lf 8633977032190565351452) (lf 2885984291) (lf 2885984291)) (node (lf 5570617411) (lf 1008926169741606998) (lf 5570617411) (lf 5570617411)) (node (lf 7449960523) (lf 8781559997477323096102) (lf 7449960523) (lf 7449960523)) (lf 3506547))) (node (node (node (lf 1368199) (lf 98961147199499) (lf 1368199) (lf 1368199)) (node (lf 103915460059301) (lf 8634112148975479734316) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 909828288926007304) (lf 44535388872717) (lf 44535388872717)) (lf 25233924200)) (node (node (lf 1204243) (lf 1035937872303685643) (lf 1204243) (lf 1204243)) (node (lf 169328347856916) (lf 9371846809433940754486) (lf 169328347856916) (lf 169328347856916)) (node (lf 52232641372183) (lf 765688909446594572) (lf 52232641372183) (lf 52232641372183)) (lf 3277079)) (node (node (lf 8043492070650799079562) (lf 1117019160485757030) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1548469) (lf 1035937872303800392) (lf 1548469) (lf 1548469)) (node (lf 193520556818512) (lf 8191102048734865047574) (lf 193520556818512) (lf 193520556818512)) (lf 3260747)) (node (node (lf 10773132750418740527108) (lf 8486484144393913319452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 11953868501719538221060) (lf 9371981937213971415130) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 69826438324327) (lf 909823888732012592) (lf 69826438324327) (lf 69826438324327)) (lf 3441023)))) (node (node (node (node (lf 77978150488493595035746308) (lf 85767007469579) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10846928735012479320070) (lf 9150395803058917769260) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 8486430125394151096454) (lf 5682263782215928414216) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 17248936145) (lf 909831585313407038) (lf 17248936145) (lf 17248936145))) (node (node (lf 81000834017453136398098442) (lf 864791193073483830) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11879702699) (lf 900818887292551220) (lf 11879702699) (lf 11879702699)) (node (lf 14966972619) (lf 891787499989942280) (lf 14966972619) (lf 14966972619)) (lf 140203773386943)) (node (node (lf 46732801187861) (lf 981901276059746388) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 9371981917422762115126) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558295504352788506) (lf 5682272796012252938260) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3162407)) (node (node (lf 778271) (lf 6715425576528734748700) (lf 778271) (lf 778271)) (node (lf 140200686117039) (lf 126450683002956) (lf 140200686117039) (lf 140200686117039)) (node (lf 1605796) (lf 8191264178321450680342) (lf 1605796) (lf 1605796)) (lf 3490139))) (node (node (node (lf 7158066364012550996100) (lf 1116978477548142603) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11879637129) (lf 900814488574951468) (lf 11879637129) (lf 11879637129)) (node (lf 114912455614661) (lf 6272568599774962565128) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023635) (lf 8781650087062056714310) (lf 2023635) (lf 2023635))) (node (node (lf 1302667) (lf 1116992772206690358) (lf 1302667) (lf 1302667)) (node (lf 11879702701) (lf 9371900851529957670964) (lf 11879702701) (lf 11879702701)) (node (lf 15101206673) (lf 7305577262904345001996) (lf 15101206673) (lf 15101206673)) (lf 3187075)) (node (node (lf 5838659603) (lf 128651921014870) (lf 5838659603) (lf 5838659603)) (node (lf 9076653869361651925142) (lf 8265096213702441074752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305045) (lf 891813891221798932) (lf 15101305045) (lf 15101305045)) (lf 3424565)) (node (node (lf 237585) (lf 7379562406379015110684) (lf 237585) (lf 237585)) (node (lf 141300197744825) (lf 1144042956669141068) (lf 141300197744825) (lf 141300197744825)) (node (lf 1108016365720846534) (lf 909828290939273254) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3441003))) (node (node (node (lf 11074117765) (lf 1053936880133685292) (lf 11074117765) (lf 11074117765)) (node (lf 15772000427) (lf 9150539918246993887276) (lf 15772000427) (lf 15772000427)) (node (lf 99740291233317385788735498) (lf 7674593206973476683784) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 7986667575)) (node (node (lf 3288473609) (lf 1053947874981527616) (lf 3288473609) (lf 3288473609)) (node (lf 3691405331) (lf 9371981916323250487348) (lf 3691405331) (lf 3691405331)) (node (lf 186922681647124) (lf 828753600296828940) (lf 186922681647124) (lf 186922681647124)) (lf 3195149)) (node (node (lf 10404098780955983101962) (lf 1144034160575987723) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12685041835) (lf 9150639008433912496192) (lf 12685041835) (lf 12685041835)) (node (lf 123710025195679) (lf 8781559987581718446100) (lf 123710025195679) (lf 123710025195679)) (lf 3195205)) (node (node (lf 6644097059) (lf 1035913683047907356) (lf 6644097059) (lf 6644097059)) (node (lf 14161584323) (lf 1144034160575987798) (lf 14161584323) (lf 14161584323)) (node (lf 131407411962059) (lf 909828291207708714) (lf 131407411962059) (lf 131407411962059)) (lf 3408249))) (node (node (node (lf 13490069641) (lf 954862086377865268) (lf 13490069641) (lf 13490069641)) (node (lf 846773498580123812) (lf 9372062976718496792620) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1695823) (lf 1071957875511640072) (lf 1695823) (lf 1695823)) (lf 2105565)) (node (node (lf 10134659219) (lf 1144024265575612488) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 1008906378532192310) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419007622332438) (lf 909828289194442764) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3195163)) (node (node (lf 15944730714125) (lf 1117021358502264843) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559213) (lf 8265123239698251857992) (lf 12953559213) (lf 12953559213)) (node (lf 15101305041) (lf 882806692101259286) (lf 15101305041) (lf 15101305041)) (lf 3211601)) (node (node (lf 1351843) (lf 8634085118581622439964) (lf 1351843) (lf 1351843)) (node (lf 14295834821) (lf 9371981940512506298464) (lf 14295834821) (lf 14295834821)) (node (lf 13503516619794991923246) (lf 936856486981271620) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 85770966892555)))) (node (node (node (node (lf 1335429) (lf 954848892238331932) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 819749695282135084) (lf 12282290339) (lf 12282290339)) (node (lf 1646665) (lf 6493920521460625080328) (lf 1646665) (lf 1646665)) (node (lf 17181819088) (lf 7453376426261984362564) (lf 17181819088) (lf 17181819088))) (node (node (lf 702640716170477700) (lf 100060658843659) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11745452199) (lf 9371846808334429126708) (lf 11745452199) (lf 11745452199)) (node (lf 16040845519) (lf 8191291192222633558024) (lf 16040845519) (lf 16040845519)) (lf 1153061708313116862)) (node (node (lf 117110136283283) (lf 1035944469373550603) (lf 117110136283283) (lf 117110136283283)) (node (lf 135802505339063) (lf 8265042170506912530496) (lf 135802505339063) (lf 135802505339063)) (node (lf 121510733373595) (lf 7305586274501646270484) (lf 121510733373595) (lf 121510733373595)) (lf 3309863)) (node (node (lf 4228112407) (lf 8264952078723155656732) (lf 4228112407) (lf 4228112407)) (node (lf 17114325175) (lf 1008926169741606988) (lf 17114325175) (lf 17114325175)) (node (lf 57731273252903) (lf 828753601236353050) (lf 57731273252903) (lf 57731273252903)) (lf 3342687))) (node (node (node (lf 4630585349) (lf 810742494416699403) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 8633977040986658373676) (lf 12416491657) (lf 12416491657)) (node (lf 114912455614601) (lf 7305586267904576503816) (lf 114912455614601) (lf 114912455614601)) (node (lf 1728691) (lf 1071967769371410506) (lf 1728691) (lf 1728691))) (node (node (lf 1433735) (lf 105558217064455) (lf 1433735) (lf 1433735)) (node (lf 1450157) (lf 1053941275965440052) (lf 1450157) (lf 1450157)) (node (lf 6107603027) (lf 666609717644263436) (lf 6107603027) (lf 6107603027)) (lf 3318163)) (node (node (lf 84023517546408279781031942) (lf 139646433148939) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12416639157) (lf 9371900858127027437632) (lf 12416639157) (lf 12416639157)) (node (lf 1826911) (lf 101165002719252) (lf 1826911) (lf 1826911)) (lf 3408183)) (node (node (lf 6510092317) (lf 8265006121918684200988) (lf 6510092317) (lf 6510092317)) (node (lf 1153027620231151800) (lf 8265123246295321624660) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1108016365720617126) (lf 1071957877524906022) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244399))) (node (node (node (lf 13221798021) (lf 1144008871808172043) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1144008871808516140) (lf 1417261) (lf 1417261)) (node (lf 1053955576127045770) (lf 6494019600652427411464) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 17114783975)) (node (node (lf 5436219409) (lf 1144019867529101376) (lf 5436219409) (lf 5436219409)) (node (lf 12148170899) (lf 7822284278442500816950) (lf 12148170899) (lf 12148170899)) (node (lf 14295916741) (lf 747674510937079820) (lf 14295916741) (lf 14295916741)) (lf 3326221)) (node (node (lf 120407194837147) (lf 1053965467167572064) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819194011) (lf 981894675969966152) (lf 12819194011) (lf 12819194011)) (node (lf 1144037465621479630) (lf 7305604289999667413014) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3211591)) (node (node (lf 15235063971) (lf 954848888681562140) (lf 15235063971) (lf 15235063971)) (node (lf 15235342531) (lf 1144040757645852758) (lf 15235342531) (lf 15235342531)) (node (lf 130857656139978) (lf 7305793452179133595690) (lf 130857656139978) (lf 130857656139978)) (lf 3506553))) (node (node (node (lf 221195) (lf 981883680853491723) (lf 221195) (lf 221195)) (node (lf 846773498580074636) (lf 8043600170231632674868) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 7449747535) (lf 7674701293364533772296) (lf 7449747535) (lf 7449747535)) (lf 2089087)) (node (node (lf 10403111059) (lf 119852807847947) (lf 10403111059) (lf 10403111059)) (node (lf 846777897163571364) (lf 954863182332723254) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 16711852233) (lf 7305793435686459179020) (lf 16711852233) (lf 16711852233)) (lf 3326235)) (node (node (lf 121506572230805) (lf 1144050653854679160) (lf 121506572230805) (lf 121506572230805)) (node (lf 12684992669) (lf 9150593976835685220424) (lf 12684992669) (lf 12684992669)) (node (lf 7181492323) (lf 1071957876451164182) (lf 7181492323) (lf 7181492323)) (lf 3375445)) (node (node (lf 12148121765) (lf 9150620974244193681436) (lf 12148121765) (lf 12148121765)) (node (lf 954873085387358340) (lf 9150639029324633423974) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114718443) (lf 108864000032838) (lf 17114718443) (lf 17114718443)) (lf 123154362793995))))))
set_option maxRecDepth 524288 in
private def p27724 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1da2360c7eb0d811ea63f587a88e971d2c3d9479f8e961e7a3bec74b0ef91d6e3a5875a8f3b1e743e247b18f3a1ec238ac79d0e291e6e3e1879a8e171f0c38546b98fca1ae23abc7e50ead1c463f287108c671f4431947c98f9e18ca360c7c90c65005e36080168d731ae400b46b58d6a005a768c0671da13a4e0448e929d17022474542f780b60bda21fc071087d1176045845c814b021405240a1810a028222fc08b08bd118e0458462845b01bc116425d8112097220bc071082d052e036814a80f301ac03c409d810a0272051c08501450516036814482df021c0b7441980e2106220dc071083539b61ed8e6c9c9301bc7244f678d4a19f238ec06d0e393d962c58036830b03dc0a3c06d028d05260368148813f021404f4183830a19ec0c14f6381b63d8614382b09dd304041b547219dd21c827afc08504be028220ec07108393b4e2ff87498d461a7a1e1c79d0e910eee1e1867907751dc63a587708deb1f8c37a471f9da6087235ec0170d7a1c7a77dcefb04a139760298e5c8dcf0a8c30a421980ce0862055c6e701553d760758f5b891e03227acc0eb1eaf12440644ebf8eba1b2a370c0ab1d7e1b827aac2b901913d4e37b875e9e6f0f3479b4ee19dc202aa768c28b1da13d460758f4e8edb1f943b64f4f81120a5c0644461811611827a6c06301561b843f186cb00ea001c79842c5858a03227a5c5730c4d119604584649e9301bc14c80c89e8f10bc2524f41833601fc7a04f45875a26da7a1c4910ad13d0607a830d1dc91ba605586e90f3a1f142fc4f3d88f2018c1e68f3c9e7f018c79ec42908191bae37580aa9e7702ac37087e30d9601d279cc4e50a153cde2e984569e6b15b473046bb80c61aea799c6e101553cc676982188f971f9c3e586329d9f035c7674f2f89ca0ffa734c05b1cd13cb61d682b29e5715b42544ee19dc2086a3a3c7c30e8d3b6e00b80ab1db61ae2392c79d0e493ca607b8f249e4f0a7430a4f2580da06b40a246fd833601fc37e47598fa61d623b3c74b0ecd1bf61c481570e921e7437e46e38dc602aa76ec0ab1dba055a730c0ab095239843704f23853a187a790c3f31cb13c7e26085410a25093e040824e9e3b1df43a586de9e373c6c559811113453c6e087811513c91af63ce86bc9e3312fc76546c58d8a1e1278bc6450cd53c563f687938fce1e4a3ecc7db0fb13c4e37480aa9e231e3c3d387f28f031f9c3c04f0f85461882760cec105d93c3632785470d0d3c2e16383c09e130b1c1de4f0785da3c1639d87530fc219b2781ca650a962972780c49301913bfe24f85649dfb121c77646bf81c21afa0a1c06d03560c740a14efb81563b6c3904ef983a6169410e471b8fa61c6a367c7d30d9d3b9603280ab1dca04fa77bcec10cd53bc606d8eec8daf1f9436b4ee38fca1c82770cee30e351d860338ef08e2f06440ba80ab01261b843f186d48d7f0214026809c8d6f1c5c38f86b70d7e1b2c3b28ee08dcb1b9405546bb81561b8437286b70d761b2c3b08ee19dc201d277ac7d30ec13bce38f879d0ec93bc60e982189ddf0f3427784109ddb02ac37086b70e4e0ac2775c091055e1b5c774c7e50e513b9e045848d01911bb63e986ec9dcb1bb4771c7d30dc91cbe35f872e9dc3002420646fb8f861bea76cced90e2d3b7e3f187168def1f9437b475d8fc61d7276ec6f71db71f94371471d81ee050a377c6ef0f861c7276cc7e30d953b5e16383c49cd7022c7354ed58d7e1c7a3dac7e70f693b4e38f80ab0d7e1ba2768c1d3042d3b3e15780ab0e4e1f8c3704ecd9ca619a272bc6451cad1d0e35186050d351b1e363874283c7078c0f286409d97135c3c2866d0d8b1b143ef47e98c8a3b0c364c6c90fd13b261638ec78d62189a762c6470b8619a2761c6450d0d3b063eb87358fce1cd23a7c7d70cd91b0e3ec86c30e9e0eba364c6c90faa19b275fc6b70eea129a75ec4bd09ad3aee329840509e53ae616c83009d6f042c1774eb58d5219d2759c63105dd3ac6322866c83bb077401b4eaf8f06135a756c4bf0a253aae32886868e7b1fac39e4ea98fd21fac3994ea7859e0bba752c13b06251f363e686329d471c143c1c7db0f053a8632c869a9d3f041c08286409d3b1dfc3c8c7eb0f211d06361874106253a6e31987950fb61f3274cc77f0f131fac3c44e9786ca0d9c173825c9d2b1c1439bc7db0e6d0aee16582bb01913a4e0f482a304b93a4632b8e8f827613d2746c3790cf93a2e14f825c9d13005c3aa87e30d693a1e35086749d0b19441c183109d0712f426a4e81803a00cc1ff4e7f86ca0da404481db0542097273ec39306c90bde17b80fb0251397e1ed8e5e9cf7022c24a83db08c939e607b81289cef0ac438b87e30e4d39d61b883689ce70ddc33e441580e21052738c7630f861bba737c36f05b60bfa0efc0bb018200da0eec1dd03be1902736c071092a1052735c49708c939a617e81289ccf187c313829d1ccb127c0644e6380d6111c03c47998fc61e62730c7e30ee9397e045849508b9396e10285968ac7022c1ea8e5a8abf158c062855e9cbb01ac074844500f1396e246845c887f123c21f84149cb3083c0fe80368967113c28b44ab895612cc0644e578cd639563428e538faa39463f587e89c9f19243364e4d8c9619b2725c4c9099600da724c1e1053e08b2723c5410982144221ac4050869) (q (ReplayFast.packedGroup 6 0x1fba417c2bd07891c06356867c826714dc33e412d8266007409643bf8e02247c1df882f00fe01f449a8111111312f40bd8ea309ad1c061df882f0e0225c427e81bb12b91e5e2c883e509a90efe81089470e0225c47f7897500fe020c81388d506f21ab4444895d0a8614543ca87970f1a1fcc49a84c11e1a3a441c088b5068a0efa444c70112e240844a3902711aa1ab41bc8fef12ea01fc04184fd126a247c327854b1fae40543cb81150fe62224343834b07020efa813c70112e23fbc4ba807f010607144ae84fd126a247c32784bd0a963f5c80a87950f2e04543c687f3111213d4343813502760e0445a865d05c20d0419b502585420ea2810c3730a6a1c047fc8970a01f0f6c20b500384063f9a7fcc6a90cf93fb61ea83fe92db0b6c1b445198a961462482c78109a91c06380890491df131c2734701a01e1f5c7fc87930e0225747f6901890ab082c18247018e020f9448285e71f3225b2380c9050e02403c3eb87730f2623bc48f878109aa18c439a85e70bd625b442a85830b2607b410582ed111123be7f7897500fe020c03e90030a2a251c29984e707ca0fdc4778905094611d2805c6b1058e18823d1c2cf07060c4a1ebc63b0b26164402f83d707fd1c06085807f00fa1e8c4ae870102f620bc7fdc53920411c161f285968e033fec4a3810b00fe020c38287010e6e1e4428b863120161c043c887a312ba3fb41b79018a047095c73a502186e64066357867c9ff71e8c4ae85310d5e3fea809c5830bbd40061c083648f47400448f810b0f46042c80c9001123e408480a89470ade14fc80787d70e0601fc03e9012a0433fbc4ba84bb09ae24d43c085472041400680c8fef12ea40042639003128e1e4c2a190218f4215ba800c10b00fe01f4800882f02f61c143ec900ea00340647f789750c8a14ec33687df0f4a15bc29f85432002251a80fc583203b0fdc2c8501b859a0bba80ccfef12ea40642a38934a03312847f789750c8a19b43ea8e510d0617b430f86b1038a235280bc6790c3d14562a18514a00701fc04184bb098e400a80ac07f01063f5c25f8eaf9d5e1e52809c17b105e404629a9000a01f3fbc75889749daf1ac476b500d8d6219f23d1c7a10f461e043ec84d70c5619b2805c2ef111140262c38585006d401e2638526858b0adc162500586e219f2801c517128d40060b285289fff183430580c9096e15ea7fec60d01913fee33e89051ff317ac1b888549fef0dcc33e4ff5824a0c127f9c11702f53fc610282fe9fdb01fc04185310a6e3fb27f7c9050bce17ac4b688551fd7160c7f54fed928e3f5c48f4feb8bfe3fa612b85e09fcf160c2c94fe584ae0d8a7f1c1db04b93f863ec87b69fbf1a541b24f1f9e3e3f763ca8fdb8fb219b27ecc491096e03227ebc4bf0a2d3f5603387651dea3b54372800f04313f4e1e9843908293f4602c809e9f9f0f342158ebf881a3afc03a4fcd80ca13bc3e28e71027d3f2e01f80d7086201d27e4c5890bbd0f0e14383ad1e260f0c1c44fb581aa3ed27e3c59b0bed3df61e98f7c9f8b1b2c03a43df887a051c1ef8f789f8706ac0a24fc1807a01d27b2c58d1ec938e628685609c5712442b34e299c5611f42438e289c5738e423d8e2a9f7f16a42d786409f7b14ec33e43df86320c941eec3df07ba190276ec081051a3b7277dc081051a3bea76cced904313eee77082189f730f641ff4fb7891e105a7dac0cf18213ece097853b03113ec60d58faf81ee05127d6c5590d4a3eae30586989f5302442f580929e5706ac7954fa78c6a19d27d2c2d905fd3e8e22080789f43126c20e4f9f88fa1e9a7cec3d31ef13e6e30c867c9f33160c2c84f978bfe178a7c6c3a906e63e327cac04d013d3e4e06384b89f2314340ad4f8f87523e3617083689f170dfc13e4f89872203227c3c29b035e3d627c2c1af1cc93e0e30080c89ccb0aa47324f818936106a7bfc5830bc93df624d84149ef711bc0494d039a06167c6874f79891e10527bbc3d307fd3dd633c86269cef0a142ce8e7704313dce277813e82af1bdc0ab4f7187a610727b7c6970ad13db636780749ed712741e984169ed3167c7aec3c908193d1e25886269e83015404f4f3f8d2e0aa41d44f3781ca0282799c05501493cc60b886be9e570c740a443d987b20f5c3204ef9833a1e9a779c47f094d1a3e154868f07513bbe39e87329dd71e942b747e781a2010c13387e68677107c2844333866618e419d4ee19de610323f5c30703a63b4438c8ee304a11f9e03e8eea8fcb019c79847e380ce3b8238bc0cf0e2d1ade03486b68fb703647a347d388fa3caa3e8c2871e591f3e0418f368f9b0a447a047c780d23be23e2c4831ddd1f0e0388f5c8f7b11ec79f407580c601d20abc07f02ad085e0338216812b01f404a415980fe05620adc07f02b51036034840c812301f404844538106114a205c069081510460348410881f01a4207421d80ce087210dc067043504fe032813e88a3020c228445581061152049c07d0125025e03e809684a3020412844578106115a3dcc7db0f991e363ed878c8ee71f9c3b947038fce1c0a3d7c7d30f5d1c4e3e987128f4f1f8c79946b58fc61ad23b5c7e30f791d4e3f1876a8ea31d4c3a8473b8ea61cea383c7530e0d1e963d387a48f2f1e9c3cb478f8f4e1e3a3c2c7a70f091ece3e387b88f571f1c3d547698f8e) (ReplayFast.packedGroup 6 0xd1c87550f9817a439c1a580c121f2234c2b38e8721fa435487f813b22030d1c86f50ff80e201b40358c47084e30fa87ec07100da10cc21490fb829e364a862c3732189350e03890fb085210bc6a150fb80e201ac6138421184943ae036806b21d543ce1bc8fbca1cf1ab41a584a100e201ac87b90f309fe112c1f2834f0cea190c32d88d31dd6439c74c859f1c113a66459891d126612f409d8e98a1ef19741a29064a1e71ab4879834f21ed43e6038806b21ea38d42198c94a1ef0d2c035867511a63bac87ac429084e328a879c89b21e201b483b834f11a635ea878c13b11c943be08a84dca16b19741a090b4a1db0e0419e48d3818202f432c85668697030405e88d30ace0d2a875cd1d184201b403590e9829a30ea833c025003204ac1be812e9a3b053c0a88d1c827f0874377813e9c0b310c6e8c14d185519ce06080af09710d2e1a590e91c0a43ac33990671ba2138c33e50eb80e201ac012801920ce32546518dd109ca0bec646812908460de48685067829e0d3c8334e058696030405784b91c0943a61a58502a0cf01c40368d9b1b2210ac8684dd180da01ac871434b91a613fc6e880bd0182159c01280191a4604bc1a5834120cd348e036806b1a46438e622814d1859348e036814f02a2348a833c0bd0182159c87380bf00da009400c83a921be419c0a7815121d2348a833c06d00d631141868c809ba302f446980c10ace439c038806f00d6438487190671ba238dc30d8248a0cf02f4060856700da22cc8338932a1d30d3409750e780de01b4722c06b18b2053c6b74dd59c6e374c6e4859b1ba938de7228e350b3a38da722c59f0b4a39126e8c07100de3904718859f1ba1438e32d8eb49dd701c46fe47f39dd61fca870c06f00da197486cc2e1067143261d787510fe9431629a8165030d234e86490af068e196483b834d00e201bc03580250032437c46981c511064314871812f2172439c870811521b230b434b85bea1c71964038806d00d613fc49788eb027630fc20290cd12b54316037806d00d630d4861c13b125d234e32c90af20ee0d1c86f90c9069a01bc03580250032219487188d3218a04bc85c90e721854316038806d00d613fc46388bb02764312873c07100d6009400c812f21720454872cc270b3e30ba871c65921994386036806b004a006409790b9022a30541868c22a1bf22bc86ec1c5112d43260128019215e0d34864812f0cb241dc86e90cd21b14376038806f00da053c0a88d1921b7347c2cf8d249a43053c0a88d20a1b3256c86bc1c511a54326057865920ee030427f84b92191435649790d3838a231a866c07100de18142df50c9a19a4324868c8eb219f071445d50cd80da432e0a78d98a19301c4036842b1b1f053c6c750c788563662862c405187d430e08a8c1aa1830db41e050bf8a6a19f285ec06f00da0e7c85dc2e1067942e648d81c511893a6627a8e9909a942de038806d00d635e40a78c6ca16b01bc03682d9067142ce038806f216316042de50af8cb23a1a856c06f00da0e541994d17821e345a855c4bd21523a6474850a9822a3af2853c5db0bba16da852c2850fc91ade35b8218a14718ec31f81eaa143097484fc2e1213b0dc41b2509b834a051284cc2930431425e02680e100f1425624e84169f571a8c7d55093816a02cc34b8614a1230f5422e508f8cc21a6a846c50f02b5422e0cc80f5027d422603281a11e25421e1f18640a10b0a2c10e50838206052a840c4990bae0f8c22f507f828a0cf24a3c36d128d41f683e8805022a206a83ec111021e21ca83dc36d0cf9414e302865f0d3139ce32386688c5b1acc739462b8c5618b482950798a7215ea825c661072a412a83bc34f20c941d62c085909fdb164c2c8805f1fd941ce16f811f060941c61f983fb006d41be02c80a4a0db31446d984251b694116042808920893b6676c8074a0d71dfc3c484f4a0d3044475e47438cbe1d0a833c13b1af541963568674a0c702ec05b808b010e18dc32c85670a5d403629d8379201941861638626920f17ac483505f8bfa188282ec2050b25416e42788578116022442b4f059e0a0bba42bc5e71efe215a82cc20304f1415e167810f05dd413624286e8920f022c04485e9120d21de25f84d6903f022c0438533209920264048111021e21da404c809022a207a68bcd1702ea3292752c6571d49415625f811520a7135c828c2ef209f1cec3c34fb3810a00ac00d80871f66060a826c4c70a59412e353869ca08f0ddc8234fcf807212047e75047810a022482349079efe241a824c08b01123e5a823c2bd04f541160ff827ca087192c82147418e821fba821c313208319b436387e0a07f150c289482f86ee20ba81ec059014118a6314862f09e5079e0f381e90c8140ee79b837f013d40e603381cd0d6940de04184830f4d07be0e681eea06b038c13680a0a06719343425031893a106a028c05100f1403e80780c9010e0da2817c46b08ce32d2816cf67075140ae29c86ab1fed0c5e6c98d950b3a35aa187c30f0c5a0c5a814c50f08a1409e02d812ea0431bec36d8092a01f022415080c88d731ae43664fef80be00da390c6630c810abe14182af0e42093a751c4890b3610324bac1a501fe052a4b8c495201d257607180a0928f0e3449ac2e106c5247e3f6857f0f9523567288682916b12f478684d70f06))) (q (q (ReplayFast.packedGroup 6 0x215a829c6a320a53a4e2ec8e929d431a847505139813e016489c5137a26e4504050514587aa139a8a1c2410c45450600f8021227f0974063845ea27b059489dc5290c7e0da289cc02100aa23bc2315137816602d412e803508bd44d624f82a3019144ce24d8fd29d2b3a5417746c58d8a393a898c1651d1544be33a85b90b6e126c7e982310b2944b61a790aea257196c83b512986de0d8a893c36506d60dc47494fe19fc219b2892c63d0b79035e06b86b6a24718fc19c4f6385b60dbc1b247c984c23d8a35bc7c90d6d448624f81af0d2e1592842c1d321092e2e02d813094a32e2c2f58a50a23f12f427b510b8ca619243278c00a1ff10a421750c78cc616042db509986d209ac73f48b5822e22d2732c06b01c239927cac1cd0522085a766c0e11f293a2e26385289cc3191476686829c431ac43124d2b8796119c2284c4587520db41b44c338bb6117a0f0c1e11d153026025842d07d9301e24b85250ac9234e29c837f20311c4e0d583a88d8f0764116467384ae09da319cd33184208f469544ed850e037c730433b8a7e0d2a17cc5a521310b5616a806d00d6442c469841f018202bc17c833b0972310a19dd10b21fd0be60368429085619cc6cc42d585f20544863806d00d6442c2bc8e211812301c036806b2216431c2b98c45032e15ac17c80cf02f2311c035910b00da01bc61a88d30b3e121c16a8c33039a43343f28c390526186c62442d580d6442c036806f186a234c2cf84870e26018411d8c3906760a1485284ed09d202ac3f182d503ae18cc38586c703920eb418950c7a216431c036806b21fe310a863c8d3221601b421490c6a23b12fc26a510b829a0be2835c4bf12091b263648682a0770f3481c4e398ae638e2605c52502dd302603f807d010201ac7108c0906b2302a710c0af003240ea6c5c4251c491f9e31b863f06791c4e17c810b21d51b6613381cd050a1f9c6c583ab0db21c4c38d81ef042e0bac18383509b17099c048442f9c4210bc2188e329b0b08ec2c94d5980e201b46c948d391a6054417c45798aee15e26a1c179019e024a469c8d305f130ae31d84e691a701ac038806d05f7053461f42f9883e030405782f909720bea19dc59f050a036c7ea84110022005485242fb91a63614038806b05f6321c649842d192d0bee62f8c8f0842328217ccd8511a601c403582f91ab231b217ccd8511a60cec038806b18560be461382fb0a7e388c2bcc5790cf90be64698d8518560be2612c285184930ae01280190aee14dc29c812b1855317e213910a85f3234c6c282f9203130ae0358d43185530961458c5e85f30be4035842318490be6035859705f241ac6174c2585f630926c2cd850862362c038806d21f5446e13380949c471abc2bd4e219c4210cc7114d8580e2234c6c5806d1b0942d618387e29b1710ac21288d300da352e0a78d8a91a70cec20f806d005200646a590b507fe1394469842b222b053c69248d380d6107c014801907fe139427080c1015e01bc0368c151836234c61784ef1856167c25c84fd0af224cc33e90b30b020db43318593040a0d42881c78109b142d620f90b509ca443285ac07100d601b4797cc271b1f053c68f4d4b883e00a400c8d4b07fd361e3c3873b05e5352e035807109ca440c6104c8b9d4e229a3b0c1d30fc915c6145876086770cec6a5806b1b0e15c42b985770af2445463945719b0e352c0358d8f1916328c6a5833b1b0e363c20f85710aea42d4210806b0052006488a8f2f18d542d619d85750ae2352c6c3806b004a006485a8c70a233059417083649917107c03580290032109c2118f2f1915363e6c38d4b083e01c403580290032324c6c7842d1e5e321a314c6290b4d42f633090bc9b1f361c0358071192d361e19d807100da361c21784251b1e01c40368573222f053c6c84d879a96361c19d5115804a006485a5113a0ce19f2886c02900320ffa6c3c41f00520064797807100da361c2148d85829e36126c3d10d029e361a886c573029e36226accc75084631aa6a6c7d70e6a3a9a6a5cd5900e235346a5807100d6309c2198d4e9a9b44346ac80711a9a030405e8d4f0ae60d2c4b185c312b642e42b34d59883e03040579113085210ac6ac8d5b0ae612e2889c06b185a01ac88a806b0ce6444a88ac5732227234c615511183ae0754360510f8d8a19a2339c41f0ce544362b5833a85f7009400c82faa217108c64551098b02164a835c025003241aa38bc07f0e2d441e3b68718a20b1fcc34145bf8e6a0bca2ddc5bf0c6a16ea881cd37085634fa880c14f1aed43e60088410999b05e40b98ccca1cf1b1474150df8d4619f2868c6450d0543360e690a486770d2c19d50b98cbe433285ac67d05f70bec835c37302513afe1e684509d331cd41764c179d3230140ba8c169d3305e40b98c089d0f1ac483d48d380e201ac6178427184d1e3e1a390e086971e3c0a7878f21f2439c1a584a100e201ac85a90d102a213fc22590b907ca435432b84bd20d613623e4c015000e3afa3c7d0f9017a439c1a584a1018201c4036806b21be3114469856721a2435474384ff089642e41f284bd220201b40358c4700e230fc0378c350b3e02f40608c450ace0c1c32b8e9909ea16f42df878f0afa1a5c3e483091879437e87390b50276435285ad0f921ce009400c90d121be13fc85a812f21fb) (ReplayFast.packedGroup 6 0x189a8e6c4050b4f19b43ee87ab0b4d472e16786550d8147261648626a2c715fc2f79162a38f17a45174f239e46189a793cf270c4d47164c285e9139d470e31e8e7ea3830b848dfc663067146f62be91bb83da164a8b6c4bd22da3a9a8dcc63d0b2146de1b98ff8a32b46547264f07859e3c1a8d9c2c9019146a6354919ea34741448544e21858e38827aac2c91ea9467e32e83470ce9467632c8698933712842f6861e88e7266c239919d14aa17ac5c8519d933611cc8cdc5e90bce290a89bc0570149266e4cd913d08e644dc5c78473133644f489b85e9231f179c4c3518b859e0bb28b7c63920ed44f629a8373227944de2399137116a45cc22f848d093245043dd8a72a10f0f84843513788e644dc8b9845f091a12648a087bb22bb179c2f48a4ca2831aa430f513fa21216ec1178622a26f11cc7f0c5e90bce282a721c675180708d43104b199632450489b837302ca04bc0c54bf98bce276a4cdc4731632266a5dac36d05c20e341b24b8f93262d662f589d894e729cc2f58bb489471aa42514b19806200cc89f499ba28245cc22f81e903bd22d650a85eb154d20c602b809e8fe30dc438347bb822e1dce315916e88e70dc42398707857e466a23ac0e5013d11ce23982bf0d4609548d8845f005200cc1f18b591fd911ce12a847308e9187622f84a3891a126430f447384aa128c23991b3049a467433b86b1235e456c30e8b3b13ca06fc5e1461d8c3a179c5c9461d8bce11345ca8b8f11f245845ac87b716b61f6476244a38d5211d63dd91a904d6164c1f1908108be123430f4473a3660954129919d0e0e1fc42398a0108ea40143dd851f0946266c5ab44a397f2300c58c88b488eb46cc5fc86b1231d11ce38387f104aa094c8ce8473200a1eec28f84751336280c32289c30cda1f843a891a905560ebc1c08383214226ca23ac2bf2362117c1f183d50b2a07b408b862b232111ce38387f1236609548ce8371089a19dc35891af22b611cc4e18831140627644fb89fd0c8a19b43eb87e10e6a1dcc3c0875116b2273c23a85c309460aac30e86191c86390434083ae96b3022c83885910b2e0f8c56ec20d006d11d64fb89cf07ce128c23a84d5011a18c413f81ed05d911ce33b86b123662b745ac826b0b2618ec239852896b346cc56e8fe108e7055408b915d16b21914239515da2ba191408b84738cda1f5c381878102f611cc26e515d837e2fea7f0c52907c2117c246918a95bb468c59647f1a36609548ce8acd13461fc43dd81bf1522266e16191a88fe346cc56689a30d62457239bcecd04fd1c1e8d9919d13361c1c802851f0bce1cda3ddd15b221200cc13591b108bd1cde12a82532372093422691b704d6442439b8fe113b51cde39b87b3965e06fc5d547378f76045c1268647233e17bc8b087b70f661cdc3f88ea70d0a0e048508add037e2bda8cfcbad037e2cc2383c5e704aa19dc8d7915b0d6246cc126919d089a467c15f8706a33f276c5dc8bb1022e45843db87831d7a2e6a8adc5810b26164410683d503be117a383c7071fc327747f089d68e0f1c1c3ddcba7037e2caa383c11706e2191c8dd85ef22c21edc3dd87b30e6e1c1c3f886850702467c0aa8ff3011a456c13f51bb822e19b43eb87811d7a2e724cdc5e713361ac48dcc2c3236f46c48dad17308bd266e8d98aa5233a266c0df8a88a3671abc2989004a363123424c8624a35f133c0b68528a35b18e473e51ab891a117a8d4c6270c42123437351a7873e198434e51a5857e189a8d1c1bf175146861ed849508bd467e294863f213946761b8853502ca14a489d84cf07c2095422f81df013606228cdc20304ed455e1ea91569f1f05bc7c751999cea0d8c0d3816ea32f0b544755195859e3b028c9cfd50819222608b8888a32316fc336518f837e2d5a8a2c08b006e04a48a2518d818a0ea28c5c4990c4546261f18590a30f00841ea9182a30b0d0c199518389ce03e409451818d42452a8bfc2d511e522ee16a88ba91e30b544784937926e151c4bd4e739ce62b5a8bec1151e3145ee15f827ea2f319441c18684a2ef00cc010812ea2eb1abc30f45c18cbe17028b9c3e307aa16420f4c1e903b6164a58cc3810706428458c5171834a03fc0b74e9b8afe3a6a8b7c66d224f1f5c39a8781224d45b682784d6a2d707b41f28594a2d30af48a84bbb8a86151c5dd45bf8b7e1f5a8b3c6591f553a7625f8fd71d3a13528b2c7870ea20eba5ecc54b17b1353625e8d4ca2c710142d351618afe17bc2ea515f83b61652765c1171d7935363248eca97c3353472648b5940222d45f0515d837e2a428adc1ed05e545662cf8e60a2af080c2ca4fe18c8a17bc2bf8fe10ba921ae16a886aa2ab080c2cb51538406164a8a8c20304fd453e1518622a29b0b5440948e385aa238a8a5c6590d39452607c8130a24f3acc26b4edd83363b7277dc19b1df530ce24c8c329f9b06847e64fc789123f1a88fc63d224d446e324911ea1ff128487f4e65810a3992846c0432235317e2158c5e9ef706748464f4781a63dea28cc4c10a311f4e3578f46849f0a3412747d181ba1f4a3e7c0db0fa11f1e24087ce851f0a3c3e347c580d21f12898c533226134ae23c8d2a980f06a46034d438082350a417c6b1105d426e07f909aa28f0e0c7554f3f835e3cfa73ec36d1cf944a616d9128a08b0dec82248578bd6)) (q (ReplayFast.packedGroup 6 0x19445168a4b123e451a5d9ca6917662c6249bc93706952ece11491a914ea475452a8bb3144e12fc2a182cf0ca2451c3f687350f9646f48c5502586d240941b2522b8c9a2dba90cc3fb0b29468e08a91a2a42f18fc2678b25003e485a8f5c3731f66059490c82290c8246e41749071030e409c2ca5033873e40ca8b7d16f0b9d3a5e1c98e96963311a411481650a6a0dcc173c2e7163247ac31f852d22e648a624b845ea3d70da41b282a123d5489e1f38e8285cf48642c885cf07f60fcc31f82e705d2077c22f852c9633059429a8b190a5548962f68698a387173c8e182e705d241c2911c60b095a187a910c793207d45ae29f869c88d322d4234922114e64754513864b22d548861148a54944f48842f585e7144d45ae25f82cf0cda1f5c39a87810f960bb488e857d22d5488657c921f8bd2287a52ad21f0bd6179c52a521f972217a452148b59fc222d2234c46914e512ce25f84b2a3d7457c12e906b803e00d41ff446986e611a474a815d073e1a8c8d3908f1cff182c2b044699cfe11a27eed06b23a939fe17083730b9e05547ee8a748b9f486473f859288d308a4170837314ea487452885430c8a19b43ea87df0fb239443d291eb0d0615bc2e7846917211c862c087209fbb191453491d51fba40fa8ead1d50bce17a4523503f897e40fa90ecb8d0bce2f0a90dc2070b2d475e2c3858523f52fc68eb8bf086230b3c3258310a43318f42c38b24a42f04bc4365215810e008c8ff5213806213448dc5211a3ee0d8a907c547215538f671e91faa41b021c0168b24a41719143258647162d08a61b9853b1ff208a2904c49723b108a611483f70a11481e2309205892e12642395203840a0c12114c3730a76437c114515b89823a42114c53b06e6456c11451b78a7646da55ccab9159215045604ab98a8e150c55c5201954a179c5664e3d817e0972436c373030d08a62af82290a760dcc83a85910b2e18ec31e85870b0a139c73f8463023a048c0928087006e077c05f887d112a21b44458883110e18542a185ef089e38f2739cf171ce547fe1b28367011247da8fec08701120d9a8fdc37323ee00dc0b08b2484530dcc29d90df045147e605a8560a3ef0b9c17480368317021c042818a9d2f0d9c1b280890c723a5a8d6d1ad23dd47d614b825c9d2f1a9c1c98e9706ce0a8c34d51f386c63a4c32051ef8d4e0e4c34e42298a760dcc114915b898e207c89881650a5a125c8ad8566a3b30f5422f51b985ce161c3204229845229d653a85e70bd2293a53aca750bd62eda8aec2310ce908a6534853b06e646e41fa83f707fa457429d83730c8a47bc2f385e91096291c2a18e87145a19b43ea8e5123b2451c5258229143d47be29d8e87038a2eca8dcd1b90a760dcc8aecff914e7457453951b9a37229a28edc663044e16042dc51b98a760dcc8ed85e70bd246e452351dba372475653185eb174146e62a186450cda1f5c3ea87350f26394434383811d6e144c0aa91b906c93ade25d86311d6d474e2a38b40a1934324342507f871a0b8483f51c38b22470c2cb4a6994d217a42f38a4884530b8488485810cc639fc32080871c9608a48cec5bd0b72461e24e8414a2b7030c0d78e96a28b042c782513987ee41d275bceb709cd3a6616786851d321fb2819c65d05c20dcc1b1836503c205740b0907e9d2b0b841cf836497f30b841cf8362963314d458c913c97b7043c1794b8f87aa118a594c78d0f2911ce350919c849b47542398533049a131c8d79131228923c682b8a26894717b4310424d88e614cc743824d08e644c429991af0a66022c25183d507ee0ff422f88f1006e02d489c8b8f06e22ca25c7ca69171e2ece59685eb14652e3e0df8b8e94d32ea42f58a688947022c8b9845f0182128c8f78596974f185431144a3965600da126c4a323a60932251c4730a6644c412684c70a52461c251845e9663152c2a18bda9657161c2c84b2586d20d94150825c849b09348ea49b98c7a0d8a126c4730a663a1c126417b859e043c74a817a849b11cc2638533235e44c4126914517f226e40df85e7165d26e62f38baa926b161c0fb85928b7f19b40f685be849b2c942398533226246bc22685e70bd226e44c38371200a456c35189d71766277433685ef0fae1f543da8e5122c240cc8bc824d070224d44d54b2983f6095413e4b2588e6131c2999131235e45142f385e9174e2ca4516900522b61a8c5d98b310cda2cac3ea8e5123b2151c5924ba78bd2179c23984c70a6644c48d79145174e06fc5244ba78bce11cc29991af089a0dc4802915b0d462ecc0df8bad174e19b42f785e70fae1f543da8e5122c245e4819824d23b62bda5d9c6450c8e2eca8add10903f6456a8f8c58703f6164a8a2d1f108be00d40148021228947c62468e22a3df14cc26391ed80be016c27351eb8a861e543f7851520033b0c0aa9000a3d30b8432e8640a2bf457c12e51e787520d8a8f2c2e106d5478e31c836aa3c3045426b515f8b0e457a4cdc683133615ba8efc5e71551477615f87d2a3b70e0449a51d98bde1934341474f859e1f2c3a751d78bd229923b9c1150ee511ce23991d5a2e6118a8e9c4a308c1414612e83629f1f05bc7c78366928f17b431147b1a0a213723b2c7b10ec90d161708947071a19741a281e1066947462a386828b4f10142e185a6944317a451051cf8476) (ReplayFast.packedGroup 6 0x8ec93b5247810e02140c152158c6e18e40844f8d8572180c3114ba786e6021c04480b701723e3490a4847926a211c1bf8203057e1c1c88485970b2609fc044863d0c6a16142c18059013248847dc8ba7004a491a941c663044e4672940c0e1014149fe2c283f50b2149f62cb85930b0a0ffa7e7c0cd1f9d49ee0a8814d187149e61fe921a95af49bc56b5277866608bc2c9863d0c6a0cda93ac5b10c81136e25f84daa4e71cd417988b49fbb1f5c7ee8a54a4db44242c0822711c22bd61038f7691c3198c2de484786e63fec01485830b22164c10381f715ea0fd47d99247108e0b542f588e095eb3fec2854a23944617ac57a4bd587fa2f52923c53b248e00da5dfc05d025d2cc65988bbf17d144ee2c38592a21700dc0b091fea1d3442c89d45138a86144a68ec37d031a062408d926c984334748748c2095af28cc2f38a2c953f2b5c2e18a9ea4e317f42f0526f8bd617a4596526d810e00da935c08701120da2934ca670c4549560459254a4cf12f45b552658aca301c931c1af06c9455e73685ba82c7058c8ab52618ace14aa92fc297053a1782259c0b1096549765338620a4b7299c91c52598702395a92bc05f0b213d1e0228f46a4ab0f5401b51b187aa46c422e4e29890638a2929c3e108b93f0e19c8fc3066940ce0589032a4a30aa430a4ba783be00dc25c80bf174d493e29a84cf02c647ac926d2290a5947ae29a91eb0a52117c0b181de82bf057c294524b8c7242cc8fb52498a76059426385670a51491e08e816110d948e631392390c4149165c385e716c5490e33192370c81490608186409c8338d487a8e40a47f109c2198c6ca47b164c31e85850b0e0c1408d8036a4770b7416f803697ab0df41fa8bd4a46f0b8c91b4a67816602d430a4a5f94da299c2a08a5ea473124c25c523785ca00da91ac491097148ce62384ef192d35d66ba84ef1bd91e5e32287968d9319143644bd5824a41ca5dfc54717a92eee5dd8bbea0e741cc18282dd006d48c64b489550a8224f2917c4c10a963aea910c53920312efe5de854b177d485e3328640a42714d40af852c81fb03ec07e8640a41b196c2de520385ca0cd28f5c5350a4d475e0e98efaa2af133c294513b8c8e2f7a7f8c37f0b06095c2f08ff122ae059429a913b06ce0aa434b81af1f193fc67f8915784ae160c2f285e10932455c22e4f89871e3e22423c2d5108d474e0b2852ca39f02cc05883a8a3870f4c20c516f8492014412146878c9e1a1a747c54b1d1d451e1a48ed6a25f0a6c1d45129873e1d0a2acd0530e8615641d08fd88ab3414c30287430ab2188c1d091b2a1db12fc25e8b409d1f13047474f118c9e3c4434150ab8a7e41e281fc76d0eed25ee260897aa06702d42b450018742183434d4fff8d4a14e47ff86989fe314d47434fe18d620aec1e24fdb81420622343c7891ca213042a584f50d0e04d48764f2182ca0d92788cf1109e9144e3eb87d50f26394480085129e3f192473e81551e3d3c260aa82e69ddf0d0c3588f089d3b3c742524e9b8d46181482986211f0e187a72ac7530da91d3e325874e9c7b0b2425a862292f7195c4bd4bb7a09e136a4bdc13b12f52e4677782ee92f725ec28945198a96146478a914693371a848a5899b0ac12ca6167811505dd2c662a191d293371a84750849f229525ee59484f492bf125c2b049498c4e24de11e844a92430f7420e490f8b9e19d247cc23d0b251e8608a87b08b9f16442c98443239d00a61b980290a6a173c3d047ef816a159a2e7c02902ca0dcc16d85ce8f433fe458c47979caa19b2173c6491e3d00a601482e7116912ce06284b880530dcc01490df05b6173c0bf920288d31604897433b8d4e158434f42299652391a014ca690f2e199c234833b045200a44cd892112921fbc4bd402984520dcc3cb866708d20b6c3c1920d0676266c2e780270052055471e9129070247543d0890f1252113c2598e9d0f2a0f947ed90750c8e25ca3d0c5430fde3b0c47c87ed089e1e4c28a479786760b9c5c88797159a257c4cd4797972229cc8ea833b04520b9c1b986a9126e266c56d8ab3111a2afc8e1815524421e843f68796972329cc1738fe106e60b6c5c8499b86e60b6c906878323ae470c2c8899b0b252ece24b846097230d347f8499b82c23c823f7c5430c8a3f6c3ca87ef207e3b0c0aa83811ec5247e0aa84b28f0704841078304867708a428142e784520dcc175833b02ca14d4173433b85d62c6419d912d0f0608a41758b19067643dc534891f0bd629d48ea8a55144e296c2a190aa923f179c3c147b9888e091a3cbc64f0a8e266a3c1c22905d62c6419d8a69225a43dc1b9879722de05543c1479786e645bc043815502c21ee483a91090f2e196c02f83f32166484c01b47b9a1ee29d48ea8a55144e17a481f84bf0ca20b3c74d8a4a8f2f196c83a9109176641923c1cbb717422e4457c903f097e0b3c32887950f721e0c2be879686772c64114891f0cb240cc29a8503242e404419d91eaa42f059429a8373242d48b626085411d2140ce58c891f045240cc8ea8a55144e41561679054923f2c641b9891f23f714d47fc51bda0e2164248fcb1904520dcc354891f0cb642cc83a91090cea017c5d983f31f66484c8fd4bb380be16041ff83d3046216f248fcb19176629a411491a914ea475452a8a270bce17a42a184bf059e)))) (q (q (q (ReplayFast.packedGroup 6 0x19b43ea873d0f1213dc46782cf062a1d3e2d1874e919f190c330866d0fae1e0445588878d4e198431b836d2022202c33e85331d96228a274c0270a8216fc33384e9110e1314282488780e201b4353863505aa35e42e788e8898b1a9c262430b804e21e446786a70616150443e8887097a1314439488790f2233c2df886b0d4e190c33687d70faa24bc443863500de01b42e78d66910f1e2432184f70cc2218432f888700da16942d1859f1ad124be330813b10c10c2e467866110c216fc43c807100de01b4185892f027635aa4a0c4bd09e524be2df88cf0616198443088790c8619b43ea873d125e18c42758314925f190c2df8879119e1984430866d0faa1e24748430b8cc2218432f888710f2190c036892f0b4a168c2cf86690fae1f546b484eb06161b02497c66110c2197c443807100de01b4497869102760c5a497c07100da23ae09d8d90919f009c43c80c1017a01c40368567112a151c4678d9102763bac1a18860919f009c43c88950a8e16fc467802710f222542a3806f00da030405e85671c89233e038806f115e221c2dd85ed0d9122be2d29158910701b41868d7a8b7f16fc414c505004a0064338812f21d51c0629a87008fff009c91885470a8624aa35cc2d50d6d16fe01382d50b7e0d2c32c84ff0d6f23942a388f68c33101c2048eda8b7f1ac42a6d0f3004e06ec41a44c58a6641ea1c3c97f0a8e24e2184c8a70a8e22e20e8c6b10586189a013c92f004e0744013861912c61924037806d00d60c241a1833f05aa233c44188eb1c9e1f5c3f087810ea20e1c31e8635067a0e041d782ab029a16fc122430986120b5c037806d06660e0403582490556233c8cb9165070d0c26037806d0c7a18d419c42d780de01ac163824885a70e348c241d1827622ba013c61912c61924038806f0cda1f54728802712b616ec2f681d1115e23841c082d283a301bc038802712b616ec2f6861912c6192433687d51ca20b540e8806d00d642cc184865f1af230ec4b4879721a2153414880d50d6d009e30c850512c6192433687d50f121f5c3c0802705aa23ac0e8807100da16742cf8d9509ee13e41c384bb098214fc84082d68613186428289630c9219b43ea87891ca21f5c39a80c1017a01c403785bb0bda42cc32f89690ace45e474788cf12820d24898888320ae20a216bc9410a66149a169d0b90d0a25a2013c61912c6192433487d50f120744036806b0a0a0b4c013895b042635642d284071b0613143188309059e0b5c27a8e57110614fc4b491ef119e311c16a87ff00da018406a86b9007606e441481251a491316013895b1ab2101c0e885a305a6084c30c89630c9219a43eb87350f9613146ce80d505aa1ffc03680611cc21ae401d82f111063ace1028d649cc300f481c8fc49b3b01b40358c469b07009c4ad8d5903a216942d182d3060e18644b186490cd21f5c03686651ad3367434986911b06366c18484e90f95009e30c802712c50b4e30c896305a6009c4ad42d3915e186428289630c9219a43eb81d105a635642d185a51ad21f2c30c896300de01b4166833d070242f43cb89689ad301b46be861912c613044a085330c9219a43eb873505aa23ac19f888307ee3ada169c8af0c32258c32486690faa1e243eb873503a201c4036806b0cc225a46b4833f11060b4c61f84f702a23aca169c8af0c32258c0e8866112d235a41a188cf018202f42b385050b4a39842a5894122620b4a6b4c07100de01b46bc83330b4a49620e8c06d00d601bc61a861912c619242848505083e07446b3491b8a6619f20e8c15100de01b40388d6b00d630d468c84e51ad20f2401f81d111060d2409288cf05a706e441441d180da01ac0378c350c32258c3ff8061123622bc1a188cf23223c140e081d105a61ae635c807492370b3c82083148c3301bc0368025003218648cb90c309fe246c952834d110604bc08a8d18a54b430c037806d0c32359a861c78f218622ba30cc619235222ba30cd0c3254a220c1a6806f00d60924038806d1afa35e42cf895b0cb64a7c30c8674a54b0bac95282d509fe23aa952c883004a006448d812f022a01c40368d251a3e167c906895aa54701c403584ef029e309a950c6a3211d3b3e2ff90129aeb1ac41618620870f24bc2c883e507ee3a0c48d40278ffe02fc038806f00da01ac03080270b7642e42f685fd12d2398472b8381034623844578383070e233c1b690b30c720d8c497825d0a9a48cc12f82c31d9e35d2470c07100de01b433188e10c7a0cf27f2c3711fc948362c0807100de483294fc07100de16ea615cc2b0b2926e67f482571371079e15181e7214145a60e686bd1f29451e1bb91689c5314fc71450018d4640021bac375228d474e29a91d28f070df43c14e65835e3992339c3710ce54236068908ca2971a848a541638a6a058a36cc0cd0db14136041904c878706541e144698cb611a2770c5a51dc20be294ecffb00514a3e3528531251d4a6e02e8e8102550b061c983c105823a5a8a5c6590d320aa48a55299809e01e294bce9b0e854a562c8893520e14a4e02e83fea523043c7824ffd8c163ff21ccc399072e0322947c5550af53c9e793861ea0bb160482e528d8a863aaa910c05900ba060a423c8471e730df472d82050b2618f49108f3906094a2e043808b0a594a2619b823106794a1e18f8640a50b) (ReplayFast.packedGroup 6 0xe14353854d06160b3c0e3867f0a0a0e14353813b0a12195c1698027018202f472790430fae1f541c087350e7a1e2434e83150a7e15841488e9109f214cc2618eb708860b54036806b036a070c78281511886311c23d859f23250e1609d830705aa009c037806d00d60d4487587471876359c27282cf038a06d40e18d7711b600fc821829107163db43a2430b804e0c2c86e90bd038d0c2e185853f069602f40608561038e009c353838510c222dc72787d70f0242a40dd88a3101614cc7464385868642b2185c1c705a647bc0e38027038a42f444b4309a17a0d420ebc6a30d39071e169802700de01b40eb85a31c9e1f5472881c7112a3c341c0830921762182184c1c7004e030405e856703ae168c44a8e4f0faa394425d87ca838f075c2d182d3038e0e1418480270cce030405e85670616151c26286c906a217b4805430b91720d0c1854309804e0c241a185a106151ade1c088e08b43151c36485ed253e435a184c309117222cc36485ed253d131672787d51ca21924038806f00da151c78686c9070217b419e82cd1c6e13121c2c2d303ae168c0e384bb07091316038806f00da37246b785a109d61b0225dc1d7004e168c2a386c90bda0c1c333900b06a10e160eb85a3004e393c3ea87890c92199c06080bd0ace04ec2828385098a1ffc8ad8954870b12ec26387ff09e9071e0138e4f0faa394433380c1017a159c03681c70f96141409d8d7b0ffe131c26241c7838e009c06080bd0ace01bc012838520fe22e21c2ce4f0faa3944038806f00da151c78686c91bfa36ec1c085ed115e0ccc2dd88b2838f009c72787d50c92030405e856700e201bc03680610d6e1f7c18487f91172225c36487e91af637f46dd81c7052a12241c284eb115e444438f47df8c921f7a3e5c06f0a8e209478646b780de01b486c45a383ae0b4c43c85a30216435449e80bd00de009475887d70e6a41fc64545a383ae030405e85671a460b5447286670ffe1414263853309d10e1e012801909fe04ba0ebc1d712720b4c01390d320ca009c0eb8939069e434a0ebc02703ae223c44a85470695075e0eb82d3004e01c4037806d0f96195c167813b05aa0e1c1a585470d6e13fc49484bd022a42a468f8d190efe1b042be85a30b7a25ca1c3c1d7018202f42b38387004d1f2e0eb80c1017a159c01387cb070f0e1c69147cb804e0d2c87e830883af009c0128019025e075c1c384ff0d71075e0128019025e139409480c1017a159c1698027069625fc284841f03ae22dc05e806f004a41fc0e288da83af193c447807100de01b4167813b1ade36446c483c92262253c2608e8f1e221e2c2448ee103ae1f2a414c64f0e823c32412c8831b7515be31c863702ca40441b98fde85a70b4c2b787a5004e236c1a5865911be20562a388c68adf0b4c3d288c705a61e94432856f004e199c321854711be198444b83510fbf0b3c8a290ea8f4b071401346fd83da09122b7c02705a615bc86945bf918e0e0c453456f85a615bc33f80bd0cce0304036806b0ace16fc1a883888b7f15bc1e7830705a6190c01381bb0fd21b2414a80c10cfe02f40e2880f0dfa4924465456f85a6009c2b78661061515be2df82d3004e0c2c169856e8d2b042c862456f8cce0d4431c8025003243ac094856f0d2a05943a7c37306c91d1e0e288648b7f0b4c05e80270cce03042b0830b0cc20d442b7c06d00d60e266bd814f18e50c2e0e288de85a7009c2df82d306161d3c1c4893d12aa130472782e70faa05543c48e91176a22e21c4c8290e9e0c2c16980270b7e199c1d5864300c220543fe866d0fd21b243ef85ed052a1e942b781b5038611fc0558747104a0c1c1c4482580e201bc2dd8664902b01c403786c90bda16ec0dd87e90d920a5433383ab0c86199418386fd201a209237ece4f03761f543c484c105ce13d409b86fc8e9f0f4441443cf8cce1412185c2d30b7e009c18586910c8619b43ef87a50ade1284710430b8d4e0b4c18585bf0c8618e401380bd004a46b40aa83cf02de1d3c83d853b122e3c7c489474f8cda1f5c3c087931d5a42a449543cfa35a1984169830b004e16fc3218637110e4044299851f0cda1f5c3ef87350f021e942b783cf0e9e229c49788208e9f0064057809f1d7a3a0c08b881508de119c68643cf8376206a169c30b004e16fc1e7874f05a524be08b8ea6910f1a9c83d47638a6a3a323a7c6610a7e190c33687d70f021d3c3b188cf0276221a467c8a70a8a20823b1c639017a00940b78e7c8e9f19843538379217e1d3c453854111551d3e353864306f242fc09d892b22fa43cc48944e987ee139a169c02709d21ffc29f830b0b7e190c31b901110420b4c1848545859e4a42169c06f00da0b4a274c5bf004e393c3eb87810a8e1ffc29f830b0c6e404441d810f1d7a24a41e8c5331d0d0f3e29f80270c6e0f3c3ff83d10a8e13160dd901110750f461e787ff0a7e18dc8088027037620821e7c30b0b7e0f4433088a7059e197c49986a70cfe0eac321866d20861f5439e8315042a0f3c3a784c4879f068c16a84c5090e0f3c20587630e8e0e2a262c2d511ca18d4038806d0b9e35e21e8c6610cbe0c2c01385bf0c8615042a284e9116625141678e4f20861f5439e831507a212f4262891c87a30a443c482d509ee444436083d11f7513a601385410b7e14fc185864309d2)) (q (ReplayFast.packedGroup 6 0x1f4a755c6390c7a16da748c0390b96287c746c74b0da510be215842e9d1315e43134ccd817602dc40f84fd0ac132662cf8c9893eb33344fa4d178b02196c2de915d221123f6122910904592286042808920b121c631c91249033006c0158129016e052c0428087114223f440c88710276345a731c08b010e18dc72290629cc3159c722c5310a5938fe0448087073e479271bc08b01121792717c0bb016e159a13cc2bf04f138b6044808706da0d9a4b6c089010e0dbc4b64e218f8a37ce7a98f7a9a4f197c2c48d269be319e48d24dcf806e05b48ff4dcd8b0600cc12b82e91fd23dfc73a849902da11726e4c08901163dfa13ec25706e219cc13e80e3013d27ee1bd81ff04ed1afe13686be83ab07340ea82ec93cf192c77b918a857b0af44fd49a593ce04544d24dc78c1a18826cec4b52391362615c82230491360e25a8626976b17fc3509141176a18826bccdbd1afa0c346f94d77813209fa6b4c37f1f7935661d381449a4f183c2db44698d4211a42394c8b86a2090a639c49f092e3f2261dc1a924c5307e32f860f0b7107262b681c8976b11cc7c38ea0972301349404b5380ae3cda527c58924e1293629d84e694930cfc7d24a478bfa3f22521cdf10b3e36c2516c59f1099287e06680749417123c20d4313862618c427b49f993f2373471685a51c7d27e64fc8dc70b36373a4fcc59f0b3a38ba4faccb702ea349a4eac1c90e161cb24e2c58324be3d624e0c497212126fe21b8f9c930f12348ec497f8d6614dc83d4973835a052225dc4bb24f6307a4b4c05f07ea00da4b1c08100fe332a157c1cf04c20aba4adc0e70c4d253e0a68cb0928b014c73149178eb61b7a467c9f5038a2702465c04f025d21b60a481470162007403c484f892a0f6c20e484d9faa1034425c011109300543f247a3838a06ec4dd44f389e62d4c0dd89c489e707140dc89fa87db17a42fb42ff910e14b429492090b290b4624585fa838706ac0a4413783862934522864905fe282c09b8a370b86292c83a8581221207b47838a1f250649fc936413783862934522864905fe282c4268849083e1e8c4258a2d1c9e1f5c3ea87810f12213c4368a490d5e12c40dc898720f214fc27d8a43097a045427a84f309b23c1409b83c900960fb41688e8890db212c465484f8386293452282ff141619248c8810b022a043c52189870a76139c27d84c7149221b47848a4690971e8c425884f058e1ac42c8900b0c4e18ec31e8635095a12d41b68f8923e5225e15386c68f47070c52683f714860f9452286c58d8a3a0a32bc479094d070e522889705fe282c4678a43097a0d1c50f811502760b3c32b87a305de293c39986590d421cf43c48313038613d2467c8cf09fa29223d1c2cf069e28b409d8b910f45233e44b834f11970714516489785fe282c8578a4f0d5219d431a865d143e29141678897148613f4524813b105216441c184e11d0e28b244bc6a90cea291432d8a4b0cba287c321863505fe282c25e88971492140451b813b022a101427b85910f160f9488148978d5219d452282ff1416197450f90af241e293a17fc897149a0d3410288cb05fe19e47d38592919718f42c94897912e287c82e8a4b0b8628dc72d83e507ee290c52290e71c9922ce2589174914f0dbc1824897912e293432e88a6912f0b6419f905d112e292a453c3411d69225e425884f0c8e170c51b82051fce0bfc18185930b2e24d433d810b20e20fdc07c8a43110e3c6452348878c7614a429683e32451220e24b845c877b16242dc42bd937e1ffc4df82bd0faa39443eb87350cfe27e432283bc90fb116c29343bd8d620b1c412862103da08142f6899f0d0a0bb41c083bc904b0b1c35891090c4e18842c985970926160c30a8a67054e0914029844500f10af615e898f0bd627521dec36d059e0ef41a189b08fff0b1c1b6834f0d5a0f1215ec2bd06ee19fc10182770ffe27e478b85930b02160c4fa85c3139a402c3588627095a1b9a3ffd12b069e43dc72482428ff30ddc16186b107811f7e02f92548f97439c758474780da47fc07f80368e8b16942ce8dfe81af0a1406b47418ca21d04755425984b2094c014471f81be129a380c17d02dd1bf60318f3a8b47119c60445a181d201ac0d78f568a9b12041e6840a89d310dc7be44c581e606440ac44c383423dca25dc151029e346a1c3c5830bc10e162ff8620861717fc2f043098a663a2a169c6a721e506d60da802721a60b4c1c390ea85a706d4185893910f2071c16980c1017a01bc03683090d4e0e1c25d869d0ac2130c19e88e1059a24cc3238f052522045441089130a6a0e12261c0bd0182071c18486a705a606d4185893909761a742b08879114e192c3b188ce897724e443c806f00d60ed41ca88a70717192c37e8f06870f071c3538025003204a4879812e86130c2c18481c6870b0b54472806f00da0cf431f84e8861706d443c82d511ca071c1698027069613fc48990af0d4214fc34e81c50376231c410904b0762229c82a8701125506d618581c7036a0d2c29f838505a6009c8f78746870b04ec35082d3069614fc34e8381004e150432b82d5059e0c4c39f87350f0242a41c291ef219d0e161c384ff122e3a9c862907c836b141418581c70cfe0e140da8887004e030405e853309c6158443e85411a45070e1c0916a836b071c33f830b0a0a) (ReplayFast.packedGroup 6 0x41fc65b842b090e1bf283fc5b3087a282a832c063086611f42765063829e32946588231195200f411a8caf035632cc0d68cbd01aa15ac2b68cbb0f9e1cac3678075083e12ca7d3c28905653e967e98cb686370c6c6594f9da0b232fc7d28cab0526063c06a8f9d0ed53e960318073031e3f7c7d28765194a32cc0d28ca700fe03543d38cb10e4e3e9a82cc48908fe121465b8cbb20ab32e4821c43d1cd93e7620f842b086210cc65b8cb51f3a32ea81cc4ef081d3fbe09f8c049fbf04fc7e3c14f18093f166578fbb846a32c27d3c2351e5b3cb46574fa5980a0a54635ccb30ecb06ac2e4c14f1949036606c86fc8563127420e42378356052a10eccb5079231aa0cfc237056232ba09fc2391961004e3b285c8801b067c032830d001a1b94772871b00260872006c00d001e04fa7c5c08103a64292377c21d0dde422a7bec10124813dce65c884f196d3cd623e8f349edb10f465d4f57835e1a5c2ed8f539cc215a27a8c73119513cee03580e701913c460ca82870f4d3c36040828d0dc93c26142828b195e3d446564f0789261a5c2b98566887f0f6c21f4ed987b23fba75bc427197d3abe2068e318b3e32fa2d0c4870b4232f2712c0d900e937de1438cb28b8f171c2064df5995e37461208cb09a8f037c25442b1856232fa01ac2a30932176c30a845f08c21a8c01a851f200a097268ec321196131ae2cd8cb508463a8c2e3c7650b8d0c6e18d8cb098af019c37587e50ee2005422b45f586b619fc1a990990b9a18442fa8cc08ec302043b04c4d802a0be22d0c48108f632e465d808b0b41310e2ce81cb010201fc6568aef86be329a3dfc5cd0bed072e14280670fca3c4c77681cb03a61e7412f8cad0bee0d4c1af85cd06b62c923b5c59d07da2bba398c23f19610fb6001800f1db10ac614480df0e620ac42cd847b0ed61efc1f6476b8b36109c3d785c68e63166c213828901be11ec39587270e623bd43b5877d1d46103c7e385f909520f1c1e685470b9a32e49148cbc970b12248408cc0941b063c0a449d5875a06544ea49fb857e27ea4f1c6c7049526261b889e2930328344c481151301283608781111419057e29a815e96d344046354b67a05e351a58bcb171aa211b465d4b1788de119c65c41e583ca164a098c05502612c0e02e81308caf119c32b4aef85263d32573c65b077b17f41de49e39cea069c1b149a193c604544d04a8384ae09ea3e6c42b1d211af608a8111134d1ae631e85d91889144625f8eaf0a211936074929889d704645da857309d513c692f86030c4113ae24884b30acd046608c8f9883ab193c91541198d52187c3008f230c4e1ae46e48119035246ca08cc1d50d52187c30086271b920f9408c85fd0bda14fc5da84eb09fa34747838569035a06bc5da86a909e22da45be8b8516ea12fc88e86530efe1e2427a813b1ea62bba278c64d09e219d4610864302161a0c3f68781223a499c26c44f18c9a19c427886830fda1e0488e8b6b097a3c440a684d88c9b2d945b384c11e2204ec7a98ae689d72ed4275855e89e3193432890bb15d513ae354861f0c02189c5da84eb1d6e176c7848e31035e3c348f1867489d7138428141d58d52075431341198d52189c6fb811903ab039c029807882331aa430f85fd1f0237d46fb8c430f9a10ac213811909ca374208cc6a90c3e17f47c08df5176a389479d81af18861f34215842718fe189c6fb81a9189a347462b859f061a3d5c20184f109d603d403f83e500d217b429f91a9162e2c0c14886830fda3d8c39a87811506075426c81190d7a08727abcb091ea7197485d4f3b8d52187c3138dc90c023c8c35c91b298873894354861f0bfa3e046fa8f3b0856109c6214f3b9c4a1aa430f85fd1f0237d479d8429188d3896354861f1b92180479186b9176a06b471280c88f9b1ae4354861f0c4e17f47c08df51b923cec21487cd19060b247c247cd8d52187c2fe8f811bea3cec21486270f9a0c3462d823518e91f36354861f0bfa3e046fa8f3b085231d435c86a90c3e189c2fe8f811bea372479d84290326037423d82c9046a399c62d81a9189e0a4403f87cd080a1f8a79dc6b90d5237246508f3b1cce06b48654f3b8d524722712d0331e0e159a6fbc6a90c3e17f47c08df51bee317c78f8e25084a328278fc4290842323a6fbc6a90c4e187c2fe8f811bea09046fb8e07084237e26fbc423084e37da6fac6b90d52187c3008f230c4e37246fa91b29c6313f42b34df59bea38c464b81ad21f538c66fa86a90c4e09046ff4df58d52189c71880e700f209040298df5085a37ea718c6a90c4e38c46368f0d84763f9a783c6a90c4e1ae42ab8f069e1342047f64f078592399a75bc52d09be140a718c4330d52189c7f3823b1bf534761178fe6993f327c2158e308d731ae427e910d1f311ae65da834b0d72009a5dac6a9209217fc5da84730c3e14fc2b9834a8b6f1604302865f1d6e16da21bc4370b21062e092837d0a76062a450c08b0112021c1b3836b0cf618fc29644d7897e044426b402d805a0afc450494d8a723d9a480c9010bce253242bc08501123e2a016c90710ae04da011c81f00460214017802b003600b4095812f0a6a347277bc37912da3eca775c90d208a215a770c0bb016e022c04392609d970afc3104eb78d5e02ec01786050c3e12c420a4eb5921a179c4bc4ead858e))) (q (q (ReplayFast.packedGroup 6 0x67c655806700fe040c08080a901560b4423d8479196e32e47df884e85a300cc0808103014e03fc653819b00fe02a40cf8cab00ce06f4055802b004a00341688cbd0e5a32ec7ac8f2c85a311f42438cb71f7e3db484a41bd804a00ac00680cb01ba03242498cba814f03fc653819b0702067c6558101015203bc012802b0062003466084ab019603740648cbb091e12442468cb7197a32e42d286810a1e029c3e0876f05a21f1c2e6854d1959029e06e8cbb092232f42468cb90a1e029c37d879b02b206f42a744ab998212ac2d645d3909210422d6c0ff194e01fc054819b033e32ac03385b51e261e742e98cbd0b5a17ee2ce8cbe8b5b1a0405482d10b9a16b22e9c5b500663e8465b8973033e32ac2d280ff194e01fc054819b216916d624484851ee512ae660819f1956019c07f8033004a00ac00685990b6a197c2d685d308ee122c23f8489197a32ec65b856709563de22e9c5cd0b323304653819b00fe02a478980ab0f3a1bec2fd8681197a31cc0cd80ef001a3e442b445ad81fe329c0cd8381033e32ac0338101015200c42d645b58b32330407f8ca703360e040cf8cab00ce040c08080a9006219042c485ad8a9a32b40e985ad04a2174c65c8761006611dc22f45ad80fe02a407787231dc61bec371815b091212142868cb71cf632e22a6d09d04b9067e68e819e88ab166c65f419f82060404018822d033e32dc18dc5ad0b6a19020cfc103020200c41168f351982166407f8ca70152067c09f8c050636122407780dd197612342488cb9197a32fc1e6842b1be6103218dc13f063630120cfc103020200c41168f3519820094015800d01921154602819f01d232ea22ac02b004a003406480cb02060404018822d01fe329c054831b9e6a3304244859900fe32fc2158a0d0d7502a614080a90a9a33040188455063617f41164df7997603a47e3431b88aa3eec6578287063515362a684548b47009401580e91eb502a622a80a9198215361448fc4865732f40f3cf7b197102a622a828101de00c46fb8493093a127c24c8cbb196e32f465c80a9045a0c1c75b81e7194a13bc2618e710a99079e0188455050202a411680ff02060cc41958cb303ce168a3afc2e501fe0cac0f040a99bee127465b849919720f3424f8cbd092632ec22a80a901de00cc00e80250056166465f8427081a1d7c37b91f71ef63cd40838ca69bef00ac1408025001a032422a8033003a00c48fb8eaf1e6a08b430a82c9073e37dc6574f358b5649d2757c0330056009400e91f708aa0a040778031001a040c2678107194a11946538cb91d5e16642d98cb703c238847b78cbc83c342740f0836a9d5f08b430a839f2142479222ac281004a00ac018800d19560a141458caf195a3abc22a82c504b91156655828b195a0a44659835f1d5e0a4c660800d08aa3c2665e886d8d2e3d5c267856888ab32ac1458cad052633042ed8cb90b9a0a44659835f194e3abc012886d197602a4077850f1ef61bfc3b8845708aa0f347d2902e9d5f32ac1498cc1093232e424e8cb7079a127c65e802510da32ec1458cad052232cc05480ef06be329c7bd86f91dea3adc757486d8526330400684931e111d962eb845e8eaf065c79a47559e763f1a377c29309de169437745a3851a32b220bc28501b612740c98067088206942cc841712e23e041e383d3197232f465a9037205e1d546048cbe834b0a1406d81cd04321c6476a8757034a32f423e908901060f7e7368cb8834b12747369133082a32e465a83c70b4632fa0c7c29d1e0100360d2800d07be32ec2198cbe801b0f7c65d818f08fa32f40069065180900361ef8cbb031e11e465c800d196e103e2208e6c831f063c0d2cc05001a32dc06280b1088221b420a418f831e01fc65381a50b91063e1ef8cbb01ba103c7f78cab031e1d947a64c6b8efa1f42207c599001a32dc2078c050882003465b80c50162105c436c02100f1103e2cc800d196e063c0628c6b10da105c4b883d3197232d4041840e98d73fbc3b28caa90db16640068cb7031e10e465a803f0dfa020c831440f807e1bf2006c3df1976003465280dd034a329c03f818f1fde32ac03381ab19660a440d68cbd081e30142148f34881f3fbc655806707be32ec0068ca501ba11ec0d28ca700fe063c0d58cb305221b9438d8c6b081e0c1c4364c6b87be32ec0068ca5034a329c03f818f1fde32ac03380dd035632cc14881ad197a107c79a400d87be32ec23d8fef1956019c0c780dd001a13bc65e81af035232cc6538291061a01fc3728ef50e36053c602840f083e111c65f8f691969103e7f78cab01620144635400d87be32ec06e847b1fde32ac033818f001a32cc0d38ca700fe3e547ce86e51dea3adc2074f9d9fde32ac1428caf1ba3053c6e84f959fde38c4655400d87be32ec23d80dd1fde32ac1488e31001937466e88c0487bf0f7c60287311cba165a635cf9519510f7e65f80d520aa3fbc655818f07be32dc2cf842b109a1d961488c6a87bf3fbc6559055031e410c65c8083087a3e746608765196641fc652918700660f7c658507f85220c343f1859920611dae149876aa0ab419465e848720aa32da832c1ad0b9141562419054a0c7213c65c4fef9fde063c0a78f9d01aa32946608cb1035606940d68231046a32cc6538cbd197e32a4657828700fe00f483190651976) (ReplayFast.packedGroup 6 0x19fc2b4832a836f093c09c8cab044a0094015800d01960374064848f1975067e0828107063504e60cf80a7194a04e4019802b014e32940cf830d196602a41278599034a1074602843f060e003465881b7195e0ed43e18cbb01ba0ea40328761195a0d7c653807f0fca3d3478981cd083e1e7465485f50829072e1f68f4c836f093c0e5849d0152036c0d28599083a30143b08cad014e32940cf830d196600cc1af8ca7082a01fc0db41cb8152036c0d2824f0b321d8465680a7194a067c1868cb31982072c03f8aee887f0a6c1508caf195a036c3b0441d833e029c652841d027e003412781a5014e32940c9843f0b4632ec06e85991962090411f8caf195232fc8668c4300fe330465385af0b523a7a21fc599053608941508caf195632b406d8f8a883b32cc186813f827e32aa0d2c41d180a093c2cc80a7194a0074220894f00f2090411c823f01d241646578cab195232ec0d28cc0883b029c2e4440d814e3294012802b001a3e1c0758cb31e920c34655424f8066093c20e431d86be32b2168c0a91c9232b404086fc849f067c18380a7194a00cc01880c708ee126c247849d045a32f465d8cc11956068406e8419083e11041688c04833f029c6528065015200cc0cf8477093612542478cbd197232ec0d0808301ba1bac3be824f0832107c21c86571969093e0cf849b197a029c65284770342123c65d80dd01de02a424a8cb901063b9403286eb0efa3c4c3ce849d198202d400e8599082601e46028cbf086612a42a385f8833f00cc20a80a7194a11047e3419b8936125465e850f197103fe37c871b03a60c3410b40a7814e066c66082a3055203fc774419b814e066c65780ff05360a5c774419b833632dc0cf8cab014e031c01982250839066e0cf8cab049e301403180ff194e029c1528cb301b6066c03f80a909123c4c39783ad01b63e9a127c0a7033e32ac152829f195a32cc1d680db055e08cc654419f81b6066c07f8ca700fe067c65e848b049e30142fd80db219a3d42168c76b197d067e054800d033e11fc24484850b6a32ec65b8cb90b3213a421f8cb5180a32fc7e586cb1dbe0b4410d419f80ce036c0cd80ff194e01fc0548f130e5e067c3e78cb2849f066c07f8ca700fe02a405380c7006600341278cb70b4a1f8c168c3070291093e20e84150b3206de20f8f4c833f036c6218cbe833703fc0c88ca6814f029c65b81b7198200ac012800d03360324019819f08fe32ec25a8f78833f03fc6538191033e32ac0db8cc10bf6067c655806701fe329c03f80a900560094006819b0192032c789879d01561bec1278cb9036e3304077803302b614343df8464814f06dc660802b004a00340cd80c90196029c659819f195603fc65380a90b4a122418e424f836e33040158025001a066c06480cb014e32cc0cf8cab01fe329c0548485049e32dc2d2831c849f093c33f81b7198200ac012800d03360324065819f1956019c07f8ca7015200cc20e859903224132127c1b719821214226802b004a00340cd80c90196067c65580ff194e040c05480ef049e3d4c65e41b7801a029c659819f195603fc081810101520b4420685cd036e19042ec86b90fd632b20dbc2d10336003407f81010206029c659840d08ae32e401580250192032c65380a901de0cbc0db83a907560aec65782b30e521bdc7bd8f0888af175c2ed81b70c811036168819b014e32cc0818101006649442cc8fbf196e103422f8cb8881b00ac012800d0336032406580a71966067c65580ff194e02a4240831d832201fc3f183070385093e033807f033a093a168c02b004a00340cd80c90196029c659819f1956019c07f8ca700fe040c08080a901de00cc34986970c8232f40ce87651972120c127c0ab0df63dea0dbc693065e31120cdc19b033e03fc08180dd037a32ec248848d0a5e329c06e8cbb091a32e42488cbd0a1e123c66081830b7632ac06e8cbb091e32dc2d281b713dd066e0538cb3033632c418e8a0c833711dc0cf8cab00ce03fc653807f015200740558f130dca1bec76a8ef5033633041688495091a32dc65d85a5189a11dc05a840d0f7a093a168c0ff194e01fc0548477033e32ac03380ab0df6066c66086e51dea02d4077801d19723dec65e849b092232dc65d85a5079a3cf4206824f980a107c03c419b81de093a053c0ff194e03bc05382d10df6066c127c49f09320caa0cdc2d10df6029c0de80ff194e066c1c0819f195601fc0818101015200c4006824f0b323efc65b84ab195a153422b85cd0bb632f465c84870a1e315a255c19b015203bc01981d30ec215c40ad84810e32143465c8ee304a311942e6825088af15342ec85db0c1e1904730872c849f00ac012800d01920b4437d80a7037a03fc653819b033e32ac077803309561c8c1278cb90d763e44735424f8066029c39182b1196e06f407f8ca700fe02a40cd819f1956019c08081030056009400680c909561bac3b88f130e4a0e0401883cd08ae153465681d3049e17a477d445780ce00342e684570a1a1cb432085d90b591cb634885688e47029c0de80ff194e067c65580330056009400680c909560b4437d80ef197a079c653845f0d77019c2e685db0b5b475c65644ab895632f424382b1196d12ae00682b1196e11ec65d84ab090232e2255c4b7245217fc2b342d1814e06f407f8ca70336)) (q (ReplayFast.packedGroup 6 0x32fc016806b001a32dc07f81071982124c06482a705460aa46558cad196615c438d872b0f923d42083ccb7015232ec65f8e5d043903fe0748cbf005a01ac006859f0b3632ac66082a71e0102a609f8011001a02a40a28ca481530a1406d8cbf032602a465b847b084e28b2054c193050a019c65f80db0152110407f8f130e5e1f3c6598cb1188608fc6608417195103fe23c83de8153020c2078cb8814f11ec2108f5c802b160c2ca4011806604e465b8015194e0414083801108ee1224243848108f6330465e8cb91976149423285d70c821a442b98c06802306dc6558011197a04e465b800d014e037406d80ff197632bc0638573081a0a7414b8561198232b42d29085220e0662053c0a7194a064c0db8cab02b632cc09c8cb71c6206dc6558015194e02a43b0831c82b704e465b80a7194a06dc655830d033633040ad8e31015206dc3f18caa8337066c0db8cab027232dc05485a50fc604e465b81b7195616942f68011197a00546538033004a00ac006808101060efc6568cb9092e149423280c9206617742e0419b836e32ac0088cbd002a329c09c8cb700660034063819b0102020c6568cb9054614942328cc10ad217742d285c1077d066e0db8cab014e329403280a90dca1c6c0cd8cc105463b44656419b827232dc05485a50435066600a8ca7027232dc28685250f8e32e20c7c4970a4a117207fc0250056003406580dd0192124465d401181fe32ac00880db1f89004600a8ca70022063c183803101fe32ac152822d06be32b40408599014e32940d08139196e019405486eb0ece40e40cc894e831f03fc6558011054a029c65281a1027232dc2778015194e02a4077818f1dca020418e418f827232dc0de819e802303fc6558139196e0094015800d0336004406580dd01b632ec657818f0532067e6608455049d0046659819f027232dc07780a7194a066c26186f10ece1bb407f8cab034213bc00a8ca7020a019405480311dca3c340088cad08220a7c2cc815b045a330419b86610d0224fa0cfc19b027232dc07780a7194a130c378876701fe32ac0d084ef015208d40cc8caf0816036c0088ee4833703fc65580a7194a068409c8cb709de02a41838fbb195e32c406d8239046206646028ca9007a01d436982d10dfa1d9c2cc90f8833308e465f842b1809056e00a8ca70066056a07fc0ff195e029c6e88ca481ff036c0538ca5034204e465b84ef015238c407f415b8102020c6568cb90932176c0b6846481ff3f544258410802b04e465b80a7194a0194054807f033206dc6558251195e067c06d8599002a32f427784870dd61d9c2e9401584a2067c0db80a702aa485409c8cb7002a120465c8b850b79005600a8cc1033632cc34b802b04a232bc07f8025001a036c0f380c9014e32940cc807f00ca02a407786e30dee056c28690328337094465781b71956029c652830d0335094600a8cc1014e3294015800d053a06f43aa81e7802a33040538ca5033201fc09c8cb700ca02a423b8499093e124c3758cb9197a32ec3b381e6833f005466080a7194a066403f8139196e01940548caf01b60be43758767033e126424f8493197232f465d81e7879a13bc75b840a833f32bc06d80a7194a0664054807f00ca0be4375879f0dc63b8c0db8cab033e32c41868cb3060e03fc00a8cc102aa00cc00e8025005600341958cbd03ce32b414781b71956074c09c8cb7014e32942778199015200cc33f85510a1a143c1288cb883cf04e465b80a7194a00340aa8015198232bc07f819f060e06dc655830d196632c41958cbd09de00ac01280c901b60664054807f00ca0be4375879f0dc61bdc077803303ce19fc2a8850d0a1e32e42ed846483cf299c2ed81e6865700ac01280c9006600748498f3f076247dc436836885f3029c65281b71956067c1868cb3060e32bc07f80151982055409c8cb700660074012802b001a11dc2438481019232f465c86972126176c147d1f71889067e65780ff027232dc0538ca5033632cc0cf85a11f8d067e657819b1966036c00a8cc1014e32940cc807f027232dc05480ef001a3b942778cbd093e1a5c78385670aea189a0cdc0ff01b6067c09c8cb7014e3294012802b001a066a07fc0db002a33040db8cab014e32940cc8139196e02a40778033001a031c15482a3196632b418680ff033e056c243848108f6143465e8cb91976119430985731dfd00560db8cab014e32940cc8139196e02a42d28489002a0a3c65780db06560c3421f8cb2851f00540638139196e06dc65580a7194a0664077800d052e0a6c6568cb303a60c34377828f065632f438c80dd0dee32ec71c815a802b04e465b81b7195616940538ca501de0094015800d002a032c06e80c9197612442468cbd1c4232e200ac139196e12240db8cab0b4a029c652819900fe01940548f130dd63b543b3832b05f2005409d8410865704e465b8489014e32940cc80a900fe06dc65585a50fc5093e09c8cb7014e329407780250056003406580dd019232ec248848d197a3f3465c4225892215cc2b041b7814e3f7c65241a58d2e40ca0cfc0a7194a01fc03283c2833711dc23d8df7019104e60538ca500ca069412781391956067c6538199015201fc0db8f130f3a1b8c37b85b3198216640778033003a0094015800d23ee0c6c267815b0bf217dc0cd85cd1cf6) (ReplayFast.packedGroup 6 0xbc682782f0846f040411b475596622fca22bc53b08ad193e32791d08e87109c78f471f88fe1c7a377c0310ddd1cc60c58fb28ddb1bb43a1472d89023afa206c6a308191ca62c48c1e8e4b00e450f44c582e61312375c02f0dd51ba633386e88e4714cc80347198892193238ac07d12c51c060728fd08dff0df491e46f9892e4992378c3732215169e32485a68ddf007492746eda1723a6a375c01b174d1ba632290e88dc70db474b46db8d46488a368cb6b16fa151c5bb446793c60922147c525051d077602d81dc8773120c233856d1a5640fc3ed43b387660ee433e42a38546176c7f146bb8bb646aa35cc63722451a4e0d186810dd11a462568607082644fa23bc6350c7a11da1bcc1bb038a270a1a2c37915220d140e28acc8c0b14cc302468b8c7e18dc8f785231cf90b06353836d05810de61bc900b116a0ddc0e884930b810de61bc900a8ae31ac41658d8286f3223444583790ae21ac416383df1b06007404f868a8ae32234445929715a62afc32985ed153a10148968ad90b864734762862f0faa1e242b884f70a7e412c09d8a848d17451c45a43798d620d145668379157e150456385351fed0de61bc8abe886b0e4c3fc437986f20d14566868b07262b6c32784348d170d14014437986f21ac478546298cb6442411890b08c2712f4324866d0fae1f543c087891d7a053427a45f786fe3fe221acd7503a217b42509104868b17dc1a2905315a6184c54e86af0c522acc27e8abf15b210d41f285910c9215f431a92250b4d10d63148ab309fa2b641a28abf1c9e1f743b485f720a62b4c3098a9d0b8614dc3578435094215ea314c5f7068a414c5698aa70c262a743148ad9157e12f49138653080a1dfc3c484f7027646a454246298c26134c2fcc6670a0d0d1656d834515223fec0dc89a2868b17e456c836d154e184c54e86af0cfa04cc2988ab3158e0f9c88e877f0f1215e455f864f03a23a3c1a28a848bf31a2c3148537156622d416185f88d171a4434583791ecd1a462fb8613154e2a748298ad30b86191c29b853115662b1c1f3910f22391a2e2fb8613153a414c56985c313462a9c2fb905315a6184c54e888b111a388c25784b707321fe455f8a0b142a028c202808f1a0d18a631688b48c2717dc55f84fb1566140456c84b10d5e41e44d18603822235322fcc5f915b6184c78b87d70f022a9c3018e83157d180e3578603095e189a309c6af111622343e986270c422a7425b84af0b8603243048ad28c0b093480345f98bf22acc55385370d5e17ac8028a148bf303142fc8aa70c070f9435783e7153a12c483a8f268bf32b6c32285f70d5e180c54e84b120f217e2301c41f15b6191433388470bf3268c33687d70f02044426e45f78ae61abc30f85f715b214fc2f685f90d5e222c446855b23923ff22fcc6c915b517de29f86af1116223455f857309fa2acc2fb92970c3e2b6c2f685f90efe17ee74183e520e917e632788d48bef2afc27e8ab3097a140454e853f15a63aec3c58781244e2a9a2d1c0db0b4517d61528e4906c5046608c8f268bb335fc0a78c768baf198419a8d590671174e1b991fa8b93141425885068b83080c8848fe70dce1c1a0f5c25b03d516d602e84e51d0204ba2d6cd67029e3142152c2a5045916a623d84a687d701141f589170125168e4ea87ce85cb06bc34b82e50b46127c0b285688b470dcc0c442e58a6a14e489042e38c7a0b9417191bc8b431aa476545718ca61e243d4862887bb0f7420a401f803e00c4095455185fa409a2a6c95b00f113a64d08111021e2ac2261c48d08b912ae14880d88937120c814449586e2095c6e68ff12331123e373925106c5121607c816e88eb015423a434186823ae223bc3dd0831115e22b853708ee06ec5fd44778a6e115c2f381bb1759119633b906088af27742f38a0288ab133c2668e5888a32e8c2f58a64887f1264848441d96622ff220bcb5f0bd628ea208c045019e05d4810815884f3095c13c43e387c6118a099c6af0265103e7f3805f1f310806100917a82430484008440d8bfe1a6a205ca47149e397c85343ed8d460ae46e343dfa52a24d4804907124350f0e8c58ea922f10ede3018f828657160490c42ff8656191c5f282ff0c96476c586432b86560bfc324864b160e190c352839f0d350ec61bf8186865719143248bd6863b0cfc73742ff8c92191417f8bd6861b0dc413f42ff8c0a191c3248bd085f31a948d342d18066008409442af822204544cf429f822204544ce429997a2151c5f2428f8352257a145c07d0506098c776426185161d82128c37b05be046c42a424f8bd62e7a11cc37d1fe9087622d85de84373f9c17f421987ca1f2a0f3c443149906f60d78566836f095c2f2419f863e0edc34583a8813b039404e419b86e63ef20ccc2032211056e07c870081e303c41869168827f013c7d1400988fa034c235850f02b21bfc37d87710db6114400480928273069c0c140a981ba3e7a008c2db114d0036008800d028a32940548fc6820f073401e8e2503e21c5436840ff885a195a054cdf50e6232fc0838cc1005a01ac0548cbb01d2003407f848f019232a409f8cbf0502036c2ce81cd043239dc38d82610e5632b43e782a11965041e65f802d00d602a465d80e9001a03fc24780c901b60a8c1548cad19660eb439882af195103fe0548cbb01d2))))) (q (q (q (ReplayFast.packedGroup 6 0x12c4947400780e201b410940038432009c27d81c7021a0304323866d0fc21d4433382ef02e20b54038806d0006001c00780610226084e662859f198d044e03e86d90dfa0a441d7406180e201b46b1859f1ac9003e0e382d5043213ec00380750d9a1b5c1778171018201b40128551001a08ec03e80911a360ab437e4007838e01b4012803d007200342a88cc280070bbc0138539043213ec08680c10c8e19b43f087510226167c0078003000e00f4109810d0cce071c03680610dca1c6c10b83071d660d42007c219004e13ec17785390226169408680c10c8e19b43ea878905aa01d43658edf0f32085437e800f0ff61ff480a8217097a1f0c2a784f4842b043406086470cda1f843a8821385220a141d7411385de071c16a807100da009468f90670aa205f46b18d5f007a01fc37e8285052635cc7cd8d94821b08640608613038e035c10c865309b2030418a8925022a044c086888f067e22dc400807100de01b4035806102a205340e081b3187e30d410982150c3224e226cc21909b2071a329c4d912dd0c5610c81c709b2071c038806f00d6009400c8939062a053c09d88b7067e04bc8728c1a862b086406081c5004e12c449280c1038a009c49c84bd0ca60bbc29c83150efe1e2427a84078a7e388a18acebd12710bbe10c81c7062a0bbc26c883485df0c5441080d7105a0bbc72787d5080e0c544108e4f0fae1e041778ebd1035101e06081b30382206c25e86530fee071c038806f00da01ac0308113021a41f40a8814d067e30fc61a880b0812101c88882151db50c560dc80c085df030430982198182203c0e382ef04310c3e31f84e685df0d3479c421981ae071c16a88ed10d608641a8830f05de043c40983150cc2211a18ac2d511e6191c33687d511ca0b8418a45bf8142060a177c1c705aa035c476821906a223cc323866d0fae1cd443582ef059a464418787d511ca0c5431a91ba862b0b5485e88f7018201bc036833d0d0e0e0447487e9037214fc8988812861f035c16a88ed043223cc435877311c5086643582d5004a00643c782191136238c09782cf16520454399873d21e21954038806d21b60c5206bc0d7061e48348bf430f838e0c3c26cc34d09b10c3e0e3806f00e221c440a872120ba0d42180c1ff0471035e06b90b900de01c42dd85ed127a1e5c1c088e10b7d035e16a80d70d6e42e447b40d7a17201bc03885bb0bda030472787d51ca21f5c3c0864901ae0e0447088150602193c3e18683004e14fc2a584fb1156228c808906910150c0606083010c2624a2180c1c70cce0d441b78e4f0fae1e04834883b0602042c102801081af01bc03885bb0bda030472787e10ea21f543c4873d0fae1e0432486670b320b5405f80bd00da01ac3cb8895075222e409d8ea5187a0c3c6c0863109ea121c06b83ae912b01c40e3806b067e191444a85c91252045422584bd06951ade03780710b7617b416a80c10f861e5c35b889a90cb0b3c8d1484383da465240ac63b0c6e01c403785bc8c8b13ec0da4301870222e43258f1912aa0b6c79041c78602071c28286af060243ac0128019025614e4889430186020304309c4fb0f490c060e380c10c260f9432285070602203e0dc914c8c8b21ac0e3917f21d6042c16a806f00da01ac2d690b711ca192478282cf11360ccc8e090bd070223b447b85a50f2d0c06092837d149a18fc1804613838e43ac30984e50a0d184e036806b16d1136628081b4838f43840e3421989fa06d20e3c0c1038e14043d241c7817e02f485783a9018242bc038806f05aa226c47b83830d52071c33a865b148623b2060c0c100de01ac12482bf108617ac46041c780de01b46bc40c19176030446f86a30b9e23042c185e711ad030610c80c1134a236c32288c7134a236c33687d70f0222ec258807100d613ec46284bd038e219408a844b06970f9426c41c78a721abc1be867c818308641a588db118e009c33f80c1017a151c0e385670c26231409285471a450d2e013881506950866463880f0432269628088ba843322ec258807100d6236c27d844b04322312407c80f0376009a4d1c25720460d9c31e82e1035e19f43478fe893430d8432047438e8632846c58e328e8743fc3a18c9692c725cc0e1918092bf0e7c206495b9afa053c63a47db95721f6c561494f80fa020c66745218a42125c9294917940a27c42a589ec812b11e423584a51e3a025246ace4b09cd120e46a8d8d0906364246ac4870902365a453c4c116692236320888b899e133401b447f88fe12a2436c1b709323fa2312c4b70c492156272812c8d1315d405a80b10d12159a425d233194521260c881931ab900ee03a8725007600323f5c371150503fe06f80fe8fcb022489a47e380fe3be23edcad10a962aea3e4c5430a822dd23e3c39306da0d8a3e1ce4d1ca645e23e0ce0b0e8a36f23dfd1f720491ef691b92868f53020403e8ce6870b1a8c1c247718ee247c4838479f84ae0e1a3c5c6390c7a16e235ac2bf0d691c3e82788768d6b0dfc33c82030f1507c635a870f03e11e7624c845c8f37080c15f878b8b2e189c380830c8ee31dc42c846bd8d7a27a40878ab68ee3402410685968edf07d456e476b9d022c0a3b4c9a50222043c55a4767967217bc59d428d85220a346d6437986f22d440dc89f68ecb26dc0e289cc8ec3392411682a7070d) (q (ReplayFast.packedGroup 6 0xf3c80e863507ee165c01683df227200cc17188a304660ce411f823b115508ce11782331157188c158844a91470f3c43b802d05c60fdc80e86350b2e4a2425684b503c121f643e87d71d6229d243cc70110f1226e59185eb145d22562218f98911f41d43318227087242c214bc25d052e453a446c02d11170a4c2ac859091071804848487d8f02137452a48799fa2038c934422b8cc6182411585b886073ac43eb890514a9047e49a802d067e0b641028e5b0b260c0c2c2811f252521de333850890e706e4467486b930a17ac4e34861932217ac4eb485989be1902426c0f70252016c4214797a4520932251c83104f5085610a83c0876b1ac41c083b509461e5a421c02d0b2e164c1fe8558907726042f48f1a8c8b00b42ac86450b210e9e33083a70ab61a7241ac6550ff920b6248861e9053195412248218d9a14ba40dc5310cf920561428626871b0db41c68eee902702c405a85648fdf02c43f7480f874e0e94402480b898e1902402c4ad096a0322400c3e51d0507861cd839d0191070617081c0824f085c30f411f824e047a0e0c1c103c11ff625b862683bb077427347fba136447a3fbc1af0191047e08f80368fcb1a94170839f234e0cf42ad909b028a0dac01890a08fbf047401b47c381ee0ce23dfc5470d911ef61b889b88f4b03e409547998692153a3c7c6d10a86152c5b64771827620a2316c5370c59072e1c9840d23de072c0d487f90dc51dbe17081ad03521c6e0f0833c86cb414c66686ec80df17fc2068ed30c7218d4037836480db1a8c03642098bfe187a0fcc36f026501861bd84e700c2132c264820903f200da388c2831b59088611090a28dff091c12180e700f1007e00f830483970e4c35381cb23dd0cde829855b066d1bf607180a28007000c46a46f180061f9236cc00311191b36001888a83bb000c0ee46c380061dba35bc0030ee11a1e00187bc8d07000c3df465580063d52171c00305c511560018454876f000c1db465380063b9a322c0031db1186600187de8c27000c92145758006373a2acc0032011155600189c48aa3000c4b4454f800648421ccc003073113660018ffc87bf000c1ef440980061bc2203c0030dfd0e2e00192548693000c7c443378006156218ac0031ffd0c3e001923a85e3000c5ea42ef800641ca175c003246d0b5e0018fe085ab000c72c42c5800647da15dc00323fd0a4e00190708523000c7a7428f8006403a142c003058908e60018fd88433000c7c2421780063e1a10ac0030575084e0018e668193000c0644037800600da0f9c0031c9501b62ff825700d907be2ff86a31fd2095c31e86351f2e39d41478698839b1a8c330839f234e01d40e5ce7f0d3501b60368698838f361c85441c1a1360cda0dad1a915d106ce25f811505e24782036cf9700da0c2a089c0030cc2423c7c38698821b0dc44d140d78c7a0b8479f85e081830c2429984c70a5a11641a99019037902fe052906f00ae005205ec003111621f401b40af85d20b6c094407180063d92037c28f0bbd01b62c5888280d73df40a24003800601ac1a780ae80d7000c163806b036a01c4258806d00d7000c037806b06920922036c0bd00e2000c03680af06862184325866d0fae1f543c087890c8a141400186b30c9619144398879097a41a409d8805215613d2036c0bd00e202fc001806d068619143b988a2817f02f4037806b071502f6037806b048a080c48485eb10b102be16b800280e301b48bf806f00d6091400182d50686226c1a4884310d501b6037806b049101861878304804f049411c863f1499009629988ee803307b47f34003821a0bbc10c80d7038e02fc05e800300c213ec29c806d0fae1e040a68027122621dc495801906fa0cfc16d902d1e4100660128019025e4312013c003029e053410c806109f6009c08680d7038e01c40358025003204ec057891d11460cfc0978c27254642f44578928815f043406b806d0fae1e04001814d1d7901d61b9911880db19b47278647126501863d280c0800f03d4003402781821e9410c84b105de14e4203806b00de000c0a7821909f6053460d906705de14e462c85750cf9003e22e80078a1a0562001c0c100e201bc03680031ad607140138007090e11ec6b785731ad9001e037806d00d6000c61a81c705aa03040e080250432071401384fb02a234642a88d61007a01d4369877d096212a46b640038182043410c80d70006001c0e2802709f624cc48e8e4f0c9212f43ea87892236121c27a4007800e000c060810d01ae0b540e081b303960a4414289330d86393a003c0030182043410c80d700e201b40358c3f038a009c27d8933123a393c32484bd0faa1e2427a848700da01ac0388c3f00060bbc16a80c1038a07040d98027109a098429c8291050a0a4c61b8c3d187231241a98f9a800701c4036806b000630fc2cf8c468007086406081c5004e13ec0d981c1038e0434038806d004a05440018113000e00f40078d1f0aa2358a003c219004e13ec08682ef02e20b5403680750d9a1b5c38880611f52001c05781cd090e1024457893d125615546cd41cd838e01c403680250032347c2a8812f1ac60bac0f740af815e00647af41138c8e19b43ea87891e32244c204854909f101860e3807100da009400c859f1a3e04bc17585511ac607340f9400f890e1024457893d1256) (ReplayFast.packedGroup 6 0x1841fc83f103fe0bba10bc003026e228c34981e6842b085c34c41f587ee165a0f3c2d7026e199c00181e71be21c1a0f3c2d7026e228c25a84ad03ce0ddc016821507321fe20f3c137057e228c3cc82d70006199c01684a306fe080439b81f503e6079c1a8844904923924152827b02fa0d9a251c13706e204dc00182d711460afc25a84a31c921c6c224824891470b5c89c879890f318ec31e8635021220860d681ab0d391c1e15f81990406455438387371c92074422282448f330b5c09b91dd079d1cde6458e4904ed1c6e333800306a108061bf809b04011a4e15f837b0d2627ea35dc19910f11a4e72481ff0e6d191e0b5882082cf0dc4019801d0a9e0aec12981670191085601682151ae904de09b82d70db61a8c01683df126a0fb412e871b093b0ba41d1816706d50cde267855d02d214ba188c647121104de94e813686071e0c102840685330a642a18bd8826f29d416b8337026e1abc25888b31e4e127c27d83111cb60f94711853106050c4616b8337026e1abc258862711663c9c24e84fb0d220f9435d42158c2a49440618214826f0c4409b81c514d10c4616b831124fe49e480e83370d2600b480582c71d263b1c25687988d27299c71e431194ea228c001833724160b5c016866d0faa295409b88b91ca20f7c49a82e9062222d41b78205164a03e4008431180061eec349838322f2167418848a394ea0db43588003066e482c16b866d0faa3944163892507811a4e4d585e7136508563588214866f0b5c19b84fb0d250c3e1fc83f1061d122e2ab8654866f00b4349833709161a4c29c86af20ea44241f281ed0cfa0df44608a748d2700a4245d05d12510c0e1818a55097e12f44518bd285bb122c349401f85ba007a494c8b505ae00b488481ed20ea0f943769139000624a48ca89ad136a1f2c4d7492985ae44e43dd8a548f330db43cc4925805a0e041c8838f0d0a20144a3491d8ee6265a489c121080d237e1bd89fb03fe0afc72488df04fd2426324864b1611170e2f585e714dd0b5e2fc866705ae14ec48985c285af0b5c43c85c391d217e433389090a76170c489c37f11e524262e182d710f30afc35a915504061e6c13f86a310f1151632585448b870b5c2e188b891ef0dfc47b44a3894609da482c1170f6123de13f809b24f923ce86f884691df2bb42f48a1c91db2bb42f38ae483fb07f40f948e991d228dc2f38a3e91d317a42f58b608623410418842d78bf20b5c472c87711c714dc470c6af200920d641a830c91bf425c122442f885e317c643842d1925236e91f8c71085637ea41ac351212e092a16bc5f920ea442443b86af05ae16ec3048fe3040a00b493f907507fa000c33386af221216ec303924b0c1214dc49a81dd03e63cd41a888310162059c8b7836b0c363cfc71148318d5e00b441a42d790621ac42fc907507fa49fc884802d0dda000c46a836d249616ec30386091fc60d8c1da839105ad235e51285eb15ed20c688481ed040a20c246acafd0bd628aa463c117001923168ca8a0891832304318830291833ac476088b4917717a450748af8bd20d122ddc621045e187c4df85ba9063465445a480f86e209dc13d88d31061044e0cb8ef08007000c45d88af07ee198401686ed0d460e9408982e30b2e49fc1588949101e201494481ad0d3922be0018667115e142242cc58f10b122ee00188af079d22de1bf867c8e6f1cdc12248af8d4a0e9c330802d10fb0e947d68835906a0322435c2b11f421a62426c3871efe184422e412b81fa04aa3afc58121620f4c8ce41138d4600b430f81130c4104de93781370bce28ca38dcd9d01910e961d2860d25411ae62f58b8886731b342934233a212077649a8207006d000e119800323ba08cc357800309623c8c45987d3005a0b8c0ee8339040a3f9c5248f270cf6127c2bd43398466000c3e982c9096222cc01683df00660b8c3578f2303ba0ac434883e509f61aec7f383b7047608bc0a086b90666069c0d7833902111aee7fd884c8d2324dc2cb4339a0f204b20eec2c907be198c8848691044e08ec19c80c8800708cc3578003234a17e41198537023e000c3338847096e027c15f86b522a1000e2fc82330d5e000c30f81dd0a6e088e24f8e2283bb1abc29b811f24fe00b449a80370c4e0b2479180c910fa088a08fc01d07fa077442140038bf249fc11986af005a12dc257893524f2047c0f982eb006e22dc3748003044607b42c7871b09e203240a081e102ce04248f2810b250a18842f686bb1c8a1d7c8c88a9e8ebf1d7c2e191910d922af42a58ac48ebf4644457471b8466199c42385f9096e12bc11181ed24fe22dc374811f1172170c4579191021e21aa111c93524fe00b493c803705d607cc2c98fe70c6a078438d807904461d7c0a0882884470784084833d02ce088c06448b991462ebc2f58a6e8e3703dc07c871a800724d493f802d24f200dc17584af096e14dc2c88597000618d407b81e1251122de2c09282915f2824455c5eb1525077693f802d0b2218ec31a81dc86330c647dc433982820ce2451c5e70bd204da426c84d14e921f611d814103c249da426c30310fa22d452a84bd022e262c2f489ea846700b443b893507be00741e783f703e608cc08e8a4c846721dc1e783f71cb645547cc802d07be007449a81f305c608cc426909b09ce19ec592423390ee))) (q (q (ReplayFast.packedGroup 6 0xd34095873d11a60c04282412b8c5e0d3416d836f12da04ac39e81ff057e4774008827f00aa0c3428281371e6a3b34122430d9c7a3d02095c2db12da1d141b181ff057e0c34008909700aa09142d88f350b5604dc095436386ea0dbc16d87450c120d8c3778fe322111d161b7873d03fe0afc008827f08ea188a39ec62f069a0dd437786d08ce7030c12e873c85af2e1c5b1844f16f50ad616d837503fe095c33982b505ad1d0e7f183628c4b1c8c312436386c60ea439ec363034e0da239bc9711ed6177a38dc49f0ad1174606386c520a116ee2e885bb185d1c168188a0b0c3d09ee382827a8e0f014411e87fc8e0b1c1463c842b1c191c16218842318f515360298e5d0a991bbe1028fe68da3029453944cd82ca14d4266845b0a591b16063918c8d6b2e745d6854117491a7e70e8e15085632122f1c59d0b36370214cc2990bc51a4664f843321ea3252214cc831c3210a4709465f920e416a30ec531235d14be30e852e8bf317e453846498c7638dc0f9462f840a39ba312c16f2049180e03b82488bf317ac5d8429985322fbc2a08bde8bc70a645fb441d966210743aa854117c51766272929a801330bc6508c13189e305c64e80f3001117460a891148b932c5c5b38d448b83352c64743c58d620f122ddc14d188d16de5cd8bb90a962e8a2d3cf0314ed16562f58b628af315e42ce859f1c0115e66da859b1b7d13d627a8c550b3631722a2c5d90e8a16b227bc5e10bc6022c03844f58b3a326225ec4251b95017616d8011164a01743d244738f1e1b443e48b80885f10bc3a1441991b631d470384291bfd101e7c0903108e50dee32a86268623131c0fc83d50a59075e33081d685e30a9c34d425190ae0a146bb80c8841f16041074221840249f20fed0ed044107e6263924d06110476091811d0ab104860fe88de823719342128c74814b094405281f914b617ac5cc40a586f6081412880a502361c14362411b840a248c59d80110372279408d812109ed07e61bd905d04a20bc45a188df03f206e44f542f1814a09441bd905d00c20c4433482f10fae1e04400915485e32cec17881b911a627921bdc251014a0d141bd877316090dee33380a50a0e09441a280a500c2192c33487d70e6a462c0f6866706a214142cb91090d5e12c489d87b91e4608b2128c0a50cce09442834379a08a244a1a5c111022a2662128c2510696179c579434b80c20d2c82e837906220dec334437984a202942f38af08697199c12880a50a0a47741a58a7d15fe1eec94e89ae8697029412886670a0a17241bc8603123a19241bc84bd0d5e018433787d50f121f5c3c085390c4e388c29f894109ea10040a6834b0d210de68ee8a2084a30de412881fd0bd2179c52243798cce094472687d70e6a029428291dd06f22ca445d4379955a415c7fd89de84a339341bc825106f71f5c3c088011cb50de633380a50a0a477452a42518cce0d4405280610a0a477412842ef8f06101a137c14912ea061405885be84a304ec6be814712ea070c08085bb06d507f635d81f9a08a094435b40a583f2029427d83a1014a0fdc8aa84fb03f207f413781b906f509be05283f709f6455401441fd8bd2286a0fcc0a504de0fdc0fc915503fa22d2137c0a507ee455427d82ef04de17a4195ca310376260a137c4fb07ee396c2cb81ed232a06e413742ef86f213ec05242758a7616546158b2b0b0a048c3ef41f9840a0bba052c0a50cce3fec28440a591ca289c47281f9014a0c4403086690fae1cd413a832b083215142f48a06883306e413a432b868a0cac2f5857884eb23948e280a50622018433487d50cce07e41a8827511ca49fc20c8dff10c210142f4898a84eb199c4e782750a1113e62f3921e89ef15642c942758f121cf44e189fd13d604ec20284f909ee09d429f862f07020e0c2d38a030bda16da0fcc1f910ed16ee0a381490062030c12e45b78d4a1a7a1bdc37b135116ce29b90048af315144ec41678056059a2bac39d0edd11fe357862483cb037c23f41d983b207920e4c0dd03910bbe17780278316009a2aac5b70dd9153e01986ee874f1a941d344ab80fe253a11bc329046d00f601e84aa81e3019c078428b8d6a1702068c0d10515067606d8f108153065c0544009833a002225ac8a10ae907260cb81c8894747f43a343f99b9215521f7d1fd0a9d029689c80a487432b8c0e28b10814b0294333850911a64a72052d05d0cce0d4403080a5025a0e8469f85051e3647742f48980874317e4052d13901490dee0e289b084df07144cf40a58cce142482e826f0cce0d4403080a50d5e442483a83f50b761e5c3048e031fc617446ee40a5a0ba09bc333835100c20d1433787d7221249e439a81ed014a0cac8c58cf91366023c57c432b91e2264a137c6670a12097c82e866706a2018415f86af0c4e18846f385790ae612dc41a826f1c1201448b78ddd01b6065c63a85b301020a0c0318efd1bfd0c4e6fc8dff0842381a16bc37105ad0bc60e28bc285df062c17842d79312479a147ce271c6a1094651427b9c26320c2128e0e84eb04ec189425587460e841474221914e2cca107c65f0db107f65f09195021607b4526863b0b29009e0928027149a083c0fe421784ea257209bc13703e5079e103832a802f005c3ad83ee826f0954110406185ae00b409b879903ce0dec10b853b024a) (ReplayFast.packedGroup 6 0x12348488fed04720c240b68618871346ac4c391888473022c2c1838906b638ac35784f104710e262468f992122155c22184b286b71a8c1ad8ed30bfe125c7cc861f0c4242442ae83f886b745cc22f922909321d22196c32d0b2216142c191ab08950cb67cc91a082331aa408c42a180d2020c24086e48527233c1ad81bb169d067e008835081133fec20680291f32110c20680291f32076c04484f700521034104808903b63e6414983e50b0604741c082a106be0d4c3aa85ed033e19dc29a862722420aac11e82170306042c07e80f70c8608ec232832d0d0a1fb43fa87810ea213741d7889a865b0e2452f85eb0d69067e7cc829300be160c33e8e87030e3e6c07e819f01623f6a0cfc68f076e067c19686028eab187c3118677042e0622206cffb08191d1e8fa8f0e881b00a4148c29106e6211c47985831d9e14ec7f6430ba12a3edc30f42918d523fec0cd8502842b17fc35190491d9e0e1410480eb091a1d1c148830b0c6a08542064291852215741d18ed28e8f3b3c104917309851d16811863d036d16a621085a881bf037c776825f17211cf6219842718f51cc617a92348ce7421c22e416f8ce605bc59246ef81663e4a374c765037606e458f42eb85a204a417587c28dcf167c7e746c38a6e15ea359cdb5090e36ea132c2650b4d1aae8d485088d4b000c72b411d87ee04742c846938cba1aac33a43a78d5e19841d3887c8d231aac8cf464d895e362406442278cc641d4113875e8c8f1a44720458b88ee470c2c842458cc6091213cca57022e2652095c37f23f5026617082bf0fd63f94811825701320e7409580718b16058403886c3013609e2317d08708c518ae53581bb132918961708fe4813b015c04e461385c20e7c7f24245848a46fa0f5c2e103d517a624f86228ba3030c062861484131a8c10441638a6a058c05e45678ace10222e1ccdf0b4a341a2d8ce130b4a370a2b3c25b07dd14ce047844f1a1d14ae4bf850686f304540e341f98a6607e2105c20b06f10b760088c8a852b02c440740c186be0302078c29505b9011e02380f0888b03743ab4411816e191a1adc3ab10e5035e1ad80d6817b09d405e43f1832210421d2c44f06890e5661d85668673269c0478aaa862b03a491c4275810e022c295422386fe42fa110c81f098e184a0e0d109004d062e1b98bf881a70e2c19c4027804e07040c5837f01a60fdc398827481a7034c1e7418b838207d42cb818b044219840e083fb07ca009c1898fe70b2644ec31d863d062a153c29a928b0619088606981c107f60f9401383130b263f9c89d863d0c6a0c542a785351dc20c320e0c1c1004e1a8c1118d6904410dee17a86f08447088c0698029004d0c567ee866e844707040c5821f8cc2257a0e0c0270cce211a069c0270382062c1d285390d4a22dc1d386610cbe3eb4352831504720dea04ac0d3012907067f380270a72199c42384b10d5e187c1118f26804f0704013839507e216c42f4821e87e3009c0e083950bd6087e35d8ad70b860fc20e0c21f004e062c1d383a50d46198471f839f0fca469c0e08239046a189a013c18b043e19842228dc9002a160c1fe83f505d6190440581f304b6009a2e1c1bf14d116c65d48b2d037e276210fc44503ea199c284821f1fce111429b88e114e9087e7f386bb1fce0c4c374844503ea197c2c985970cd21f543c487dd0f560ff42ac821f062314cc188421f91d2170c2d8821e8b87170c2f385eb14b648bc531431182da0c422d8c5e9148a458c525421f975e2e849178b9883d7087c0f545ab8b0617944418386888b11147f386ba853f137488e829e8a9b006c32a44459fce00441898a55116a11141f885e916b1047631d811d14990e56163818b0a9a20941ca83ba8667480c79283328a9b0d0c0c544f787f60fcc20444d5802222d223fc4930dcd111608b862b224e19a21f8d18f13250df608b8bb7125d01be1b6839300dd062e0c5837d0b2e164c89d8825058e0fb4763858511fa014c22283fe86fb062c2cb9109104a1ac416383ed03ea24d4116820486eb127c809427d84fa016413c436f835203221b1c4df242d0d3624782850c450cfe26a8a54863b1acc40d43139fce0182187c5310a510c362ac86d8860719dc44342fd9e4a0cf217ac0b123f101b612b830300d90bc65978b57089e2d2a10bc057042d0bbe07584b885bf3e640304011a0ba0042122c0f71f85046e6ff8df902360c4a102c54d04890046008862e83ff179c5d84027909a0f547bf4011869a07fc1788eeb00220bd417e82ee802308141788011069a0df418282df0a0a0d34013850886033484702401185e20df419f894d00210bc6180833f0d250a9611682a505e10c0e31a830a86030d340ff82051fce29ca16acf2b056b25cc34e415f8aba057a0ffc205063a07fa10ec4431e4d07fe102837503173f9c05241378cc6089c1de401f8592007a095c3b70bc104961178620824313dc0448071043a00da02ec1c500b9009e0c58027024a0df41f8830f05aa0c1202ec1b9131d00460958011056a048200fca6708fd004616d896d060604ac1ba80110dde0b6c1b7848f018e03142e88499093e1d0c0188625003d00461b78011040a165c7f381f5003e0172008c12b05b60dbc4b6862f06ea00441028fe7126a17d42e886731051004611f91430c9a0042095c62f05b6)) (q (ReplayFast.packedGroup 6 0xaac03b844101d901de7c083dd0b5e188a005c00b06ee36e42b68dba801736ec0058db504ce335c03e806906ee36e4216844503420ddc6dc847d08a631440738daf050e0a0c6d88dad00ee1ddc3b686d7016636dc1e6846b09361052059c3771b72032c05985db08d242346d38fe304be0d7c21d809688d311bc61983d51b650c36039830c834336fc0d08daf01ce0f6e628830d816207962d681510619068603e806906ee36e423e842d01960a240f287750f4e1f8c0d08d9f2136359a133c0e301c20922005cdbb0016099c6db83db0916335c0718468891736ec00582671b6e0f6c2298c5101ce11a66d78289050636fc6198dac88a70ddc6dc847d085a01dc3bc86cf0e4910ee0ba8d9e87a701cc058843a84cf0ddc6dc847d0162099c3bc87770d9e1db436b83d31b5e038c0738cd708d6350c697843b9f5e16b21e9c42d06ee36e414382831b6236b42298cd7087636cc39283d318a110ee695850f082b0d7c6cf43d3816a0f4c21d841488a7038462881510b5a3ec46974267885a0ddc6dc80cb094a11ac66b80e31a8e36ba005c3771b7236ec23e800b19ae038403b8c5100c60ddc6dc847d01961dd43f185ad012b426c6cf4077885a0ddc6dc80cb0951002e03e83771b7236ec23e842d016611a43a980a900c600040058c5101ce36bc03b8db708d60254229825f04ce098c2e68da71fc636b203bc06318a201dc7364469885a0ddc6dc80cb016a1dd4252846f08d1112e697837d1b6d10b61bb8db9016a112c6de842d08d33f4c6d9444b86ee36e46da84271b790df60b881751b3e03e4605437781d203ac124434b8b5a05447948d2e861b3ebc69742fd9a8634ba161cc510b5a054438e8d2e8553198417e9180821b059412b810c84ef07ec106830c84370d2c4e4810f152907fe10d827716aa27fc0ff81bf17e907fe0ff85f8821b043489e42958b563e6210dcbb106ee2ec47f8844a83ff09dc5aa821b07020a546008383162a18940ff429597620b0c2ff837684370b0c10d85ff03fd086e46989ff06e209dc1be82a911c62f243578b5510362fb410d82ab075e1d343c084d684371abc1b8881b176209dc2f38bff1b9a095c14a821a86fb1abc1be85b317910df68ee8b8308d227fc0088ad506e2045c357881b17da2ec425f83e706fa136c58a877f0c4a427c3c8891f17fd11a61bf853923ba23ca1bbc5e717fd09de2fc827705872ec42f3879f17fd09de13b860103fd09de2fc84690bda004456a838d162a0e4c600865107020b0c1bb925104ae09dc0f68e9889130e4c161837703a235d4249834924a2039454144698ff217e2232c53b023a23ca0ffc1ff17fd112e2f58a70881b42042c841778a8e1fcc327400f82ee03cc03f806909120a2405586fb001d0f2e1e5846d0936395404943ef89221fda1e2c63b0c7a04221e0c4e5177d0d6e1e0862683b308c41ad83c5046a0d1c0ec83c18886165a0ecc623054e0764116435b87820d6c11883ef1fce211c0088aa90d7617ac50b43ef846a08c41a383ef0d52164c313858709fa1bbc11643ef8462165c354834720d608b41538c0287830f041e2c23106b600447f391df06890f0611883470cb21a8489d82a486b708c40e043059cca0b9213cc279142d0c0e04485928247048c0f9427d8a3a157a108c65b0ce907567f8827d0029030610881d5018209a458e42a386da0e4c35383c084d30e4c35382c7218107560608b1d058e20940f681d515d2462c39d87e106da0f141a78e4d16e50756060838d163906d610181c081830c0c0608b750bfe0752060c0c116de06d42f685ef16e207563cf8a390bd62d720b5d0130b061aa48a08f9909d6188424685630caa3fb40b58308836b09a41e18ae90182075433f81b516e6211c00189cb0cd61f5c39a8bda836b09a41e181b484d303040ea81ed05464324155826906e209dc12b830396e2179c5ae426984d228e2151c38315d207b48d481c116e509ce1a7882e84730e04312423386da3b5a108c011152d03062c09153147203042fe929d1396442483a8b5d226e023c1088b6500222a5c3b588c68423442483a805f11ce49fc16280c10bfa181c8ec8b5d16e2160449a823303e60c443208b6b0cb6113c5b980611a1d030647382110b12291c5278e6d227e41d437685631fda0304045421180222a5c1088b7300c208e48ed89e715d108462348b7522562c7432d8011152e16048ed85b915d208441678e850e7e1cd48c5823983da442210dc37104ae3e3a045c23922e6022c231845d1f323f9c062849900be16ac311901703d209ac11e80890576128c11d84851841022e8b982390116188c7ba9081186616442c9805f07dd022e139821b0a3e0c3c1ad8c0722e6022c8d781dc84e745cc11c85930b2e161c840901704e60ff425a42738472164c84091731fce405c2c3863d0b2e086c187835b180e09cc9498305049909ce2cb83fb0969086e1818593060645cc04582730cf219ec10d82a2860745cc31d858324520c0c297433986722862139d17304e61642151c529099e0772139c05f0575086e11c861f2102164429285210a36086c33e827305460f54045859100be0fe6162836a861f08e404586af0c4e187c24c90810b22164c848805f061e14c42928e22861f122c18781f70d9908e611c8895071108e61c48fe703ee0e242c18f991fce) (ReplayFast.packedGroup 6 0x34bc09f800b009e1c646da8db31b720f24210847b002203746de80131b3e03d400b8cd702ea11bc0558f47001e0fc4020856d0dbe14446d7877d01fd005e0038d67029a34bc0028c51009e00040058db30e3236e409f8db50792108400880dd0026367c07a807f08f6064c03280170082008401f8f308083001c6b3814d1a5e00146288001001636cc38c8db9027e36d41e4842101ba36f423d823d1b4e30243ac8779094d005e00080a104be00fc11e9035002e369c6d683e9039e07c201fcdaf0486037c1388710802f08f481a8da71b5a012c0e780168043129c0ab8776802703e4094812f02e205f42698cd7001f11bc1f54007a136001462880011b3e001c697817301e6002c6d9800f0056007403c841f089211046dc8dbd1b6a03741e480211b6a01a423d8001035a25cc001801304321bc46d88edd1b59004e6da8dbf0af2004c75140218002003c00e8079088236d403484491b7211ec06e841f020600cc0158031001636cc6cf8d2f01e605cc0c88dbb0ada02ac66b80211b62070c197800100163b345268b91076219dc29c86750a09008603f838109da3b746d78dad08121afa007c001001636cc6cf8d2f01e605cc0c8807f1e4a36ec007841f089211046dc8db50d6603742b680690156335c0268145035636c42768edd1b5e40d46d6400f9e4a36ec6978001001636cc0248d9f02e6014484b807919ae008406783cb1b6e0514062801508bd002e22380530dfe08f48b7400781ee3c940028c51002203dc4658dbb061203dc0028c51009e000400888cb00f2042c09a814709fe13ec6de84490006054c6dc841d0de615b42eb873520362b3a002c07302a216b469780f7011a36ec0028007028e051484d8245018a367c7b8884f083636cc6db843d0a1e0ee46dc4007800a01cc0468dbb02a234bc2d680f701aa36d40038d9f0016003c02084d309ca0c246d9906d007e0f24008812905a2015466b817507960fac2378db7098636e2020c0110259003e0d5874e801701cc0f2400780e6426c2d6400580e6054469785ad05c20612000c0ad0162001431c800119ae0384628807702e205441618d2f05b201541754001800e36ec1bb8db90ada11f421680cb00fa003c25287770eea1dec36b870b001607240498001008600e40548da718a208f46d782ad012d002e0208d2f00d602c40b88175001501061bb8db9000e36ec2b6847d085a032c0208179015636cc0488e9d0125024603583771b7202d423590911b6d01ae03b806b1b3e02440ba8cd68123001c002806b0612367c03b817102e634bc07d82db026101ae00280b105c201ac66b80e1058501ae002807702e20d846d6808106ba36c414680071b76068c048806b18a102461bb8db9000e36ec23e842d0072036203bc07719ae0ddc6dc80071b7611f4002842d019602c42b680951b6202446b380ab014e36ca055c46f1d3a3d1a04ac0071b760ddc6dc8005016202540e483ad1b5e039c2d68101028902560038dbb06ee36e42168c6b0e1901de1bb8db9000e36ec23e8005019602c407080e318a236bc0318077012236c41d6828703921c243f1809481230404194814a80ef03842d6400787b6024400280e119ae001c035c1791a5e013c057400780ee36cc1bb8db901c2335c23780e71b5e001409e842d1e8e1b5436f86f50efa1c7c6df806b046e0d740d28d67000e367a035c0e71b5e0244002863d0c7202c46d883bb075a26ec03583331ace04ec4d4409180ee36cc21683771b7205c40488d9f07b6039c0708daf19ae01142378f470dbe1df438f8dbf060a36c41dd83ad050e22fc58d871708f611046da409187b605c403b8db3085a0ddc6dc80cb01ce03846d78cd708de3d1c07686dd0dbe1cbc3be871f1b7e0c147b08db080ef001409e842d06ee36e4065830d18a2039c07080531b5e335c03e9133088e36d4034847b031e02ac03b8d2f0306010407680910daa02cc3d38db105120b946df40ab861a314402980e119ae063c22380e7000a10b40d082370156359a0d0cdaf1b620eec7a2418f800a05c40ba81791b3e34bc16d84e5229104f60ca81931b6208dc6b340ed800a18f431c863f04c626846d640ab800a029e0a68d2f00ef004407d83c0801f0ddc2388db8801712146cf400580160ddc6dc80cb00ee36d4034847b01da335c1ed80051b6611bc022800f1b6236f42d487790eee3bd43b686d7014e04f42bc850d0349003e0738daf00fa10b41bb8db901960a1c0ca86e0800b0f6c0738daf01da335c03e83771b7201dc6da847b00d2002c06580b500a6111c002846b1b6e0f544e0818f07fe14346cf84e5032234bc262800f0df636fc05584690e2100161ed80e701da335c03b8db500160ddc00281598d46189a002c3771b7211ec21680cb01621fbc819856b0a1a12943bb86f70eda1b5c09e872d1a8600146db8d2f0a4a0df47948d9f1092056209ec0cb0162350c049872d089503b600580e1011902ce1c083ad033a0eec45e408d8696314203bc07704ce335a03bc00b226636cc21683771b72032c23780771b5e039c628808d1de636fc059884f0cae36da059cdb306ee36e42378dbd001610b406580b11f7e16bc2908db708f212942b587ef05ea42bc30786970a1a148c03083351b3e2e6c8418afb07e204f46b3408d8eee1b5c1e982fc80ef002c1bb808d016a)))) (q (q (q (ReplayFast.packedGroup 6 0xb5c01790750b2210bc2c2830a805f029c00d86af000a007c83c802700b600442bd85370cf6002c1f28e8120d6021c2f38aa9005e2e4a043c345179a00be48282cd0f3605ba013c0a700221abc00f861f005e001483c801b0af614dc3b4812d001600e40139244805f2e3c20640279aaa35442198c28803f3fec00f8027014e006c02d897f03720bc2013c00b0a0d007e00585070072029c1c48005004e326c637801f005a12dc00d8011001614dc93f811f1ef2027c6488c11010e108c64485d912fe30a40178179122d021e4e88b630372023c590862d1481009e053800b0036007c1c48151004e27440dc8b210aee3a1a013c4310856141c93f8f791c3e17646a4401f814e0e2425b801b0072001435780871c7632740cb80631ff6007c49a86bb058e01dc0518def1bca343c13180d114ba1524532401f803e029c1c480871ff6001471d84b7003600441a886bb014602cc68783a7004d021e053801b1ff615dc02d81b91d0e0bc202dca0113e2113c4ed402f874e0d4200fc039014e0e2400d8011001631d470181511a7e3fec168847519f216d47bc8df9023611b45b1401b8382080c00d8005014e007c17c80a4803f002c295401b8072029c03081c103da004400580050d5e211c00f802f2416006c08582d100b604a418580f70b6a02e433480930fae1cd42e088e905e610944258ac08037007c017920b0036002c053801112fe211c0e0913703da018433487d70e6a021c048402f803625fc017409180c202e400682f3067100be2c0805320ea006c00586af07fe00bc163900b1d92182430384b7012e032200fc00b044e006c053803920163b241a1801f01521744326408794aa045445a401b8016211c35781c1014e02340088005014a006c02d812d05ee04a429b802b099603e47118721003e12bc048401b8016211c05380a50d5e0704046803900c2001400d8e23095e12dc2dd91710cbe024200dc6af0cf614dc744823b003634fa029d2570b2500e600580050d5e1c1c2c985970b0a014c72e86c307fd009e48b85a7011e16da005c0050d5e12c428090790fa613ec459841f014e004449a8ead23ba04b403b86fd00360034005807d0b9e08ec120823506a216142c09081004e0ac405983df074e03bc04380cd007200ec74886cb1a9e3554696903b1a61021e6168c1904ca3072005cd3d1a7634fc3e880610015006e00880a71075001605386af126a001445987d323ba127c14e80770036185483a81e707e602ec05b81a9035e0fe200dc0050fa60aac459829d093e1abc6ce84fb0022029c5d985550ab613644188501010e006c015802f010a04bc0578fa1030608bc0f6823b101202ac6de40bb81ae02ec2b4400581b21abc2b9861f093e189c05384fd000a012c11d8f2724fa156c2a640d98d5e15cc31382c90c3e029c06c855b015e085c35786270c3e127c2ad8655057e3b240538bb31ff638fc05280b281b324d431382bf00ee187c24f871b1e4e06a40d7910920ea08bc899887106d5035e8198f43042502e678b92730fad02ce016885d107225e4486853312a502be05384d903823ad2054c0b901761852053c40f014e1abc3138577014e1abc3108dc90c4e12dc2c185910fa6417c33e80a90bca07a41a9835706b202bc32080b301ae467c724867122dd035e25b83b7070a19940d8894506620c9412440b38d5e029c7a540af8c920f5a054c0a70d5e18846e48627096e0edc2c184f10b221f4c1878fed23620fbc0d38e8a814f160c6e480a7015222cc2c884b1011610fc2988e2305920862054c0a9014e160c1878fed0a6e0eca054c40f014e160c6e48fe70b220c3c8b98fed042e08f40998353070e16ac1aa84c70612035c79f82e50c821a1c19785d91841029e6e490130c02195452390130c02160c2c88f711fce017c1f285e504d602246e4823d042e08bc0f681e90c3617fc2f682ab00223614053850109f6222c096800101561da44c086bd0d923ac429f87d70c3a1e0414f80a90d7102ae0068d3f0c6634e43738d3681531b243e5854b14a1029e30085830b223dc420c85ff1fce02240f685830b22029c33384fd0ed6086c0068d3f1d2218ca053cfe70b06164402f81e91b92141c93f813309be13942a882c506b204240a08362812f0e4486040958af21f02049cd93029e325a048c1e123c902360ed8076801f020c240800e80ef1d1c12e407383860ad2035cd250b3e3462034c111021e29ea032c4290e7a38442158c7e80ab160c0db81fb041a373422d8036809b18ec2c784e68097196c83a91090cea2bd43144049887218a201fc04b007e015459b403f8096013401f81b913c100fe5de803f0d52012a01fc03f14a60dfc0088aaf059e04ec0248bc707061d0485f8bba809301240254055807e09cc529404da3522c02025cbc500962c0401f8a5300222abc02a89e703da07540268bc500aa0044557804b1602279c0f688250149015601f8a53009f080c189404d807e294c101804b178a00fc52981d5086a0292025d21d178a00fc52986130c4a2f1c1c086a50bda1e7a024cbb52439010e4028814808314d4086403f8bd62e32010c6c7054e049200bcd4502f23402009c0b703520f1401b400f8f9e0674393400b8ef21ebc2e5400791f2189a002d14109d61aa4857849f04223c9a000c001000a31440038d67029a) (ReplayFast.packedGroup 6 0xefc098807f00fa02046688cef006a016a099c07d0b3a167c68485db0f5104c6041807d1a06336a094c12910b604be2f5890a8253242c2f3808712ed047e89686a700220db41c9868b1276047c41b816523a615bc808815f06ce1a6c37885db0581047e448807f00fa246c4448926823b0b9c7238155089a1d1208dc2c506d1044e1c790c0822306fc403410d8f66276a083c5e10f3a1792034c069135a04544cb41038cc20dc474a839f17f2469c0d4837b0d35017602e832a82030adc6e340ffa03e029207dc5f7049a14d45d940918d62024494e40f7800619ba037c06f0051012632d86710b16106200bc6a920ea0844024801681eb1c3c75340a78bfa029a043cdc9010d03ce2c681ea81e3058c8f540d384ea034a076c37f04a1039e80186ba81bf0b8402a849481bb001428540d981ae001435540d781ae03647f38203143a17ac57240d98d7623ba06bc29111d903460018f1680d71aa4801879b040635a403540cd84d6188423f86268173066405c40bb8926059a05cd04709121fe2059c0b3015f1ffc027c04f15960664049404f815e024c02780b9159e3fac03040b9809e42bc3508599012607648aa8203057e0d6c102404f815e013c56785990126080c80182bf0b421aa41ad925a809f013c04940af8b322a3c0578ad101722b3c73987d51ca202ec54091790bda024c3cf80a4817748042cc80b9015e2b3c73987e10ea21f547288ad1151e024c12f8881110a02ec3528ec3075e17c42f98112817708e404940b9815e024c35485a1057e189c249828a815f02cc2cc80b9017602bc54d40bb8172107c05986590d46024c2cc91f1054a080c8aa82bf040902e68d480b3812606d456740af9576024c8f886a10cb2107c12f8a81054a258c09d8d71040645546b284470886311c0838d98814f196c3548e4315cd028e08e8846813f407c4234097915e284a049ca130bd62a92048c58306061d8c14a408780aa0752035c6a90d760afc1ad88f680c730342118c0e80b7170c68a404b845248b201cc659073e0b8401c8ea1067a160c3fd4039a3d20e7c17087e702060aa200fc2230d75005e2c0865b0b2641d4354875f04620842002c00500721f4c258928f003e44242c090750872005c31b822f0b79005e0028531002d00e600285310036005e00b85270aa6155c94586af0caa3d2a013ce5d00a2165a00bd173002d007e0028531014e1abc2bd85531e4d006e26383d6802f001429880a7245246ac711400b8692078405240058016006c02584fd00361a44357801b003e164c00b800b0042009c0538b8f00a602441ff83c700c6016c3338039000a00442da808700d617143d6875d012610ac6148c2d0f8a3052049c4010b8e2bac09d848280d7167c035814f1835021e060842b1852306c2cf80928043467c01040278016006c00b801f00a600e404880970096018c02d80c1085641ac3578087004d025e02d8097080a009e005801b009600440134097801600447fd821a80c7007c0298017003600e4005806309fa16ec048ce81028e1a4c32e831880971abc025405b8036002c357805b009713f4025405b80361a44005801b00721abc382806309fa016c00b8e81028e0242031c017001600442da405b8072006c357800b0e0a005c27e8c271d021a440a38d8e803f005c00d800b09fa3a0400f8691028d007e00f8017003613f431e800b0c6a3ee402c86af0b0a4a4c2c084770b0e199c01c8005014e16ec02d800d1e5e1f346168c1509de024c2cf859b1836018c618409397ba2f442278b9680b700e42c0800b08ee016c048c15105f5016e0a886af001600e400d85870b02005c27e8585252616ec02d80878b3e166c0a68c49186a018e153919f0459016e00d801109fa1604013cffb09d1007e00d800b0d5e18d433a8011002e13f431e8fb900b23a042c292930b0211dc0538b8f0cce00e40028027003e16ea013c0591f6a051484d8143028e48842559181064217444fc84e91aa630a46a08d5700c603c200fcfb5003e009c215803b1d1a172a013c14f1b19007e614814d1881005e00d8005014e16441f184fd0022007c25784b7004e005c8a591811ff604b41d18831019220246aa401780361a448aa86af0036165c83a85910c6a19d40058011003e08ec31080a70ba205242579251004e13f41f187050cce00e42b58b5300b63fec09685bb0976021c2d18017084610c46484087825a086c0068e911851016e70b8c7d04f63a4467d40278036164431a907722aa1abc00d859720ea164431a86750016004400f823b0c4212bc27e857d0e0a07b401c80a7233e009c2f6925100b6021c04885e716160de45824091a3160b3c39987390f0a02440fe86c1239647843288bca81230f0c53a4087868a113c5648a8d1532021c53f405b80b629e45558a891526021e1c1827a80b7016c578837915e5016e8c582cf0e661ce43c2805b078619440fe86c080b72e748548b94804f1abc00d85970b2218d433a80270056007c25b823b0c4200148c0802f87461362013c6af0036165c83a85910c6a19d4008823b0c4213f42c385850c7a00e40539027040e07748cf864501520b542dd401f8036002c3578591002213f405383e320ea1c142cb81ed007200143139079085e085c096821b0182172454981c716b5006e01c800b014e1abc00d801f004e)) (q (ReplayFast.packedGroup 6 0x7b42c7805f05e60bb48c5810b059a0fd404d8003226e14ec1b990c5030e159c1af81068007005400183f707ea015c041807d0122343c67c8e6d218e00d4191885880c3145c429405b80ae1cd402cc1d503da0bb416680870929015602a80e111f6020c03f87931fae01f40f680110e6a1c0c43788ff1fe60bcc34a881680ab005402c80550382020c03f87931fae1cd4381807d03da17ac4298011107e3fcc17986951005015607081ed0e6a1c0c02b8061002201548c58ff101f501563c9805700f6015402d406180ae01ec06f40598e6a015c00a807b038207b42f58851002221d48c580df1149015e00a804b0756029402c807f00ae25f406887d705c21e4c030807b0106070400289610a2a06fc4a5883302ca01d42a7929d1b4a0c7c13b4059802a018402c87b70fb219ba02cc05700b20efc00a804b075602943318061010601f40408581221208ac17080710c5e379468782711fc501c62c0805320ea442400a804b07560294331806100f6020c04082e10e420f6436c84550f2e076c6f24059810602048b085e71221015e00a804b075602941cf80f3077e01643eb87b5002a012c1d580a50cc200140eb92a10aea17b40e6807100ae20ca038c083010201c2079c01500960eac89480a481c3070400a4091810601f40408d0f186633ba025c04b0022024205fc005203e14f2048c015071a06d4070858301221ac483d807f00fa020405f80f322e603f4083851f199503f607985db201503ce00a8091017e07042c18a470bbe0efc44b8f9902623b2421b8f6a81c3005435880e101e602340e040fb80fe01f44068ff3114903ce00a8061010602046f240e1a2e61e5a038c57f0ba9016e03f808310ea3f5c43f4059802a0184337404b802a07040f680590fae00444338015232a012a02cc8c30e6a179c46c80590bd6211202cc015038207b403d801110ce462c06f8898809719bc0018898802b01640028015009606e4468401580b20054002882a80b3005402581bb038a204202bc1bf12c1005600a805912ee015c7f8885a80b300542f3890a80af04bc00ac04b2056047c2e98015038a250a00ac01100b6015c00a86a100b6066c0948058802b005400885d3023e01c4079805b023e174c008801500e2026c070885f0bd62442038c943115a21fc4ab8071059e1dc449640e187060382079c07f010625ac45885191261038603f80830a2a3c54946409b908217ac44f4071915a0e0c4ab405990a217ac47d4057907e17ac437401580ae0b8432e8015010601f4099805906e6026a02cc07f010603ec02b82e10cba005684391b70ba6016c01480150bba13448f4405780ae005412c82e10cba174c02d802906e601ec00e80330ace0e740b0807b00fe020c02c8673019234a425580e102a2312a02cc161003a02d42df40578ba6015c1a3807f010601f46d18cf702ba056a02bc05b0052005412d82e10cba174c03d90870bba47a407e812309a1005602d85d3068e0b841b9836902c2062c014808300fa02046eb8ce30df2376c02b807100b20052038c08105c219740418dd7210e01ec079803680af020403e8ce300ae3cdc038896b1286152c498411f80b621142f588c281f70d1c6d1409b83023fe2038c56d1bb1016e095809b0276016c32c9205240e19cc12b80fb06ba1c5202dc13b00e204ac04d807d010204f402d8139023e1c54676835d026a118433987eb0cba44ba09ac09b00fa00341bf8081091a1b14675818d068215b429d803f022a02ba08fc35f0305016e04d812b027604f472f807d00e2003407d83e3171e118c230811f07c2126409a91e9030604fc1b0862f0cb60efc724805b1776045400887da827f01f40408cf119da1a0467240fb80f61fac12b87bd0e2a126407d413d80fe01f40408bb3180e095c665413b813601f4038812b06fe020c0408ce909560d7c12b815d19f6266c09d818d026a04f413e8d0c827b020c03e86811a22124c685856d1206179c4b0413b813601f404184ab010233a41af8cfb02ba04ac03d85651a1a0a1409a8cf3075a23342a188d080e3026c038813b095504ce1a38cf680e304ac04d837f0266481403883e308c60f848f486c5027606247b1853b22ed04ee0bf85f680e301ec12b886d00e21c52099c07b08c21fac12b871501f70574142409b82661aa46b4809b00fe020c0408ff1041603ec6d0827104da0d6c93e41359222179c7f8897c82671aa40c088b6823f293401284c908c5016e66e8d130b4a3412025c005023e016c02589510022224409489270376403441b404b802204d409d804b027a13fc099413d810601fc0258e470a2a140c49f82d30376208a025c6ad0f2a1e340dd912b077e04fc09e8083098215040258ebb21ee227209fc08309fe245487b804b114904f648a819b104504ee094808321ee21ec0258862826b24b443f813512321ab40dd90f3104d04d685487870e7643dc59488ac826701fc0418fd71c8e245208fc05b12ca250c498807f21ee047c458865923de14fc4bd411f92d643dc458811f126104a608a9014823f01fc2a5897a80b7047c094801121ee1ab402d8763026606ec41e88071046483c406413380fe01f405788b102f620aa02dc36d0d5a016c48d803e80b70db4356891b03761d8c40e4035877e01fc03e808100b604cc6648cd519b200d42cd8ce080b7) (ReplayFast.packedGroup 6 0x14010867101763f9c03a850280431aa41248021049502ee354862708861884249806b000a1bbc30a80af8072140a056c5cb0f5e3a4439581950f9e033c63482a118cd02a667e8c811d22386a053c7a302ee13ca051c0110017028c0028371003e002c7178c3b033245543f882bf0406094c13f80a90bd2029a054c49101da1c02053c3710699028e31e9152813702e40cc806b0fe20afc1018e4905b9024e38984a28017002c8a94035a35e034a005c0e70c7a002c1b8926b0b0a47c4100840880170dc431e926b000a00d4073819b0016007435b85028017007c005803501ce066c2c080c5018e0dc431e926b0ab205841b480cd24fa20148d24035800a1aa42848005040607d4282400b86e218f493585810c6a18ec126801f23e202e4002848f1242024c33b86a90a4e002c1428623006a0e6c4028508806b029401a400b891e49ac058839d001600d62fa80348127160400f83710c7a123c765401f86e21a8c00f91530c7a18d4935805501261a741d18255050a0564072915081270dc40028c3b0ac1013e02781a90425024635186210d36049c34c401f8d46007a046cdc90151021e0438203172e3f9c0464087810e2962046c5e717b9021e2f58b9680c7178c2d8405f80be02140318b3c810b06d410a80730149017e44d8005007e2cfc02f85471665017e02f8b3d010a2cfc3f486c9070217b43de876680bf017c801889a810b004454580851676029c59e910903da00f48ca8ade810b06648e34063976a017e59d806b2335008e5da8a550022008c0e280ae80470fb45da801100e6196402a91b50d520b3c02f85031b3a018c042802d0046491c40c88090f623554236800c80bf0b3c02f81ed0b2e0f943d0405f859e19fc17687390f0a07140d990ef173e0f9c02f4083800a01cc10a84f9074101f610a80730da101ee02a86a301921364310829b0d3501ce351919f000a00e4282406387be0cdc0644061833e119a01cc65f00c200e43518621203a3a4c6c1901d24f201fa030c07d0d46001493f8055007244e41fb81f510d62524351861b01d61a6c34c81af05360fbc40f85608073001401c850880bb085c071903d0b2d0156351860b105a3eaa022c3010b7610cc21382fb184d00e6351819b0d4642bc1b284ff080e085403d800500723fe448d84e109c6165c0468021047e44dc02292390162032c17a899b1e56020c2dd86e900ba065c0314045847642ba01cc0050d4601f427f90af042a0044800804509be21548dc807700ea015411a8241007201cc16480610c3e021c2dd407f80fe1562043c02d108601fe24e84d880ab164c1fe86a3000a48e431380ad01d21564188805511f901d61fe927f000a216411d82c5015a48e2022c07d002201ec800867b000a1a8c93f836509fe101c85782150b22165c8af863b009a47b47348f33004208fc11d8e79230603bc24e92390c4e07e411280cb01061ba402e819700c601fc0228ded1bc6098c68340458b82109403a80451825018e03184870856108c6298c610b3e0982031c0870122098c031843119fd02466f4843118cd021e63184311bbd020e374828f00ba020c6f08d0504c637aa041c42b0846323203ec659042a01ec33086d0800f164c002823d062a001a03dc07d00f619641fb8081800a142203ec3d107261a8c03d83f7000a1a743988ec880f70f4410a800500f6457c03e407580ce109424383c918ca30940e9807480ff371425e8c5a80fb1f1c31c81ca80f7030c06383970c1a0cea01ec227033204dc89c803d01ee1f5c39a81c103da0bb4318878120ea0f9419f403d8b0200f480e8226807b004489481c10b02198c029803d148e293c20583bd1c6e022c0ed83270db100f607b800501661f5c3c0803d20ea1604029834500f61efc2f690c708723dda03dc5e7154100f656085fb156d000e001803c808f000c023407580063b6a038c0bf0cf901be0d381a92301018625c923522cd017e02d806100de010c5bd8bb516f2179c5af40438db6010c02f8ece808701d40218bf1002222d427f8a51000a01ec0e28bcf10ca01c4586407b968221940388ae080eb4124480404380ea1b6c35186b7008602c41d1816680eb1a8c080406f80f601d40028e8700de14f40e58635203901ee8968b7a80c3018476480612016018430d82a280eb1b6c2b890471aea07441cc80bb0d6d0186030841700da01c61cf8661000a087c0eb86db0aea1582036c2150149018600286a300da040c052405fa1223e6202dc05b17e6017c0f681c080bf016c5f9805f169a00445649195071a2c3a02fc05f037227ca02fc05b00be2564051405f80b62fcc0088ac90ee62f0202dcbd700b62f040088ac923522194587405b8d5213f45f581bb033627ca02bce090b3e37f202ac6a90cba0e7c8d3821f0aea266a027c49106dd012e83a8563227d0106002837302ca00a4266858300a60c0c08d4035883a37540ff4015908e269a001c01500061f5c07b803500061f5c00a8e4f115100d600187d71c9a0052001c011006a000c02a800500960054333807b0126017c0884035800601543c9805700960eac00a801111c6013c088804110f6047443f400380aa1e4c39a807f0106016c00180e103da0bcc176810b0c62009401a85eb0a2e23fa02fc37308c900d603f808300c1000e02d801500aa070439a805700f6))) (q (q (ReplayFast.packedGroup 6 0x160c7f68a46805b008c33c86770b06014c7cc8dc907e6223c49a83df0066349c2fe8eab1f9211640164033882617f43668033058a0c6a019c6790cee1ca43c5802da35e05b4015c39518760c743414023800600ac011929d0046004c015c1b50022114401180279fe2002a009c5830025008e00280030046009c5a28b4b0056008c0088a8d137a1eec02f8215203e016c0e0800903da3ac48ca87d70faa2b8439a878905da2d0401e8b190c623aec5a3402b80462d242f38b26804f009c0158be70bce2e7a015c02717d20bfc3368011004e02cc3eb873500b2093c5304027804e06fc4f840278056085402d80271d621f5c39a8059037e274c2f5898c8057004400591d4804f00440df899c80470e3401187ff01721142011c023038207b405c91951445008e00880b9142217ac55140198d6201c2004c0030032002447440198022002c004c009060e0362004c0270022035c00480190046231405c9195150d00260138215108e001404d8008804f160c2c981ed0046004406b91951155008e011838d000a2c845bf8027037e2742013c023004e00a410f8846804f008c47a80990145008e04d85951481008600283ce803b0074330826900d9007632c863522a60854539401785be19a2009c303052900264c281bf1479000e00880030a7e01ac3548667000a00248578bb5225a00e400980b70aba06a402380830086173c1ef802310f2017c08580f50a220e945444013800a01ac0048039225a196402a83ed0d52011c0418d9d0046032402f88c910ca21a2004c0030d5200140048e2f0fde38ac10940098012000c0d781ad035202dc49a86a9000a13fc1ef855f0116007401986cd242604b40099215121d002606280170006046427586a9000a12e4177925c800700848d482b9058e24d40358667002e08b40048027083e017401f85930b2e10e42238443228200dc8408e29005a00ac36280451c66384c64b8dcb032e000c6d4402d804e00b48c040458b961ebc3bc80450fa2324a022c5cb0e961b4c74880d51f82334a01fc02100d6009c02e841f00121aa4333823b047a19d431a8591087231b46ff8e9119e9009e3548021007e08ec33a86350b22009c7318639040e011c8d482b905920b1c49a806b006a19ec27087431fda05ac20883b6807f009c00880051fce181428140378c8e38d464a8e911a09009e02386a92352005c3828009126a008415c822d05920014281927900f2009c30d80370966052201bc0370532151418b823b0b2e13942dd814f007d00de88b8c94804f008416480050d52140c93c8079008e46a400b870500124504013823b1fce165c2e884e50292011406080d708e623aa013d1a900420b1c00b82c9000a1aa4281927900f21c14004806b0cea18d42c884e500ba308484d826f13ea01243b240098012008416391a9005a011c89781a7016e0ae438986c508020b2449a86a9000a009c93c927f03e6066c162803700f21ba408484e505de10ba013c009005a009a023c06b000a02ba016d1a9002e00841648935002201ac35481c3008e42bc32c8bb50d3208ec6c2824100ee165c1fd8bb500d6001403f8029005a21542dd404789fe46a401082c70d8a44bc05b81a707be00ac019801d126a0044010806b0d5208ec33a86370c6a48542c8812d011203c42d5929c80571aa47f3821d0b2d002649a80212352005c16482c700d61aa48c08009047636141208fe70b2e161401584ff08860fec05091411e4e077c8c085d10292023488f841f01f213dc33385bb0b961ebc3bc80470fa20c02023d1810cce02a4023800d1d2230b2023c0110d7a3c6c03483830bce017c08a8a88805701ac49a86a90042002411d8fe700ee361431e85970482460420082b92352005c11682c9058e199c002850324f21394050808b0e4600ac0cd836b12ea1ba4022861b00ae3754043840300c636ac6cd8d5b008e374a031c401085600fa02bc401053216ec21584f4807f13d414c90e28057100401f80650c361a7c0318299005500fe23980a88013008435486750c6a014c00289352352164c11e803f0012140c0a3888d12b500fe01086a90cea18d42c9823d0b22014c20091a9058e01ac00284ff09ca30840a4826f09661064374402b990210ac70d400980561aa433a86350b2200842c9823d03da014c49a82b92352005c11682c9058e0044155806b000a009c22180a1011613dc09684011842426c00080ab0526054402b859f0011009e002850280431aa43138021089203a4013403b829a35ea007cd351a6634e40078d36804300843548627087a188424989bf20ea106a010d1a90d52189c3108d1700420d3c01d9173007e46ac2ff86a9000a48e48e7808a807f1aa43138443065900ee3548d1700d601d47cc929d0d5202ec27f8d830c4246a468b8935004201d42c8863d0c76004490d85970ce204b401d89630b7600b432284d900de042201dc0bb09fe1aa468b8021069e001401f86a92352345c01080751f32165c3108627069e02ec20f84ff00d62d4c24992510ba2052430a8281002204b401d8005094217b433385bb015a003405382ae80770044096800500d60d3c333803f097616ec06d85cb0f5e1d2c39586d3056600ec0e28c23022a025a05dc6a91a2e01d47cc862100d60014281803924b500fe02f81c5007d01d635486270886) (ReplayFast.packedGroup 5 0x189c800820907261b8c8f782cb1c5a013a017c01f041224d414b87c72002001401486a30c4e0b2401b802f0092013c1b5402f8d461a64017869c803f007c01dc00503de028a00fc01f0546014200fc01f0c3602dc00e8090803f0fb401e801f007500f61c28ecf01d6194a01dc003001100de0028003007600dc0df803c80a3000c03e404d83c60a92025c0030dda41240224047808e1fc2024c3a3003a01ea013c20b004d011e12b804581460022000c0010219010e000827880830004315403f8002224a01ec001107100ee0008966806f000446e403580022e4a019c00115f500c60008aa8805b00045cd402b80022cba012c0011755008e00089da804300044ca401b8002295a00cc00114d5005e0008a34802b0004514401380022972007c001142d003605c800994e600060e0800503da06d400480210002021407b87d70e6a003c00985911f32009431e804d004619ec22b800d05da29a43188512802700841fb8876801f000407b87d70e6a00840f6801102160bcc006901f0b6a3e62006c1b509a90006004802101fe0002004c36d04d20084358838d058e3b24805900d000212b448d91390032044c30a40078082004a000c66701ba06d400680a50cce00547c680391fce3e6401585830e6e24d43b081ed24fe49e44238011000a00240cf80010832019c11e800700a23dd4016801b016202d48e7881301260aec22e8485001e00ec00b80b3232a235a00bc54309e500567f38f990056160c01c800509661bbc1d4808b2026185c30d800700c1003611980390cce211c41281ed0022003401880170376005200bd19511a9003601c882503da3b2404e83ab000a02cc15e803116262eb4536810f0c96462c047873b001a1f84272801680630b1c35883b5218100ae0fb8207148e17f48b9838b22ae0494736802b009500b6011802d003700cc00d84590c22404a00dc01b1b920f7c0018f9900360fdc019802103fe007433b858300a6372401884cf0db20b8c08287610a523dc4346809480673e6400d83f31fce160c01985e103b6177c22c8dc90b06014c33c86771f32001401a82c5072900ce33b858300a63e640198935000a18040de803480673e6400d83f30cf2160c0298fe701163dfc0ed84b4803724d400d80330cf219dc2c180531f3237241c580bd02423dfc29681a9076e0d7c0db83610d1247ca019c5830cee00cc7cc8053006200d2019c6a31f323a0400d8037000a06f40458032806f11641ba40338cee37242c190130a5a04140b483b70d12202a016c023005a160c019927f00a608847f38dc9126a0774015c6790cee372416291af02da083c639802a8067)) (q (ReplayFast.packedGroup 3 0x17ac00b4001800200740048021000a00a40028025037e008a003c00d0002407c04040018022011c00280010bd6006400d800f000e010c009916d002a0e3400f4001800e00440078005006a009c000838d005a45b40194027806a045c0114007804e00740178007253900be77b86ea805317ac020400ba006002a010c003013d003e010800f0bd600c2010c045007e160c2c980df0135007e01081bf002d007601d801d003e1a8c017863d0c4e23e4351801f0c4e0b2401e804b00e600bc31f804d05d2001410480290092091c01c8c21104200dc03d4039802200e45c54049805e1a8c00f86270c7a361201ec6a3003e) (ReplayFast.packedGroup 0 0xc008800b000e000401580070002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27724 : (runProg 6 (evenMask 217) (s27724,get4 s27724 0) p27724).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z444 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4425 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h16 h28 h30 h46 h54 h64 h76 h84 h93 h102 h107 h108 h114 h116 h120
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u80 := (R u16 Z758 16)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27724 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3967,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u84 Z902 84),Z5052,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1765,Z5868,Z1765,Z1765⟩,⟨(R u120 Z2854 120),(R Z7753 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4285,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,Z5320,Z1129,Z1129⟩,⟨(R u7 Z1990 7),Z6853,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3231⟩,⟨⟨(R u65 Z427 65),(R Z4524 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1337 u122 122),Z5466,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u108 Z2285 108),Z7010,(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3451⟩,⟨⟨Z687,Z4921,Z687,Z687⟩,⟨Z1553,Z5692,Z1553,Z1553⟩,⟨(R u121 (R u114 Z2535 114) 121),Z7258,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z23 65),(R Z4086 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),Z5212,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1819,(R Z6738 u28 28),Z1819,Z1819⟩,⟨(R u120 (R (R Z2926 u116 116) u118 118) 120),Z7798,(R u120 (R (R Z2926 u116 116) u118 118) 120),(R u120 (R (R Z2926 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4328 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u71 Z1169 71),(R (R Z5364 u102 102) u107 107),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2030,(R Z6876 u116 116),Z2030,Z2030⟩,(R u126 Z3291 126)⟩,⟨⟨Z483,Z4574,Z483,Z483⟩,⟨Z1375,Z5596,Z1375,Z1375⟩,⟨Z2332,Z7048,Z2332,Z2332⟩,Z3519⟩,⟨⟨(R u7 Z723 7),Z4947,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1594 93),(R Z5728 u102 102),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2625,Z7337,Z2625,Z2625⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4195,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1013 84),Z5256,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u108 Z1853 108),Z6758,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7846 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4426 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1222,(R Z5389 u107 107),Z1222,Z1222⟩,⟨(R u57 Z2095 57),Z6900,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3327⟩,⟨⟨Z531,Z4622,Z531,Z531⟩,⟨Z1424,(R Z5617 u107 107),Z1424,Z1424⟩,⟨Z2402,Z7139,Z2402,Z2402⟩,Z3575⟩,⟨⟨(R u16 (R u12 Z775 12) 16),Z4986,(R u16 (R u12 Z775 12) 16),(R u16 (R u12 Z775 12) 16)⟩,⟨(R Z1656 u80 80),Z5767,(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2665,Z7598,Z2665,Z2665⟩,Z3822⟩⟩,⟨⟨⟨Z88,Z4254,Z88,Z88⟩,⟨Z1077,Z5285,Z1077,Z1077⟩,⟨(R Z1921 u102 102),Z6821,(R Z1921 u102 102),(R Z1921 u102 102)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u71 Z361 71),(R Z4470 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5435,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u108 Z2173 108),Z6970,(R u108 Z2173 108),(R u108 Z2173 108)⟩,Z3382⟩,⟨⟨(R u93 Z631 93),Z4659,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1490 93),(R Z5659 u102 102),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2449 u107 107),Z7202,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3645⟩,⟨⟨(R u65 Z849 65),Z5014,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1703 65),(R Z5812 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2767 u118 118) u125 125),Z7670,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z4060,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,Z5196,Z907,Z907⟩,⟨Z1782,Z6715,Z1782,Z1782⟩,⟨(R u120 Z2858 120),(R (R Z7766 u28 28) u116 116),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4295,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5341 u102 102),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u7 Z1996 7),Z6857,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3243⟩,⟨⟨Z436,(R Z4546 u102 102),Z436,Z436⟩,⟨Z1352,(R Z5476 u107 107),Z1352,Z1352⟩,⟨(R u108 (R (R Z2293 u76 76) u107 107) 108),Z7021,(R u108 (R (R Z2293 u76 76) u107 107) 108),(R u108 (R (R Z2293 u76 76) u107 107) 108)⟩,Z3469⟩,⟨⟨(R Z702 u80 80),Z4927,(R Z702 u80 80),(R Z702 u80 80)⟩,⟨(R Z1574 u29 29),(R (R Z5708 u102 102) u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u121 Z2544 121),Z7269,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3716⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4094,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,Z5220,Z958,Z958⟩,⟨Z1825,Z6742,Z1825,Z1825⟩,⟨(R u57 Z2939 57),Z7818,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4335 u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1175 71),(R Z5371 u102 102),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2055 u56 56),Z6887,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u126 (R u120 Z3301 120) 126)⟩,⟨⟨(R Z487 u76 76),Z4586,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1379,(R Z5601 u102 102),Z1379,Z1379⟩,⟨(R Z2344 u125 125),Z7062,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3546⟩,⟨⟨(R u71 Z746 71),Z4953,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1604,(R Z5734 u102 102),Z1604,Z1604⟩,⟨Z2651,(R Z7550 u116 116),Z2651,Z2651⟩,Z3784⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4209 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z5261 u102 102),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u108 Z1862 108),Z6763,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z333 71),(R Z4436 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u120 (R u84 Z1227 84) 120),Z5396,(R u120 (R u84 Z1227 84) 120),(R u120 (R u84 Z1227 84) 120)⟩,⟨(R u121 Z2117 121),Z6919,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3341⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4634,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R u84 Z1431 84),Z5628,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2412,Z7152,Z2412,Z2412⟩,Z3611⟩,⟨⟨(R u16 Z782 16),Z4992,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u1 Z1663 1),Z5781,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2691 u20 20) u56 56),Z7615,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z3833⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4264,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u54 Z1089 54),Z5294,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u54 Z1927 54),Z6833,(R u54 Z1927 54),(R u54 Z1927 54)⟩,(R (R (R Z3092 u44 44) u58 58) u64 64)⟩,⟨⟨(R u71 Z367 71),Z4482,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5445 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2200,Z6976,Z2200,Z2200⟩,Z3388⟩,⟨⟨Z638,Z4670,Z638,Z638⟩,⟨(R (R u93 Z1498 93) u125 125),Z5671,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R Z2453 u107 107),Z7219,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3656⟩,⟨⟨(R u65 Z856 65),Z5020,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1730,Z5821,Z1730,Z1730⟩,⟨(R u62 (R u54 Z2781 54) 62),Z7705,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4071,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,Z5200,Z917,Z917⟩,⟨Z1791,Z6725,Z1791,Z1791⟩,⟨Z2865,Z7777,Z2865,Z2865⟩⟩,⟨⟨Z268,Z4307,Z268,Z268⟩,⟨(R u7 Z1146 7),Z5348,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2012 71),Z6863,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3254⟩,⟨⟨(R u12 Z453 12),(R Z4551 u102 102),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1363 u28 28),Z5490,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7026,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3489⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z4932,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨(R u93 Z1582 93),(R Z5713 u102 102),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),Z7275,(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2607 114) u116 116) u118 118) u122 122)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4106,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z998 84),Z5240,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1834,Z6747,Z1834,Z1834⟩,⟨(R u57 Z2947 57),Z7824,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4343,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5377,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨(R u120 Z2073 120),(R Z6891 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u126 (R u120 Z3305 120) 126)⟩,⟨⟨Z491,(R Z4595 u107 107),Z491,Z491⟩,⟨Z1387,(R Z5607 u102 102),Z1387,Z1387⟩,⟨(R u126 Z2377 126),(R Z7105 u116 116),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3551⟩,⟨⟨(R Z754 u80 80),Z4959,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1633,(R Z5745 u102 102),Z1633,Z1633⟩,⟨Z2657,(R Z7588 u28 28),Z2657,Z2657⟩,Z3799⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4215,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1049 u29 29),Z5269,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1893,(R Z6808 u28 28),Z1893,Z1893⟩,(R u57 Z3031 57)⟩,⟨⟨(R u7 Z337 7),Z4443,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1244 57),Z5402,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2131 u107 107),(R Z6930 u116 116),(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3357⟩,⟨⟨(R u16 (R u12 Z557 12) 16),Z4643,(R u16 (R u12 Z557 12) 16),(R u16 (R u12 Z557 12) 16)⟩,⟨(R Z1443 u76 76),Z5634,(R Z1443 u76 76),(R Z1443 u76 76)⟩,⟨Z2427,Z7158,Z2427,Z2427⟩,Z3619⟩,⟨⟨(R u1 Z819 1),Z5000,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u1 Z1675 1),(R Z5791 u107 107),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u54 Z2729 54),Z7624,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z3841⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4272 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1108,Z5305,Z1108,Z1108⟩,⟨(R u54 Z1940 54),(R Z6843 u28 28),(R u54 Z1940 54),(R u54 Z1940 54)⟩,(R u108 Z3107 108)⟩,⟨⟨(R u1 Z389 1),Z4498,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5454 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2209,Z6981,Z2209,Z2209⟩,Z3430⟩,⟨⟨Z652,Z4703,Z652,Z652⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5676 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u108 Z2481 108),(R Z7225 u116 116),(R u108 Z2481 108),(R u108 Z2481 108)⟩,Z3670⟩,⟨⟨(R (R Z887 u20 20) u50 50),Z5034,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1740,Z5833,Z1740,Z1740⟩,⟨Z2842,(R Z7734 u28 28),Z2842,Z2842⟩,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4080 u102 102),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z940 u20 20),Z5207,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1815 u107 107),Z6734,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u120 Z2913 120),(R Z7789 u116 116),(R u120 Z2913 120),(R u120 Z2913 120)⟩⟩,⟨⟨Z287,Z4319,Z287,Z287⟩,⟨(R u71 Z1161 71),Z5355,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u71 Z2019 71),Z6868,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R Z3258 u125 125)⟩,⟨⟨Z460,Z4559,Z460,Z460⟩,⟨Z1370,Z5504,Z1370,Z1370⟩,⟨(R Z2321 u61 61),Z7040,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3500⟩,⟨⟨(R u7 Z716 7),Z4940,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1589,(R (R Z5721 u102 102) u107 107),Z1589,Z1589⟩,⟨Z2613,(R Z7285 u116 116),Z2613,Z2613⟩,Z3750⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4116,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1004 84),(R Z5249 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u108 Z1846 108),Z6753,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2957 121),Z7834,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u71 Z325 71),Z4366,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u120 (R u84 Z1215 84) 120),(R Z5382 u107 107),(R u120 (R u84 Z1215 84) 120),(R u120 (R u84 Z1215 84) 120)⟩,⟨(R Z2078 u102 102),Z6895,(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3319⟩,⟨⟨(R u12 Z499 12),(R Z4614 u107 107),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1391,Z5612,Z1391,Z1391⟩,⟨(R u126 Z2390 126),(R Z7131 u28 28),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3569⟩,⟨⟨(R u16 (R u12 Z770 12) 16),(R Z4980 u102 102),(R u16 (R u12 Z770 12) 16),(R u16 (R u12 Z770 12) 16)⟩,⟨Z1641,(R Z5752 u102 102),Z1641,Z1641⟩,⟨(R Z2661 u116 116),(R Z7592 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3806⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4246,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u93 Z1064 93),(R Z5280 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨Z1911,Z6815,Z1911,Z1911⟩,(R u121 Z3045 121)⟩,⟨⟨(R u7 Z341 7),Z4455,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1265 121),Z5413,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2160 u44 44) u58 58),Z6964,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,Z3375⟩,⟨⟨Z621,Z4648,Z621,Z621⟩,⟨(R u93 Z1481 93),Z5649,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2435,(R Z7165 u116 116),Z2435,Z2435⟩,Z3635⟩,⟨⟨(R u65 Z840 65),(R Z5008 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1695 65),(R Z5797 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2758,(R Z7647 u28 28),Z2758,Z2758⟩,Z3860⟩⟩,⟨⟨⟨(R Z189 u76 76),(R Z4278 u107 107),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R Z1125 u118 118),(R Z5316 u102 102),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1981 7),Z6848,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u65 Z418 65),(R Z4514 u102 102),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1325,(R Z5460 u102 102),Z1325,Z1325⟩,⟨(R Z2214 u44 44),(R (R Z6999 u28 28) u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3445⟩,⟨⟨(R u16 Z663 16),Z4716,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨(R u126 Z1542 126),Z5683,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u108 Z2497 108),(R Z7250 u28 28),(R u108 Z2497 108),(R u108 Z2497 108)⟩,Z3691⟩,⟨⟨Z895,Z5040,Z895,Z895⟩,⟨Z1753,Z5848,Z1753,Z1753⟩,⟨(R Z2850 u56 56),(R (R Z7746 u28 28) u116 116),(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3915⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4055,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u114 (R u84 Z903 84) 114),Z5053,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1767,Z5871,Z1767,Z1767⟩,⟨(R u120 Z2855 120),(R (R Z7757 u28 28) u116 116),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4286,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5322,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1992 7),(R Z6854 u116 116),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u65 Z428 65),(R Z4527 u102 102),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1338 u122 122),Z5468,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u108 (R (R Z2290 u76 76) u107 107) 108),Z7016,(R u108 (R (R Z2290 u76 76) u107 107) 108),(R u108 (R (R Z2290 u76 76) u107 107) 108)⟩,Z3452⟩,⟨⟨(R Z699 u80 80),Z4924,(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1560,Z5700,Z1560,Z1560⟩,⟨(R u121 (R u114 Z2538 114) 121),(R Z7263 u116 116),(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4087 u107 107),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z948 84),Z5214,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1821,Z6739,Z1821,Z1821⟩,⟨(R u120 (R (R Z2927 u116 116) u118 118) 120),(R Z7801 u116 116),(R u120 (R (R Z2927 u116 116) u118 118) 120),(R u120 (R (R Z2927 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z297 u102 102),Z4330,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u71 Z1171 71),(R Z5365 u102 102),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2041,(R Z6881 u116 116),Z2041,Z2041⟩,(R u126 (R u120 Z3292 120) 126)⟩,⟨⟨Z484,Z4576,Z484,Z484⟩,⟨Z1376,(R Z5598 u102 102),Z1376,Z1376⟩,⟨Z2334,Z7050,Z2334,Z2334⟩,Z3522⟩,⟨⟨(R u7 Z725 7),Z4948,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1595 93),(R Z5730 u102 102),(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2629,(R Z7356 u28 28),Z2629,Z2629⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4202,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5258 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 Z1855 108),Z6759,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z3018,(R Z7848 u116 116),Z3018,Z3018⟩⟩,⟨⟨(R u71 Z330 71),(R Z4427 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1223 120),Z5390,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u57 Z2097 57),Z6903,(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3333⟩,⟨⟨(R Z540 u76 76),Z4623,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u84 Z1425 84),(R Z5621 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2404,Z7145,Z2404,Z2404⟩,Z3579⟩,⟨⟨(R u16 (R u12 Z776 12) 16),Z4987,(R u16 (R u12 Z776 12) 16),(R u16 (R u12 Z776 12) 16)⟩,⟨(R Z1657 u80 80),Z5770,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2674,(R Z7603 u116 116),Z2674,Z2674⟩,Z3823⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4255,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1079,Z5288,Z1079,Z1079⟩,⟨(R Z1922 u102 102),Z6822,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u71 Z363 71),Z4474,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u121 Z1276 121),Z5439,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2175 108),(R Z6972 u28 28),(R u108 Z2175 108),(R u108 Z2175 108)⟩,Z3384⟩,⟨⟨Z632,Z4666,Z632,Z632⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z5661 u102 102),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2450 u107 107),Z7208,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3647⟩,⟨⟨(R u65 Z851 65),Z5016,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1704 65),(R Z5816 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7671 u116 116),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4062,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u114 Z908 114),(R Z5197 u102 102),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1787,Z6719,Z1787,Z1787⟩,⟨(R u120 Z2859 120),(R (R Z7768 u28 28) u116 116),(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4298,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5342,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u7 Z1997 7),Z6858,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3244⟩,⟨⟨Z440,(R Z4547 u102 102),Z440,Z440⟩,⟨Z1355,(R Z5477 u107 107),Z1355,Z1355⟩,⟨(R u108 (R Z2294 u76 76) 108),Z7022,(R u108 (R Z2294 u76 76) 108),(R u108 (R Z2294 u76 76) 108)⟩,Z3472⟩,⟨⟨Z703,(R Z4928 u107 107),Z703,Z703⟩,⟨(R Z1577 u29 29),(R Z5709 u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2550 121),(R Z7270 u116 116),(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4095,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,Z5221,Z961,Z961⟩,⟨Z1828,Z6743,Z1828,Z1828⟩,⟨(R u57 Z2940 57),Z7820,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4338,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1182,(R Z5372 u102 102),Z1182,Z1182⟩,⟨Z2061,Z6888,Z2061,Z2061⟩,(R u126 Z3302 126)⟩,⟨⟨(R Z488 u76 76),(R Z4590 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1384,(R Z5603 u102 102),Z1384,Z1384⟩,⟨(R Z2345 u125 125),(R Z7085 u28 28),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3547⟩,⟨⟨(R u71 Z748 71),(R Z4955 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1606,(R Z5736 u102 102),Z1606,Z1606⟩,⟨Z2652,(R Z7564 u116 116),Z2652,Z2652⟩,Z3789⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4210 u102 102),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5263 u102 102),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1867 u116 116),Z6773,(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u57 Z3022 57)⟩,⟨⟨Z334,Z4438,Z334,Z334⟩,⟨(R u120 Z1228 120),Z5398,(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u121 Z2119 121),Z6920,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3351⟩,⟨⟨(R Z545 u107 107),Z4635,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1433,Z5630,Z1433,Z1433⟩,⟨Z2413,Z7153,Z2413,Z2413⟩,Z3613⟩,⟨⟨Z811,(R Z4993 u107 107),Z811,Z811⟩,⟨(R u1 Z1666 1),Z5782,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R (R Z2692 u20 20) u50 50) u56 56),(R Z7616 u116 116),(R (R (R Z2692 u20 20) u50 50) u56 56),(R (R (R Z2692 u20 20) u50 50) u56 56)⟩,Z3835⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4266,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1103,Z5296,Z1103,Z1103⟩,⟨Z1928,(R Z6840 u28 28),Z1928,Z1928⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u71 Z370 71),Z4486,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1288,Z5449,Z1288,Z1288⟩,⟨Z2204,Z6977,Z2204,Z2204⟩,Z3390⟩,⟨⟨(R u93 Z641 93),Z4671,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5672 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2454,Z7220,Z2454,Z2454⟩,Z3661⟩,⟨⟨Z859,(R Z5025 u107 107),Z859,Z859⟩,⟨Z1734,Z5822,Z1734,Z1734⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7715,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z932,Z5201,Z932,Z932⟩,⟨Z1797,(R Z6729 u116 116),Z1797,Z1797⟩,⟨Z2866,(R Z7780 u116 116),Z2866,Z2866⟩⟩,⟨⟨Z269,Z4308,Z269,Z269⟩,⟨(R u7 Z1148 7),(R Z5352 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u71 Z2013 71),Z6864,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3255⟩,⟨⟨(R u12 Z455 12),(R Z4554 u107 107),(R u12 Z455 12),(R u12 Z455 12)⟩,⟨(R Z1364 u28 28),Z5493,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z7035,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3491⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z4933,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨(R u93 Z1583 93),(R Z5715 u102 102),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R Z7276 u116 116),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2608 114) u116 116) u118 118) u122 122)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4107,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z999 84),Z5243,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1837,Z6750,Z1837,Z1837⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7825 u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4350,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5378,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2074,Z6892,Z2074,Z2074⟩,(R u126 Z3306 126)⟩,⟨⟨(R Z492 u76 76),(R Z4602 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1388,(R Z5608 u107 107),Z1388,Z1388⟩,⟨(R u126 Z2380 126),(R Z7118 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3563⟩,⟨⟨(R u16 (R u12 Z764 12) 16),Z4962,(R u16 (R u12 Z764 12) 16),(R u16 (R u12 Z764 12) 16)⟩,⟨Z1634,(R Z5746 u102 102),Z1634,Z1634⟩,⟨Z2658,(R Z7589 u28 28),Z2658,Z2658⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4223,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u93 Z1051 93),Z5270,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1894,Z6810,Z1894,Z1894⟩,(R u57 Z3032 57)⟩,⟨⟨(R u7 Z338 7),Z4450,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u57 Z1245 57),Z5408,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2136,Z6952,Z2136,Z2136⟩,Z3359⟩,⟨⟨(R (R (R u12 Z570 12) u28 28) u44 44),Z4644,(R (R (R u12 Z570 12) u28 28) u44 44),(R (R (R u12 Z570 12) u28 28) u44 44)⟩,⟨(R u93 Z1475 93),Z5637,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2429,Z7160,Z2429,Z2429⟩,Z3620⟩,⟨⟨(R u1 Z823 1),(R Z5004 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1689 65),(R Z5792 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2735,(R Z7630 u116 116),Z2735,Z2735⟩,Z3854⟩⟩,⟨⟨⟨Z141,Z4274,Z141,Z141⟩,⟨Z1113,Z5308,Z1113,Z1113⟩,⟨(R u54 Z1943 54),(R Z6845 u28 28),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R u108 Z3116 108)⟩,⟨⟨(R u1 Z392 1),Z4506,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5455 u102 102) u107 107),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u44 44),Z6986,(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3433⟩,⟨⟨(R u16 Z653 16),Z4706,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5678 u107 107),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u108 Z2485 108),Z7241,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3672⟩,⟨⟨(R (R Z888 u20 20) u50 50),Z5035,(R (R Z888 u20 20) u50 50),(R (R Z888 u20 20) u50 50)⟩,⟨(R u114 Z1741 114),Z5837,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨Z2843,(R (R Z7739 u28 28) u116 116),Z2843,Z2843⟩,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4082,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z942 u20 20),Z5209,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1816 u107 107),Z6735,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R u120 Z2914 120),(R Z7794 u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨Z290,Z4322,Z290,Z290⟩,⟨(R u71 Z1163 71),Z5356,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u71 Z2021 71),Z6871,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3259 u125 125)⟩,⟨⟨Z472,Z4562,Z472,Z472⟩,⟨Z1372,(R Z5587 u102 102),Z1372,Z1372⟩,⟨Z2323,Z7042,Z2323,Z2323⟩,Z3501⟩,⟨⟨(R u7 Z719 7),(R Z4941 u102 102),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u93 Z1590 93),(R (R Z5723 u102 102) u107 107),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2619,(R Z7290 u116 116),Z2619,Z2619⟩,Z3754⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4118,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1007 84),Z5250,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1848,(R Z6754 u28 28),Z1848,Z1848⟩,⟨(R u121 Z2961 121),(R Z7840 u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 Z326 71),Z4422,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u120 Z1217 120),(R Z5383 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2083,Z6896,Z2083,Z2083⟩,Z3322⟩,⟨⟨(R u12 Z503 12),(R Z4615 u107 107),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1392,Z5613,Z1392,Z1392⟩,⟨(R u126 Z2393 126),(R Z7132 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3570⟩,⟨⟨(R u16 (R u12 Z771 12) 16),(R Z4982 u107 107),(R u16 (R u12 Z771 12) 16),(R u16 (R u12 Z771 12) 16)⟩,⟨(R Z1653 u80 80),(R Z5753 u107 107),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2662 u116 116),(R Z7594 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3809⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4247,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u93 Z1067 93),(R Z5281 u107 107),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1914,(R Z6816 u116 116),Z1914,Z1914⟩,(R u121 Z3046 121)⟩,⟨⟨(R u16 (R u7 Z342 7) 16),Z4462,(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5414,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6965,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3376⟩,⟨⟨(R Z625 u29 29),Z4654,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u93 Z1484 93),(R Z5653 u102 102),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2437,(R Z7170 u116 116),Z2437,Z2437⟩,Z3641⟩,⟨⟨(R u65 Z843 65),(R Z5010 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1698 65),(R Z5800 u107 107),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2761,(R Z7649 u28 28),Z2761,Z2761⟩,Z3861⟩⟩,⟨⟨⟨Z194,(R Z4279 u107 107),Z194,Z194⟩,⟨(R Z1126 u118 118),Z5317,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1984 7),Z6849,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u126 Z3209 126)⟩,⟨⟨(R u65 Z421 65),(R Z4515 u102 102),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1326,(R Z5462 u102 102),Z1326,Z1326⟩,⟨(R u108 Z2279 108),Z7003,(R u108 Z2279 108),(R u108 Z2279 108)⟩,Z3446⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4718,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u126 Z1544 126),Z5685,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R Z2504 u80 80),(R Z7254 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,Z3692⟩,⟨⟨(R u114 Z897 114),Z5041,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R u114 Z1754 114),Z5849,(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2851,(R Z7749 u28 28),Z2851,Z2851⟩,Z3935⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4058,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u114 (R u84 Z905 84) 114),Z5056,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1773,Z6713,Z1773,Z1773⟩,⟨(R u120 Z2856 120),(R Z7760 u28 28),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4287,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5323,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u7 Z1993 7),Z6855,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R u65 Z430 65),(R Z4535 u102 102),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1339 u122 122),Z5469,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u108 (R (R Z2291 u76 76) u107 107) 108),Z7019,(R u108 (R (R Z2291 u76 76) u107 107) 108),(R u108 (R (R Z2291 u76 76) u107 107) 108)⟩,Z3454⟩,⟨⟨(R Z700 u80 80),Z4925,(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1563,Z5701,Z1563,Z1563⟩,⟨(R u121 (R u114 Z2541 114) 121),Z7265,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4090,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z950 84),Z5215,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1822,Z6740,Z1822,Z1822⟩,⟨(R u120 (R Z2928 u118 118) 120),(R Z7810 u116 116),(R u120 (R Z2928 u118 118) 120),(R u120 (R Z2928 u118 118) 120)⟩⟩,⟨⟨(R Z298 u102 102),Z4331,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u71 Z1172 71),(R Z5366 u102 102),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2052,Z6884,Z2052,Z2052⟩,(R u126 Z3293 126)⟩,⟨⟨Z485,Z4582,Z485,Z485⟩,⟨Z1377,(R (R Z5599 u102 102) u107 107),Z1377,Z1377⟩,⟨Z2336,(R Z7051 u116 116),Z2336,Z2336⟩,Z3524⟩,⟨⟨(R u71 Z742 71),Z4950,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1597,(R Z5731 u102 102),Z1597,Z1597⟩,⟨Z2632,(R (R Z7360 u28 28) u116 116),Z2632,Z2632⟩,Z3762⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4203,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5259 u102 102) u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1857,Z6761,Z1857,Z1857⟩,⟨(R u57 Z3019 57),(R Z7852 u116 116),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z331 71),Z4430,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u120 Z1224 120),Z5392,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2099 57),Z6910,(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3337⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4630,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1427,Z5625,Z1427,Z1427⟩,⟨Z2406,Z7146,Z2406,Z2406⟩,Z3609⟩,⟨⟨(R u16 (R u12 Z777 12) 16),Z4990,(R u16 (R u12 Z777 12) 16),(R u16 (R u12 Z777 12) 16)⟩,⟨(R Z1658 u80 80),Z5772,(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R (R (R Z2688 u20 20) u50 50) u56 56),(R Z7610 u116 116),(R (R (R Z2688 u20 20) u50 50) u56 56),(R (R (R Z2688 u20 20) u50 50) u56 56)⟩,Z3824⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4262,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1082,Z5290,Z1082,Z1082⟩,⟨Z1923,(R Z6827 u116 116),Z1923,Z1923⟩,(R Z3069 u107 107)⟩,⟨⟨(R u71 Z364 71),(R Z4478 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u121 Z1277 121),(R Z5443 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2177 108),Z6973,(R u108 Z2177 108),(R u108 Z2177 108)⟩,Z3385⟩,⟨⟨(R u93 Z635 93),Z4667,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z5663 u107 107),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2451,(R Z7213 u116 116),Z2451,Z2451⟩,Z3649⟩,⟨⟨(R u65 Z853 65),Z5017,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1712,Z5818,Z1712,Z1712⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7676 u116 116),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4063,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u114 Z909 114),Z5198,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1788,Z6723,Z1788,Z1788⟩,⟨(R u120 Z2860 120),Z7769,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨Z247,Z4300,Z247,Z247⟩,⟨(R u7 Z1143 7),Z5344,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2007 71),Z6860,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3245⟩,⟨⟨(R u12 Z444 12),(R Z4548 u102 102),(R u12 Z444 12),(R u12 Z444 12)⟩,⟨Z1358,Z5481,Z1358,Z1358⟩,⟨Z2295,Z7024,Z2295,Z2295⟩,Z3475⟩,⟨⟨(R Z704 u80 80),Z4929,(R Z704 u80 80),(R Z704 u80 80)⟩,⟨(R u93 Z1580 93),(R Z5710 u102 102),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2551 121),Z7272,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4102,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R Z5236 u102 102),Z969,Z969⟩,⟨Z1830,Z6745,Z1830,Z1830⟩,⟨(R u57 Z2941 57),(R Z7821 u116 116),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4339,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1184,(R Z5373 u107 107),Z1184,Z1184⟩,⟨(R u120 Z2062 120),Z6889,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u126 Z3303 126)⟩,⟨⟨(R Z489 u76 76),(R Z4591 u107 107),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1385,(R Z5604 u102 102),Z1385,Z1385⟩,⟨(R Z2346 u125 125),(R Z7093 u116 116),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3548⟩,⟨⟨(R u71 Z749 71),Z4956,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u16 Z1614 16),(R Z5737 u102 102),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2655,(R Z7568 u28 28),Z2655,Z2655⟩,Z3793⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4211 u102 102),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1023,(R Z5266 u102 102),Z1023,Z1023⟩,⟨Z1871,Z6774,Z1871,Z1871⟩,(R u57 Z3029 57)⟩,⟨⟨(R u7 Z335 7),Z4439,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1235,Z5399,Z1235,Z1235⟩,⟨(R u121 Z2126 121),Z6925,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3352⟩,⟨⟨(R u16 (R u12 Z547 12) 16),Z4636,(R u16 (R u12 Z547 12) 16),(R u16 (R u12 Z547 12) 16)⟩,⟨(R u84 Z1435 84),Z5631,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2418,Z7155,Z2418,Z2418⟩,Z3615⟩,⟨⟨(R u1 Z814 1),Z4995,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1672 1),Z5784,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2719,(R Z7621 u116 116),Z2719,Z2719⟩,Z3837⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4270 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1105,Z5297,Z1105,Z1105⟩,⟨Z1931,(R Z6841 u28 28),Z1931,Z1931⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R Z386 u80 80),Z4494,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5450,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2206,Z6979,Z2206,Z2206⟩,Z3425⟩,⟨⟨(R u93 Z644 93),Z4695,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5673 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u16 Z2463 16),Z7222,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3663⟩,⟨⟨Z864,(R Z5027 u107 107),Z864,Z864⟩,⟨(R Z1735 u50 50),Z5830,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨Z2825,(R Z7716 u116 116),Z2825,Z2825⟩,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4078 u102 102),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z935,Z5204,Z935,Z935⟩,⟨(R Z1813 u107 107),Z6731,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2877,Z7781,Z2877,Z2877⟩⟩,⟨⟨Z270,Z4310,Z270,Z270⟩,⟨(R u7 Z1149 7),Z5353,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u71 Z2016 71),Z6866,(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3256⟩,⟨⟨(R u12 Z456 12),(R Z4555 u107 107),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1365 u28 28),Z5501,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7036 u116 116),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3495⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z4935,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1586,(R Z5716 u102 102),Z1586,Z1586⟩,⟨(R (R (R u114 Z2611 114) u118 118) u122 122),Z7277,(R (R (R u114 Z2611 114) u118 118) u122 122),(R (R (R u114 Z2611 114) u118 118) u122 122)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4114,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1001 84),Z5245,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R Z1839 u44 44),Z6751,(R Z1839 u44 44),(R Z1839 u44 44)⟩,⟨(R u121 Z2955 121),(R Z7830 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4351,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1209 84),Z5380,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u120 Z2075 120),Z6893,(R u120 Z2075 120),(R u120 Z2075 120)⟩,Z3317⟩,⟨⟨Z493,(R Z4603 u107 107),Z493,Z493⟩,⟨Z1389,Z5609,Z1389,Z1389⟩,⟨(R u126 Z2384 126),(R Z7128 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3564⟩,⟨⟨(R u16 (R u12 Z765 12) 16),Z4965,(R u16 (R u12 Z765 12) 16),(R u16 (R u12 Z765 12) 16)⟩,⟨Z1637,(R Z5748 u102 102),Z1637,Z1637⟩,⟨Z2659,(R Z7590 u28 28),Z2659,Z2659⟩,Z3803⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4235,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u93 Z1054 93),Z5273,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1895,Z6811,Z1895,Z1895⟩,(R u57 Z3033 57)⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4451,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u57 Z1250 57),Z5410,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6959,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,Z3372⟩,⟨⟨Z599,Z4646,Z599,Z599⟩,⟨(R u93 Z1476 93),Z5645,(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2430,(R Z7161 u116 116),Z2430,Z2430⟩,Z3632⟩,⟨⟨(R u1 Z825 1),(R Z5005 u102 102),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1692 65),(R Z5794 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2745 u61 61),Z7631,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z3858⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4275,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1114,Z5309,Z1114,Z1114⟩,⟨(R Z1946 u46 46),(R (R Z6846 u28 28) u116 116),(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R (R Z3119 u116 116) u122 122)⟩,⟨⟨(R u1 Z398 1),Z4508,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1317,(R Z5456 u102 102),Z1317,Z1317⟩,⟨(R Z2212 u44 44),(R Z6994 u28 28),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3441⟩,⟨⟨(R u16 Z654 16),Z4707,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨(R u126 Z1539 126),(R Z5679 u107 107),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u108 Z2486 108),(R Z7246 u116 116),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3689⟩,⟨⟨(R u84 Z891 84),Z5037,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u114 Z1746 114),Z5845,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R Z2847 u56 56),(R Z7741 u28 28),(R Z2847 u56 56),(R Z2847 u56 56)⟩,Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4083,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z943,Z5210,Z943,Z943⟩,⟨(R Z1817 u107 107),Z6736,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u120 Z2924 120),(R Z7796 u116 116),(R u120 Z2924 120),(R u120 Z2924 120)⟩⟩,⟨⟨Z294,Z4323,Z294,Z294⟩,⟨(R u71 Z1165 71),Z5359,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u71 Z2022 71),(R Z6872 u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R Z3260 u125 125)⟩,⟨⟨Z473,Z4570,Z473,Z473⟩,⟨Z1373,(R Z5589 u107 107),Z1373,Z1373⟩,⟨Z2325,(R Z7043 u28 28),Z2325,Z2325⟩,Z3503⟩,⟨⟨(R u7 Z720 7),Z4944,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1591 93),(R (R Z5724 u102 102) u107 107),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2620,(R Z7292 u116 116),Z2620,Z2620⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4119,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1008 84),Z5251,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1849 108),Z6755,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2962 121),Z7841,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 Z327 71),Z4423,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u84 Z1219 84),(R Z5385 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u57 Z2086 57),Z6898,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3325⟩,⟨⟨Z509,(R Z4618 u107 107),Z509,Z509⟩,⟨Z1393,Z5615,Z1393,Z1393⟩,⟨(R Z2396 u102 102),(R Z7134 u28 28),(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3572⟩,⟨⟨(R u16 Z773 16),Z4983,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1654,(R Z5754 u107 107),Z1654,Z1654⟩,⟨(R Z2663 u116 116),(R (R Z7595 u28 28) u116 116),(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3818⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4248,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1072,(R Z5283 u107 107),Z1072,Z1072⟩,⟨(R Z1919 u102 102),Z6817,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u16 (R u7 Z343 7) 16),Z4464,(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R u121 Z1270 121),(R Z5432 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6968,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,Z3378⟩,⟨⟨(R u93 Z628 93),Z4655,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u93 Z1485 93),(R (R Z5654 u102 102) u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2443,Z7175,Z2443,Z2443⟩,Z3642⟩,⟨⟨(R u65 Z845 65),(R Z5011 u102 102),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1700 65),(R Z5807 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2764,(R (R Z7650 u28 28) u116 116),Z2764,Z2764⟩,Z3862⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4282,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1127 u118 118),(R Z5318 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u7 Z1986 7),Z6850,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨(R u65 Z422 65),(R (R Z4520 u102 102) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1328,(R Z5463 u102 102),Z1328,Z1328⟩,⟨(R u108 Z2280 108),Z7006,(R u108 Z2280 108),(R u108 Z2280 108)⟩,Z3447⟩,⟨⟨Z683,Z4719,Z683,Z683⟩,⟨(R u126 Z1545 126),Z5686,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2507,(R (R Z7255 u28 28) u116 116),Z2507,Z2507⟩,Z3696⟩,⟨⟨(R u114 Z899 114),Z5047,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨(R u114 Z1758 114),Z5852,(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨(R u120 Z2852 120),(R Z7751 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,(R Z3939 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4059,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u114 (R u84 Z906 84) 114),Z5195,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1779,Z6714,Z1779,Z1779⟩,⟨(R u120 Z2857 120),(R (R Z7761 u28 28) u116 116),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4294,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z5340,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u7 Z1995 7),Z6856,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u65 Z431 65),(R Z4540 u102 102),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,(R Z5473 u107 107),Z1341,Z1341⟩,⟨(R u108 (R (R Z2292 u76 76) u107 107) 108),(R Z7020 u116 116),(R u108 (R (R Z2292 u76 76) u107 107) 108),(R u108 (R (R Z2292 u76 76) u107 107) 108)⟩,Z3458⟩,⟨⟨(R Z701 u80 80),(R Z4926 u102 102),(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1571,Z5703,Z1571,Z1571⟩,⟨(R u121 (R u114 Z2542 114) 121),Z7267,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,Z3715⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4091,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z952 84),Z5218,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1824,Z6741,Z1824,Z1824⟩,⟨(R u120 (R (R Z2930 u116 116) u118 118) 120),(R Z7815 u116 116),(R u120 (R (R Z2930 u116 116) u118 118) 120),(R u120 (R (R Z2930 u116 116) u118 118) 120)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4334 u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5369 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2053 u56 56),Z6885,(R Z2053 u56 56),(R Z2053 u56 56)⟩,(R u126 Z3294 126)⟩,⟨⟨Z486,Z4583,Z486,Z486⟩,⟨Z1378,(R Z5600 u102 102),Z1378,Z1378⟩,⟨(R Z2342 u125 125),Z7061,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3545⟩,⟨⟨(R u71 Z745 71),Z4951,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,(R Z5733 u102 102),Z1598,Z1598⟩,⟨Z2634,(R Z7491 u28 28),Z2634,Z2634⟩,Z3763⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4206,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5260 u102 102),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u108 Z1859 108),(R Z6762 u116 116),(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z332 71),(R Z4434 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u120 (R u84 Z1226 84) 120),Z5393,(R u120 (R u84 Z1226 84) 120),(R u120 (R u84 Z1226 84) 120)⟩,⟨(R u121 Z2115 121),(R Z6915 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3339⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4631,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R u84 Z1429 84),Z5627,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2407,Z7147,Z2407,Z2407⟩,Z3610⟩,⟨⟨(R u16 Z778 16),(R Z4991 u102 102),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1659,Z5773,Z1659,Z1659⟩,⟨(R (R (R Z2689 u20 20) u50 50) u56 56),Z7612,(R (R (R Z2689 u20 20) u50 50) u56 56),(R (R (R Z2689 u20 20) u50 50) u56 56)⟩,Z3830⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4263,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1088,Z5291,Z1088,Z1088⟩,⟨Z1925,Z6832,Z1925,Z1925⟩,Z3071⟩,⟨⟨(R u71 Z366 71),(R Z4480 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5444,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2187 u122 122),Z6975,(R Z2187 u122 122),(R Z2187 u122 122)⟩,Z3386⟩,⟨⟨(R u93 Z637 93),Z4668,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R (R u93 Z1497 93) u125 125),Z5664,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R Z2452 u107 107),(R Z7217 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3651⟩,⟨⟨(R u65 Z854 65),Z5019,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1723,Z5819,Z1723,Z1723⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z7695 u28 28) u116 116),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4070,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u114 Z910 114),(R Z5199 u107 107),(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1790,Z6724,Z1790,Z1790⟩,⟨Z2862,(R Z7774 u116 116),Z2862,Z2862⟩⟩,⟨⟨Z267,Z4306,Z267,Z267⟩,⟨(R u7 Z1145 7),Z5345,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2010 71),(R Z6861 u116 116),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3246⟩,⟨⟨(R u12 Z452 12),(R Z4550 u102 102),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1362 u28 28),Z5487,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2310,(R Z7025 u116 116),Z2310,Z2310⟩,Z3488⟩,⟨⟨Z705,Z4930,Z705,Z705⟩,⟨(R u93 Z1581 93),(R Z5712 u102 102),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u114 Z2596 114),Z7273,(R u114 Z2596 114),(R u114 Z2596 114)⟩,Z3722⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4103,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z997 84),Z5237,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1831,(R Z6746 u116 116),Z1831,Z1831⟩,⟨(R u57 Z2945 57),Z7822,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z319 71),Z4342,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1203 u20 20),Z5375,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u120 Z2064 120),Z6890,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u126 (R u120 Z3304 120) 126)⟩,⟨⟨(R Z490 u76 76),(R Z4594 u107 107),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1386,(R Z5606 u102 102),Z1386,Z1386⟩,⟨(R Z2347 u125 125),(R Z7097 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3550⟩,⟨⟨(R u71 Z751 71),(R Z4957 u107 107),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5743 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2656,(R Z7578 u28 28),Z2656,Z2656⟩,Z3795⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4212 u102 102),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1044 u29 29),(R Z5267 u102 102),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1879,(R Z6777 u116 116),Z1879,Z1879⟩,(R u57 Z3030 57)⟩,⟨⟨(R u16 (R u7 Z336 7) 16),Z4442,(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨(R u57 Z1239 57),Z5401,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2128 121),Z6926,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3353⟩,⟨⟨(R u16 (R u12 Z551 12) 16),Z4642,(R u16 (R u12 Z551 12) 16),(R u16 (R u12 Z551 12) 16)⟩,⟨(R u84 Z1438 84),Z5633,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2425,(R Z7156 u116 116),Z2425,Z2425⟩,Z3616⟩,⟨⟨(R u1 Z817 1),Z4998,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1674 1),(R Z5789 u107 107),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u54 Z2722 54),Z7622,(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z3840⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4271 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1107,Z5303,Z1107,Z1107⟩,⟨Z1937,(R Z6842 u28 28),Z1937,Z1937⟩,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨Z387,Z4495,Z387,Z387⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5453,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z6980 u116 116),Z2207,Z2207⟩,Z3427⟩,⟨⟨Z647,Z4702,Z647,Z647⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5675 u107 107),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),Z7224,(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3666⟩,⟨⟨(R Z885 u20 20),Z5031,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R Z1736 u50 50),Z5831,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z2836,(R Z7721 u116 116),Z2836,Z2836⟩,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4079 u102 102),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z938 u20 20),Z5206,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1814,Z6732,Z1814,Z1814⟩,⟨(R u120 Z2912 120),(R Z7785 u116 116),(R u120 Z2912 120),(R u120 Z2912 120)⟩⟩,⟨⟨Z271,Z4318,Z271,Z271⟩,⟨(R u71 Z1158 71),(R Z5354 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u71 Z2018 71),(R Z6867 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3257⟩,⟨⟨Z459,Z4558,Z459,Z459⟩,⟨(R Z1366 u28 28),Z5502,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7037,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3498⟩,⟨⟨(R u16 (R u7 Z714 7) 16),Z4937,(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1588,(R (R Z5720 u102 102) u107 107),Z1588,Z1588⟩,⟨(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),Z7280,(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122),(R (R (R (R u114 Z2612 114) u116 116) u118 118) u122 122)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4115,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1002 84),(R Z5247 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1845,Z6752,Z1845,Z1845⟩,⟨(R u121 Z2956 121),Z7831,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4362,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u120 Z1212 120),Z5381,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u120 Z2076 120),Z6894,(R u120 Z2076 120),(R u120 Z2076 120)⟩,Z3318⟩,⟨⟨(R u12 Z497 12),(R Z4606 u107 107),(R u12 Z497 12),(R u12 Z497 12)⟩,⟨Z1390,Z5610,Z1390,Z1390⟩,⟨(R u126 Z2386 126),(R Z7130 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3566⟩,⟨⟨(R u16 (R u12 Z769 12) 16),Z4979,(R u16 (R u12 Z769 12) 16),(R u16 (R u12 Z769 12) 16)⟩,⟨Z1639,(R Z5749 u102 102),Z1639,Z1639⟩,⟨(R Z2660 u116 116),(R Z7591 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3805⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4240,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u93 Z1058 93),Z5275,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1897,Z6813,Z1897,Z1897⟩,(R u57 Z3034 57)⟩,⟨⟨(R u7 Z340 7),Z4454,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u57 Z1251 57),Z5411,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),(R Z6961 u28 28),(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,Z3373⟩,⟨⟨(R Z620 u29 29),Z4647,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u93 Z1478 93),Z5648,(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2431,Z7162,Z2431,Z2431⟩,Z3633⟩,⟨⟨(R u1 Z827 1),(R Z5007 u102 102),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1694 65),(R Z5795 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2757,(R Z7646 u28 28),Z2757,Z2757⟩,Z3859⟩⟩,⟨⟨⟨(R u84 Z186 84),Z4276,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1124 u118 118),Z5312,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1977,(R Z6847 u28 28),Z1977,Z1977⟩,(R u126 Z3202 126)⟩,⟨⟨(R u65 Z415 65),Z4510,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1322,(R Z5457 u102 102),Z1322,Z1322⟩,⟨(R Z2213 u44 44),(R Z6995 u28 28),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3443⟩,⟨⟨Z657,Z4715,Z657,Z657⟩,⟨(R u126 Z1541 126),Z5680,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u108 Z2491 108),(R Z7249 u28 28),(R u108 Z2491 108),(R u108 Z2491 108)⟩,Z3690⟩,⟨⟨(R u114 (R u84 Z894 84) 114),Z5038,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R u114 Z1752 114),Z5846,(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R Z2848 u56 56),(R Z7743 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3899⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4084,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5211 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1818,Z6737,Z1818,Z1818⟩,⟨(R u120 (R (R Z2925 u116 116) u118 118) 120),Z7797,(R u120 (R (R Z2925 u116 116) u118 118) 120),(R u120 (R (R Z2925 u116 116) u118 118) 120)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4327 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u71 Z1167 71),Z5362,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u71 Z2023 71),Z6875,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R Z3261 u125 125)⟩,⟨⟨Z476,Z4571,Z476,Z476⟩,⟨Z1374,Z5591,Z1374,Z1374⟩,⟨Z2330,Z7046,Z2330,Z2330⟩,Z3505⟩,⟨⟨(R u7 Z722 7),Z4945,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1592 93),(R Z5725 u102 102),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2623,(R Z7322 u28 28),Z2623,Z2623⟩,Z3757⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4191,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),Z5254,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1851,Z6757,Z1851,Z1851⟩,⟨(R u121 Z2963 121),(R Z7842 u116 116),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4425 u102 102),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u120 (R u84 Z1221 84) 120),(R Z5386 u107 107),(R u120 (R u84 Z1221 84) 120),(R u120 (R u84 Z1221 84) 120)⟩,⟨(R u57 Z2089 57),(R Z6899 u116 116),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3326⟩,⟨⟨Z519,(R Z4619 u107 107),Z519,Z519⟩,⟨(R u84 Z1422 84),Z5616,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2401,(R (R Z7135 u28 28) u116 116),Z2401,Z2401⟩,Z3574⟩,⟨⟨(R u16 Z774 16),Z4984,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨(R Z1655 u80 80),Z5761,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2664 u116 116),(R Z7596 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3821⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4251,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1076,(R Z5284 u107 107),Z1076,Z1076⟩,⟨(R Z1920 u102 102),Z6818,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u7 Z344 7),Z4466,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u121 Z1271 121),Z5433,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2164 108),(R Z6969 u116 116),(R u108 Z2164 108),(R u108 Z2164 108)⟩,Z3380⟩,⟨⟨Z629,Z4658,Z629,Z629⟩,⟨(R u93 Z1487 93),(R Z5655 u102 102),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2448 u107 107),Z7181,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3644⟩,⟨⟨(R u65 Z847 65),(R Z5012 u107 107),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1701 65),(R Z5810 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2766 u118 118) u125 125),Z7660,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,Z3863⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4283,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1128 u118 118),Z5319,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u7 Z1987 7),Z6851,(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3211⟩,⟨⟨(R u65 Z424 65),(R Z4523 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1336 u122 122),(R Z5464 u107 107),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u108 Z2282 108),Z7009,(R u108 Z2282 108),(R u108 Z2282 108)⟩,Z3449⟩,⟨⟨Z685,Z4730,Z685,Z685⟩,⟨(R u126 Z1546 126),Z5691,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u57 Z2518 57),(R Z7256 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3707⟩,⟨⟨(R u84 Z901 84),Z5049,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R Z1760 u102 102),Z5864,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u120 Z2853 120),(R (R Z7752 u28 28) u116 116),(R u120 Z2853 120),(R u120 Z2853 120)⟩,Z3947⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27724 ok27724)
