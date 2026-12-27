import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1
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
private def s30486 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1008905281906409524) (lf 57349) (lf 57349)) (node (lf 125906229502117) (lf 1026906485403975708) (lf 125906229502117) (lf 125906229502117)) (node (lf 98531217821735768226848774) (lf 900825485704495168) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 974899) (lf 882806692772347936) (lf 974899) (lf 974899))) (node (node (lf 95118293082253) (lf 117654858416139) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719403) (lf 8412724198492798189612) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192783) (lf 1080973869248757832) (lf 62128917192783) (lf 62128917192783)) (node (lf 3326221) (lf 1071978769453793374) (lf 3326221) (lf 3326221))) (node (node (lf 10537312389) (lf 900803493190123544) (lf 10537312389) (lf 10537312389)) (node (lf 846777897163571364) (lf 963869284760207412) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14899822746) (lf 9150621013826612281444) (lf 14899822746) (lf 14899822746)) (lf 3309887)) (node (node (lf 846763051944411276) (lf 8412526031313100505116) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 106115691372719) (lf 8486529194683838267446) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365720846502) (lf 8191246158425383026700) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3424633))) (node (node (node (lf 1204363) (lf 100064014286859) (lf 1204363) (lf 1204363)) (node (lf 1035927981531652258) (lf 9150395803058917769260) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 5436416071) (lf 963875881829974080) (lf 5436416071) (lf 5436416071)) (node (lf 8523800631) (lf 882806693175001126) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695919) (lf 1080989262411497483) (lf 1695919) (lf 1695919)) (node (lf 16040452267) (lf 819754092120686644) (lf 16040452267) (lf 16040452267)) (node (lf 132506252353681) (lf 125351439925324) (lf 132506252353681) (lf 132506252353681)) (lf 3490073)) (node (node (lf 100065759912082) (lf 8265042148516679974936) (lf 100065759912082) (lf 100065759912082)) (node (lf 100617327796375) (lf 1080962874132480052) (lf 100617327796375) (lf 100617327796375)) (node (lf 123710025162959) (lf 1117024657439916144) (lf 123710025162959) (lf 123710025162959)) (lf 3293511)) (node (node (lf 53328528777233) (lf 864776894657544220) (lf 53328528777233) (lf 53328528777233)) (node (lf 141300197744825) (lf 1008911876090232890) (lf 141300197744825) (lf 141300197744825)) (node (lf 1621361843396968520) (lf 7305766418486741418004) (lf 1621361843396968520) (lf 1621361843396968520)) (lf 83566776221707))) (node (node (node (lf 1613957) (lf 105558217064459) (lf 1613957) (lf 1613957)) (node (lf 90068884478223274941366282) (lf 963864884029112364) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 13893198019) (lf 1116998268758081600) (lf 13893198019) (lf 13893198019)) (node (lf 2105581) (lf 909828291207708714) (lf 2105581) (lf 2105581))) (node (node (lf 11879587985) (lf 136348771008632) (lf 11879587985) (lf 11879587985)) (node (lf 12953460911) (lf 1080962874132086836) (lf 12953460911) (lf 12953460911)) (node (lf 12618104419007622332438) (lf 8855446079352376918102) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3309863)) (node (node (lf 12416393367) (lf 8855401009271242670104) (lf 12416393367) (lf 12416393367)) (node (lf 136902151184567) (lf 8265006136212335362102) (lf 136902151184567) (lf 136902151184567)) (node (lf 7181459523) (lf 5903633720499123699724) (lf 7181459523) (lf 7181459523)) (lf 3490135)) (node (node (lf 1008911880453062808) (lf 8855301932278463594524) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 5033730115) (lf 131948912148538) (lf 5033730115) (lf 5033730115)) (node (lf 62129856897071) (lf 855785094336987158) (lf 62129856897071) (lf 62129856897071)) (lf 85767007469579))) (node (node (node (lf 1646745) (lf 1080973869248479243) (lf 1646745) (lf 1646745)) (node (lf 97318390292645) (lf 9150485875051465343020) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 963880279876485192) (lf 6375989323) (lf 6375989323)) (node (lf 3195139) (lf 882809992917844030) (lf 3195139) (lf 3195139))) (node (node (lf 1220629) (lf 7379508360984463310872) (lf 1220629) (lf 1220629)) (node (lf 12282405043) (lf 8855337974269622157364) (lf 12282405043) (lf 12282405043)) (node (lf 14430052505) (lf 1026943867457142880) (lf 14430052505) (lf 14430052505)) (lf 3375413)) (node (node (lf 18143888236557) (lf 9150666008041444212760) (lf 18143888236557) (lf 18143888236557)) (node (lf 1414164371814563866) (lf 1026920777310109750) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 125909249589412) (lf 7010510422517748121612) (lf 125909249589412) (lf 125909249589412)) (lf 3391851)) (node (node (lf 1351717) (lf 85770363306012) (lf 1351717) (lf 1351717)) (node (lf 11953940561512800755716) (lf 125351439925306) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1974385) (lf 7010528444612839030810) (lf 1974385) (lf 1974385)) (lf 94563100622859)))) (node (node (node (node (lf 548871) (lf 1116991671687872523) (lf 548871) (lf 548871)) (node (lf 1368103) (lf 1116978477548781596) (lf 1368103) (lf 1368103)) (node (lf 127007486189767) (lf 963875879145537600) (lf 127007486189767) (lf 127007486189767)) (node (lf 1666396739890462770) (lf 1071957877122252832) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 774704907278172292) (lf 117656200593419) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 3154468903) (lf 1008900882987483180) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 1080973870188331080) (lf 62128917192777) (lf 62128917192777)) (node (lf 3260687) (lf 8781532989073698357310) (lf 3260687) (lf 3260687))) (node (node (lf 1237015) (lf 1116976278525132824) (lf 1237015) (lf 1237015)) (node (lf 846777897163456660) (lf 8855446060660679245876) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 794653) (lf 125352782151780) (lf 794653) (lf 794653)) (lf 3440961)) (node (node (lf 4228128799) (lf 9150395794262824747036) (lf 4228128799) (lf 4228128799)) (node (lf 105565935550638) (lf 1026920779055136822) (lf 105565935550638) (lf 105565935550638)) (node (lf 7584145509) (lf 6272586620770541846548) (lf 7584145509) (lf 7584145509)) (lf 3539321))) (node (node (node (lf 1597587) (lf 5100748811) (lf 1597587) (lf 1597587)) (node (lf 12416589991) (lf 819749695282135084) (lf 12416589991) (lf 12416589991)) (node (lf 13490512069) (lf 8855446067257749012544) (lf 13490512069) (lf 13490512069)) (node (lf 16712130791) (lf 999900283486847014) (lf 16712130791) (lf 16712130791))) (node (node (lf 3288473613) (lf 1117019159478976523) (lf 3288473613) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 8264961099116549947444) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1080987069898670224) (lf 126450951569484) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3277083)) (node (node (lf 1253401) (lf 8855337958876459368472) (lf 1253401) (lf 1253401)) (node (lf 7010591510958326464662) (lf 1116991672091082804) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510338081) (lf 6051198665889813790732) (lf 6510338081) (lf 6510338081)) (lf 3195211)) (node (node (lf 87045020344130017658339344) (lf 1008892084880883740) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 106115557105825) (lf 109956263641146) (lf 106115557105825) (lf 106115557105825)) (node (lf 1630363545429098538) (lf 6272586621870053474326) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 83569997447179))) (node (node (node (lf 11074183301) (lf 105560230330379) (lf 11074183301) (lf 11074183301)) (node (lf 95669055742090) (lf 94566456180780) (lf 95669055742090) (lf 95669055742090)) (node (lf 44535388921869) (lf 1008916274136842312) (lf 44535388921869) (lf 44535388921869)) (node (lf 69826438225983) (lf 7231979454286396899370) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1543675923) (lf 7895909108658213191704) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 864790089602433076) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 8855464093750886432854) (lf 14967038103) (lf 14967038103)) (lf 3260715)) (node (node (lf 12416393365) (lf 8486511163792654336024) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 9150449851752004452406) (lf 12953526453) (lf 12953526453)) (node (lf 15504007363) (lf 8781325796003048243212) (lf 15504007363) (lf 15504007363)) (lf 3318163)) (node (node (lf 2617548835) (lf 8265042150715703230492) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 1026938369496236090) (lf 15235326147) (lf 15235326147)) (node (lf 69826438291535) (lf 936849887629803542) (lf 69826438291535) (lf 69826438291535)) (lf 1035913683047514123))) (node (node (node (lf 221195) (lf 117653516156939) (lf 221195) (lf 221195)) (node (lf 130303739125901) (lf 1026915279751970860) (lf 130303739125901) (lf 130303739125901)) (node (lf 7449862223) (lf 8855446071655795523656) (lf 7449862223) (lf 7449862223)) (node (lf 3318163) (lf 1071961177267748926) (lf 3318163) (lf 3318163))) (node (node (lf 83417800140907063963435012) (lf 8855247886883911794712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388627) (lf 1008905279020564532) (lf 12282388627) (lf 12282388627)) (node (lf 1843353) (lf 1035951066711900256) (lf 1843353) (lf 1843353)) (lf 3506485)) (node (node (lf 18143888187405) (lf 7084324429206577840156) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953559197) (lf 8265105215404137693238) (lf 12953559197) (lf 12953559197)) (node (lf 7449927751) (lf 7305676342096147333132) (lf 7449927751) (lf 7449927751)) (lf 3162479)) (node (node (lf 10773348923200854310916) (lf 9150548916650155622428) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15369576645) (lf 1080990361923141690) (lf 15369576645) (lf 15369576645)) (node (lf 7583965233) (lf 909828290133966874) (lf 7583965233) (lf 7583965233)) (lf 1116987273641295879)))) (node (node (node (node (lf 286739) (lf 864791188308672523) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 6715425585324827770924) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 963883583378350274) (lf 1080969471202000960) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 16510632114) (lf 828753601907441700) (lf 16510632114) (lf 16510632114))) (node (node (lf 385035) (lf 1035951066443415563) (lf 385035) (lf 385035)) (node (lf 7449468967) (lf 1026915281496997932) (lf 7449468967) (lf 7449468967)) (node (lf 101553901350691461298454544) (lf 1080981565829988428) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3195157) (lf 8191291221909447508030) (lf 3195157) (lf 3195157))) (node (node (lf 47832447049751) (lf 8265006119719660945432) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 1026919678201331764) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701911) (lf 1080990361923174502) (lf 69825498701911) (lf 69825498701911)) (lf 3178821)) (node (node (lf 6375596059) (lf 7379517370382741323804) (lf 6375596059) (lf 6375596059)) (node (lf 175926223028272) (lf 1035927978309894198) (lf 175926223028272) (lf 175926223028272)) (node (lf 7584145481) (lf 828750302298767380) (lf 7584145481) (lf 7584145481)) (lf 3359103))) (node (node (node (lf 2483134469) (lf 126450682773515) (lf 2483134469) (lf 2483134469)) (node (lf 1450149) (lf 8486322023603420708908) (lf 1450149) (lf 1450149)) (node (lf 1646791) (lf 1026926275271098432) (lf 1646791) (lf 1646791)) (node (lf 16577781943) (lf 7674737338654227218470) (lf 16577781943) (lf 16577781943))) (node (node (lf 5436219409) (lf 136348770959466) (lf 5436219409) (lf 5436219409)) (node (lf 62126769446957) (lf 9150404814656219037748) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151123) (lf 131948912394316) (lf 5839151123) (lf 5839151123)) (lf 3211553)) (node (node (lf 153933775577110) (lf 1008889885857775640) (lf 153933775577110) (lf 153933775577110)) (node (lf 9076653869361651826838) (lf 1008906378532044854) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 17248821471) (lf 828743704692031500) (lf 17248821471) (lf 17248821471)) (lf 3440973)) (node (node (lf 123705863938201) (lf 1116978477548388380) (lf 123705863938201) (lf 123705863938201)) (node (lf 7121298999747529801888) (lf 1035937872303685690) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 16175177957) (lf 6493974572352735019030) (lf 16175177957) (lf 16175177957)) (lf 1116976279800709144))) (node (node (node (lf 319495) (lf 105561572507659) (lf 319495) (lf 319495)) (node (lf 26941055131685) (lf 9150449846254446313516) (lf 26941055131685) (lf 26941055131685)) (node (lf 5167947789) (lf 1080973869248512072) (lf 5167947789) (lf 5167947789)) (node (lf 14093884494345342271550) (lf 8781505956480817807402) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 5570224147) (lf 8855139800492854706200) (lf 5570224147) (lf 5570224147)) (node (lf 12953460881) (lf 8855301945472603127860) (lf 12953460881) (lf 12953460881)) (node (lf 1843415) (lf 9150621006130030886998) (lf 1843415) (lf 1843415)) (lf 3440941)) (node (node (lf 1269787) (lf 8486529178191163850776) (lf 1269787) (lf 1269787)) (node (lf 16711622837) (lf 8265042165009354391606) (lf 16711622837) (lf 16711622837)) (node (lf 6778806309) (lf 6272613637970259607564) (lf 6778806309) (lf 6778806309)) (lf 3424613)) (node (node (lf 12013838499) (lf 8855337961075482624028) (lf 12013838499) (lf 12013838499)) (node (lf 1017924579749298371) (lf 117656200593466) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 132507192058063) (lf 8781541974282720559126) (lf 132507192058063) (lf 132507192058063)) (lf 1116978477548142603))) (node (node (node (lf 1269899) (lf 126450682920971) (lf 1269899) (lf 1269899)) (node (lf 130303739076749) (lf 1116987273641558060) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1026930673317609544) (lf 16040730831) (lf 16040730831)) (node (lf 3514795) (lf 999906881764573252) (lf 3514795) (lf 3514795))) (node (node (lf 99516339626131) (lf 7379517368183718068248) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856916) (lf 1080962874132234292) (lf 169328347856916) (lf 169328347856916)) (node (lf 16711950537) (lf 1080987063388291168) (lf 16711950537) (lf 16711950537)) (lf 3424567)) (node (node (lf 88521223397517) (lf 8412490002516081475612) (lf 88521223397517) (lf 88521223397517)) (node (lf 864795044384964764) (lf 9150548930943806783542) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 61029808136231) (lf 891813890684928012) (lf 61029808136231) (lf 61029808136231)) (lf 3457393)) (node (node (lf 99517413499043) (lf 1008892085552283676) (lf 99517413499043) (lf 99517413499043)) (node (lf 1026930679425286276) (lf 1117024657037197370) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 141303419117745) (lf 828753601639006240) (lf 141303419117745) (lf 141303419117745)) (lf 819754091852234763)))) (node (node (node (node (lf 1138821) (lf 1026920777309929483) (lf 1138821) (lf 1138821)) (node (lf 12282355879) (lf 8264952087519248678956) (lf 12282355879) (lf 12282355879)) (node (lf 1035945575865442498) (lf 8412679173491640680512) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8121147479) (lf 1071957877390688292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 1117015860944044043) (lf 1433745) (lf 1433745)) (node (lf 12819243183) (lf 1035922480751755308) (lf 12819243183) (lf 12819243183)) (node (lf 132506252353743) (lf 1080987063388209228) (lf 132506252353743) (lf 132506252353743)) (lf 3211543)) (node (node (lf 84023517546408279781031942) (lf 9150449835259330035736) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015777091763) (lf 1035926877456089140) (lf 105015777091763) (lf 105015777091763)) (node (lf 12913153249393488019486) (lf 1080990362862747750) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3162439)) (node (node (lf 18144022470681) (lf 8486322014807327686684) (lf 18144022470681) (lf 18144022470681)) (node (lf 106115691421881) (lf 1080963974583681078) (lf 106115691421881) (lf 106115691421881)) (node (lf 8121000009) (lf 828753600833699860) (lf 8121000009) (lf 8121000009)) (lf 3473791))) (node (node (node (lf 4630814725) (lf 136348770959418) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 819749698637578284) (lf 1400875) (lf 1400875)) (node (lf 1712329) (lf 8855473088855513284672) (lf 1712329) (lf 1712329)) (node (lf 25233924214) (lf 828759099868315690) (lf 25233924214) (lf 25233924214))) (node (node (lf 14026940557) (lf 1117024658312331376) (lf 14026940557) (lf 14026940557)) (node (lf 11216124835161333678096) (lf 963869282075623476) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 52232641470535) (lf 136347898544204) (lf 52232641470535) (lf 52232641470535)) (lf 3162407)) (node (node (lf 10805780631) (lf 1116976278525280280) (lf 10805780631) (lf 10805780631)) (node (lf 101717107974297) (lf 1080963973643714614) (lf 101717107974297) (lf 101717107974297)) (node (lf 1859683) (lf 7453151215494289850380) (lf 1859683) (lf 1859683)) (lf 3260753)) (node (node (lf 123708011454617) (lf 7896071240443822080028) (lf 123708011454617) (lf 123708011454617)) (node (lf 9445602264933327044768) (lf 109959619084346) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1957999) (lf 7305658333195195957270) (lf 1957999) (lf 1957999)) (lf 85765799510023))) (node (node (node (lf 1646725) (lf 1026930675532202056) (lf 1646725) (lf 1646725)) (node (lf 1351106279510458404) (lf 8412616112101741101100) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436465223) (lf 8412679177889687191624) (lf 5436465223) (lf 5436465223)) (node (lf 17248952545) (lf 909828291610361904) (lf 17248952545) (lf 17248952545))) (node (node (lf 10403111059) (lf 774702703892070424) (lf 10403111059) (lf 10403111059)) (node (lf 1466419) (lf 8265042163909842763828) (lf 1466419) (lf 1466419)) (node (lf 15101255881) (lf 9150666042126304673878) (lf 15101255881) (lf 15101255881)) (lf 3244337)) (node (node (lf 10537361555) (lf 9150620972045170425880) (lf 10537361555) (lf 10537361555)) (node (lf 9150449853405433594008) (lf 8855337975369133785142) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 130307497681061) (lf 7674566187574735667212) (lf 130307497681061) (lf 130307497681061)) (lf 3211625)) (node (node (lf 15235080355) (lf 1026906483658948636) (lf 15235080355) (lf 15235080355)) (node (lf 55530505150469) (lf 1080987063388209210) (lf 55530505150469) (lf 55530505150469)) (node (lf 1080995317645164718) (lf 7674566195271317061658) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 819749693805658123))) (node (node (node (lf 42334217805837) (lf 136347495530507) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488486540) (lf 963864885371519020) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14966972615) (lf 1035937872572366920) (lf 14966972615) (lf 14966972615)) (node (lf 3195149) (lf 1071965575314260038) (lf 3195149) (lf 3195149))) (node (node (lf 10537345173) (lf 8486322012608304431128) (lf 10537345173) (lf 10537345173)) (node (lf 103915996995749) (lf 8412679166894570913844) (lf 103915996995749) (lf 103915996995749)) (node (lf 1117015867253129368) (lf 1080987064327864416) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 3391803)) (node (node (lf 103914654638221) (lf 7379508363183486566428) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738356211743) (lf 1008906379203444790) (lf 35738356211743) (lf 35738356211743)) (node (lf 135805726941383) (lf 7305766414088694906892) (lf 135805726941383) (lf 135805726941383)) (lf 3424627)) (node (node (lf 15369347237) (lf 8486529180390187106332) (lf 15369347237) (lf 15369347237)) (node (lf 56630687899719) (lf 7896107289032050409536) (lf 56630687899719) (lf 56630687899719)) (node (lf 9445818464107209818288) (lf 8781415878990712094752) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 900818890849321012))))) (node (node (node (node (node (lf 155653) (lf 1026919677798285323) (lf 155653) (lf 155653)) (node (lf 125905692565637) (lf 1035913683316555804) (lf 125905692565637) (lf 125905692565637)) (node (lf 98531217821735768159698950) (lf 8855337980866691924032) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 811091) (lf 891813892027105312) (lf 811091) (lf 811091))) (node (node (lf 6346382602072256233604) (lf 1080981565829988363) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 3288719399) (lf 8486511174787770613804) (lf 3288719399) (lf 3288719399)) (node (lf 53331750395977) (lf 1117002666804592712) (lf 53331750395977) (lf 53331750395977)) (node (lf 3162383) (lf 7305793463174249873470) (lf 3162383) (lf 3162383))) (node (node (lf 12147990677) (lf 83567984459800) (lf 12147990677) (lf 12147990677)) (node (lf 846777897163571348) (lf 8412724202890844700724) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1654938) (lf 1035953267077333092) (lf 1654938) (lf 1654938)) (lf 3350935)) (node (node (lf 846764701413179532) (lf 8486313007608072929308) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 105565935550638) (lf 1026920777712959542) (lf 105565935550638) (lf 105565935550638)) (node (lf 1071983720075411622) (lf 8781541968785162420236) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3449251))) (node (node (node (lf 1335435) (lf 105557411708939) (lf 1335435) (lf 1335435)) (node (lf 11879637157) (lf 819749694074175532) (lf 11879637157) (lf 11879637157)) (node (lf 5436416069) (lf 8412724209487914467392) (lf 5436416069) (lf 5436416069)) (node (lf 7986798679) (lf 891813892429758502) (lf 7986798679) (lf 7986798679))) (node (node (lf 113261375783050) (lf 1117018059967332363) (lf 113261375783050) (lf 113261375783050)) (node (lf 12819226791) (lf 7379517383576880857140) (lf 12819226791) (lf 12819226791)) (node (lf 1080987069898670280) (lf 1080989262411497548) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 3162395)) (node (node (lf 117657945956498) (lf 8412616101106624823320) (lf 117657945956498) (lf 117657945956498)) (node (lf 105015642742935) (lf 1116991671688314932) (lf 105015642742935) (lf 105015642742935)) (node (lf 14967038159) (lf 5534689831825006821388) (lf 14967038159) (lf 14967038159)) (lf 3342663)) (node (node (lf 53330676293661) (lf 900805692213379100) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691323553) (lf 1026926274868150330) (lf 106115691323553) (lf 106115691323553)) (node (lf 1621361844068073544) (lf 7674737328758622568468) (lf 1621361844068073544) (lf 1621361844068073544)) (lf 864774695634010123))) (node (node (node (lf 10000375941) (lf 963875879145439243) (lf 10000375941) (lf 10000375941)) (node (lf 90068884532267569981440010) (lf 1008900880973905964) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 113263322349706) (lf 9150666030031676768320) (lf 113263322349706) (lf 113263322349706)) (node (lf 2105533) (lf 936849888971980842) (lf 2105533) (lf 2105533))) (node (node (lf 14027071633) (lf 6641530511643681980440) (lf 14027071633) (lf 14027071633)) (node (lf 16174686383) (lf 1116991671687921716) (lf 16174686383) (lf 16174686383)) (node (lf 12618104422856248573974) (lf 9150593984532266614870) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3326247)) (node (node (lf 10805780629) (lf 9150548914451132366872) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 8412580088802280210486) (lf 12416639129) (lf 12416639129)) (node (lf 15504023779) (lf 6051207673089068548108) (lf 15504023779) (lf 15504023779)) (lf 3293533)) (node (node (lf 1008911880453062800) (lf 9150449837458353291292) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033746499) (lf 136347495530554) (lf 5033746499) (lf 5033746499)) (node (lf 69826438324327) (lf 882806692101259286) (lf 69826438324327) (lf 69826438324327)) (lf 1008892084880637963))) (node (node (node (lf 109961364504708) (lf 1117002668079775816) (lf 109961364504708) (lf 109961364504708)) (node (lf 97318390292621) (lf 900814491930394668) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 8412724213885960978504) (lf 7449731147) (lf 7449731147)) (node (lf 3219847) (lf 891817192172601406) (lf 3219847) (lf 3219847))) (node (node (lf 29138736029715) (lf 810731500911099928) (lf 29138736029715) (lf 29138736029715)) (node (lf 12148170915) (lf 9150485879449511854132) (lf 12148170915) (lf 12148170915)) (node (lf 16711868569) (lf 8855464099248444571744) (lf 16711868569) (lf 16711868569)) (lf 3391797)) (node (node (lf 2214830107) (lf 1116976278928293912) (lf 2214830107) (lf 2214830107)) (node (lf 1414162721943142426) (lf 1035927976699068470) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1062975421309026468) (lf 8191102043237306908684) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3441003)) (node (node (lf 55528894275619) (lf 8265105201110486532124) (lf 55528894275619) (lf 55528894275619)) (node (lf 13490495683) (lf 1080989262411497530) (lf 13490495683) (lf 13490495683)) (node (lf 7584211025) (lf 7453250302382673575962) (lf 7584211025) (lf 7584211025)) (lf 94567328743468)))) (node (node (node (node (lf 155659) (lf 1116991672963498036) (lf 155659) (lf 155659)) (node (lf 56628540203047) (lf 9150666010240467468316) (lf 56628540203047) (lf 56628540203047)) (node (lf 127008023060679) (lf 1008911876090331200) (lf 127008023060679) (lf 127008023060679)) (node (lf 2023651) (lf 7305766425083811184672) (lf 2023651) (lf 2023651))) (node (node (lf 139271) (lf 1026943867054456839) (lf 139271) (lf 139271)) (node (lf 4228243499) (lf 8486529189186280128556) (lf 4228243499) (lf 4228243499)) (node (lf 101553310987325458780586000) (lf 1117002667207360584) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3293455) (lf 7674737351848366751806) (lf 3293455) (lf 3293455))) (node (node (lf 30238247673875) (lf 83571339903000) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 9150593965840568942644) (lf 1499191) (lf 1499191)) (node (lf 630813) (lf 9150666049822886068324) (lf 630813) (lf 630813)) (lf 3473729)) (node (node (lf 6375612447) (lf 810733703289798684) (lf 6375612447) (lf 6375612447)) (node (lf 12819284142) (lf 1035927976967716918) (lf 12819284142) (lf 12819284142)) (node (lf 8121016421) (lf 7010456383720266088468) (lf 8121016421) (lf 8121016421)) (lf 3187075))) (node (node (node (lf 1597603) (lf 117653516009483) (lf 1597603) (lf 1597603)) (node (lf 1450151) (lf 7896026213243641315372) (lf 1450151) (lf 1450151)) (node (lf 13490512069) (lf 9150593972437638709312) (lf 13490512069) (lf 13490512069)) (node (lf 16712130775) (lf 1071957877524906022) (lf 16712130775) (lf 16712130775))) (node (node (lf 5435957261) (lf 1117019160754192486) (lf 5435957261) (lf 5435957261)) (node (lf 1450033) (lf 8412535051706494795828) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 1080990361923141708) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3293467)) (node (node (lf 18143619768341) (lf 9150485864056349065240) (lf 18143619768341) (lf 18143619768341)) (node (lf 9076653869361651925158) (lf 900819985864540214) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332689952801) (lf 6124985642184786214924) (lf 53332689952801) (lf 53332689952801)) (lf 3260747)) (node (node (lf 87046200935750735069642768) (lf 1026906483658801180) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 106115288670369) (lf 963880277192015930) (lf 106115288670369) (lf 106115288670369)) (node (lf 1630363545428901930) (lf 828747003898052630) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 1080947480969019403))) (node (node (node (lf 13221666949) (lf 1080969471201902603) (lf 13221666949) (lf 13221666949)) (node (lf 94569476931722) (lf 7379562415175108132908) (lf 94569476931722) (lf 94569476931722)) (node (lf 42336231399437) (lf 1026930672914759752) (lf 42336231399437) (lf 42336231399437)) (node (lf 1720444884563640414) (lf 7305766430581369323562) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1812111379) (lf 8264843990133075312664) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 7896071253637961613364) (lf 16174686381) (lf 16174686381)) (node (lf 14430036119) (lf 9150611998930776129622) (lf 14430036119) (lf 14430036119)) (lf 3309867)) (node (node (lf 1319065) (lf 8855446045267516456984) (lf 1319065) (lf 1319065)) (node (lf 106115288703129) (lf 864791192469504054) (lf 106115288703129) (lf 106115288703129)) (node (lf 15504007331) (lf 6272586616372495335436) (lf 15504007331) (lf 15504007331)) (lf 3342687)) (node (node (lf 2885984291) (lf 8412616103305648078876) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 1035945568885194810) (lf 13624729795) (lf 13624729795)) (node (lf 69826438291503) (lf 999900282413105174) (lf 69826438291503) (lf 69826438291503)) (lf 85769020735499))) (node (node (node (lf 352267) (lf 125351037075463) (lf 352267) (lf 352267)) (node (lf 97318390243469) (lf 1035922479140929580) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 9150593976835685220424) (lf 14027448523) (lf 14027448523)) (node (lf 3326211) (lf 891820490707484740) (lf 3326211) (lf 3326211))) (node (node (lf 10182728842672787832836) (lf 9150395792063801491480) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 819754100241744018) (lf 1026919677798481972) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 2040009) (lf 8855473106447699329120) (lf 2040009) (lf 2040009)) (lf 3522869)) (node (node (lf 2214830101) (lf 7379472334386467536924) (lf 2214830101) (lf 2214830101)) (node (lf 12685058221) (lf 8412679167994082541622) (lf 12685058221) (lf 12685058221)) (node (lf 7449927719) (lf 8191120057635816423436) (lf 7449927719) (lf 7449927719)) (lf 3285391)) (node (node (lf 11611185315) (lf 963856090620674076) (lf 11611185315) (lf 11611185315)) (node (lf 13490495621) (lf 1117019159478976570) (lf 13490495621) (lf 13490495621)) (node (lf 1657386792661942320) (lf 936849887898239002) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1116987273641295883)))) (node (node (node (node (lf 548883) (lf 100060658843659) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 7379508371979579588652) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1035941177416278210) (lf 1116998268757835840) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 2023543) (lf 828755800930730020) (lf 2023543) (lf 2023543))) (node (node (lf 647179) (lf 123152416636939) (lf 647179) (lf 647179)) (node (lf 7449600047) (lf 1035922479409578028) (lf 7449600047) (lf 7449600047)) (node (lf 101553901350691461164236816) (lf 1117010363385823308) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3227925) (lf 8781587036667273412678) (lf 3227925) (lf 3227925))) (node (node (lf 84022336846697872777953286) (lf 8412580072309605793816) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11437512784544503578646) (lf 8855464075059188760628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 69825498701903) (lf 1117019159479009382) (lf 69825498701903) (lf 69825498701903)) (lf 3195205)) (node (node (lf 4228112407) (lf 819740899189112860) (lf 4228112407) (lf 4228112407)) (node (lf 175926223028256) (lf 1080963973644107830) (lf 175926223028256) (lf 175926223028256)) (node (lf 8121016393) (lf 7010483405318030360596) (lf 8121016393) (lf 8121016393)) (lf 3383707))) (node (node (node (lf 4630618117) (lf 131948912001035) (lf 4630618117) (lf 4630618117)) (node (lf 1515685) (lf 819749697295401004) (lf 1515685) (lf 1515685)) (node (lf 14027399365) (lf 8855464081656258527296) (lf 14027399365) (lf 14027399365)) (node (lf 16577650871) (lf 8191246172719034187814) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187981) (lf 8456585227) (lf 1187981) (lf 1187981)) (node (lf 11215908654132681342992) (lf 819754096684089396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1613973) (lf 136347495776332) (lf 1613973) (lf 1613973)) (lf 3244321)) (node (node (lf 153933775577108) (lf 1026904284635693080) (lf 153933775577108) (lf 153933775577108)) (node (lf 9076653868811560468630) (lf 1026920777309962294) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101321377) (lf 7010429357724455305228) (lf 15101321377) (lf 15101321377)) (lf 3178833)) (node (node (lf 106113677893777) (lf 85770363158556) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933595545776) (lf 109958276907066) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175177901) (lf 828750302432985110) (lf 16175177901) (lf 16175177901)) (lf 83571339624459))) (node (node (node (lf 581639) (lf 963880277192015879) (lf 581639) (lf 581639)) (node (lf 26941055131661) (lf 864785694911365164) (lf 26941055131661) (lf 26941055131661)) (node (lf 12248998395249496195084) (lf 1117002666804346952) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 17249018097) (lf 7674728333653995716650) (lf 17249018097) (lf 17249018097))) (node (node (lf 10134659219) (lf 9150287705672744402968) (lf 10134659219) (lf 10134659219)) (node (lf 16174817457) (lf 9150449850652492824628) (lf 16174817457) (lf 16174817457)) (node (lf 1761481) (lf 1035945570495938646) (lf 1761481) (lf 1761481)) (lf 3457325)) (node (node (lf 85231410240267290920763402) (lf 8855464059666025971736) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 8412616117599299239990) (lf 12953526425) (lf 12953526425)) (node (lf 6778560549) (lf 828750301761896460) (lf 6778560549) (lf 6778560549)) (lf 3457381)) (node (node (lf 15235063971) (lf 9150485866255372320796) (lf 15235063971) (lf 15235063971)) (node (lf 1613893) (lf 1026943867054456890) (lf 1613893) (lf 1613893)) (node (lf 132507192058031) (lf 6125039693076896153626) (lf 132507192058031) (lf 132507192058031)) (lf 1116978478823964700))) (node (node (node (lf 1400971) (lf 7114162187) (lf 1400971) (lf 1400971)) (node (lf 6936768500368374268044) (lf 94566456328236) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893198023) (lf 8855464086054305038408) (lf 13893198023) (lf 13893198023)) (node (lf 3547567) (lf 1071964475802632260) (lf 3547567) (lf 3547567))) (node (node (lf 10537312403) (lf 7896026202248525037592) (lf 10537312403) (lf 10537312403)) (node (lf 1387137825643986964) (lf 1116991671688069172) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 15101141145) (lf 1117015860944126048) (lf 15101141145) (lf 15101141145)) (lf 3506487)) (node (node (lf 86322065875085) (lf 8486276978811053899804) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564735) (lf 963870384271835190) (lf 1564735) (lf 1564735)) (node (lf 108203214782563297027211302) (lf 909828289194442764) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3482023)) (node (node (lf 125905692565667) (lf 8855446047466539712540) (lf 125905692565667) (lf 125905692565667)) (node (lf 1630279) (lf 131949851967546) (lf 1630279) (lf 1630279)) (node (lf 1153054011731837136) (lf 7010528447911373914144) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 98959939239947)))) (node (node (node (node (lf 1204357) (lf 1035927976698888203) (lf 1204357) (lf 1204357)) (node (lf 15503581351) (lf 8412526040109193527340) (lf 15503581351) (lf 15503581351)) (node (lf 1646665) (lf 963875880487796800) (lf 1646665) (lf 1646665)) (node (lf 8121147447) (lf 828755801064947750) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 1117015862219309152) (lf 1695889) (lf 1695889)) (node (lf 16040468655) (lf 1116987273641803820) (lf 16040468655) (lf 16040468655)) (node (lf 132506252353737) (lf 1117015860944044108) (lf 132506252353737) (lf 132506252353737)) (lf 3227927)) (node (node (lf 100615582834835) (lf 864774699795087384) (lf 100615582834835) (lf 100615582834835)) (node (lf 105015777091735) (lf 8855473082258443518004) (lf 105015777091735) (lf 105015777091735)) (node (lf 12913288357932668928030) (lf 1117019159881777254) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3211591)) (node (node (lf 35736342749209) (lf 8855256896282189807644) (lf 35736342749209) (lf 35736342749209)) (node (lf 106115691421873) (lf 1116992771602710582) (lf 106115691421873) (lf 106115691421873)) (node (lf 8121098313) (lf 882806691967041556) (lf 8121098313) (lf 8121098313)) (lf 3506559))) (node (node (node (lf 1155205) (lf 8456192011) (lf 1155205) (lf 1155205)) (node (lf 58827831877675) (lf 864785690750566444) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663051) (lf 9150620994035402981440) (lf 1663051) (lf 1663051)) (node (lf 17249018103) (lf 855785095679164458) (lf 17249018103) (lf 17249018103))) (node (node (lf 1319057) (lf 131949851967499) (lf 1319057) (lf 1319057)) (node (lf 11879702701) (lf 1008905279020417076) (lf 11879702701) (lf 11879702701)) (node (lf 52232641470487) (lf 8412724221582542372950) (lf 52232641470487) (lf 52232641470487)) (lf 3211559)) (node (node (lf 10805780631) (lf 83571340050456) (lf 10805780631) (lf 10805780631)) (node (lf 136901614297269) (lf 1116992771199549494) (lf 136901614297269) (lf 136901614297269)) (node (lf 6913040483) (lf 7674512144379207122956) (lf 6913040483) (lf 6913040483)) (lf 3342673)) (node (node (lf 123708011454609) (lf 8265006121918684200988) (lf 123708011454609) (lf 123708011454609)) (node (lf 9445602263833815416992) (lf 123151745384506) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 62129856929895) (lf 828755799991205910) (lf 62129856929895) (lf 62129856929895)) (lf 85765799510027))) (node (node (node (lf 1253521) (lf 1035937872303685639) (lf 1253521) (lf 1253521)) (node (lf 1351106279510458380) (lf 8486403088396713525292) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6376005711) (lf 8486466154184659615816) (lf 6376005711) (lf 6376005711)) (node (lf 17248952513) (lf 936849889374634032) (lf 17248952513) (lf 17248952513))) (node (node (lf 12013723795) (lf 7895981166252251250712) (lf 12013723795) (lf 12013723795)) (node (lf 3691421747) (lf 8412616116499787612212) (lf 3691421747) (lf 3691421747)) (node (lf 16711950551) (lf 1080981566769725526) (lf 16711950551) (lf 16711950551)) (lf 3260721)) (node (node (lf 85772310036618) (lf 1035911485635477528) (lf 85772310036618) (lf 85772310036618)) (node (lf 34638576050203) (lf 9150485880549023481910) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909316706469) (lf 8191075021639542636556) (lf 125909316706469) (lf 125909316706469)) (lf 3228009)) (node (node (lf 12013887651) (lf 1035913683047907356) (lf 12013887651) (lf 12013887651)) (node (lf 11953832472922519257092) (lf 1117015860944044090) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131957436039342) (lf 6272640667264605274138) (lf 131957436039342) (lf 131957436039342)) (lf 94561892663307))) (node (node (node (lf 80999653353768227677749252) (lf 136348770959436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8707709974640019669132) (lf 8855401020266358947884) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 16040714439) (lf 8855473093253559795784) (lf 16040714439) (lf 16040714439)) (node (lf 3244301) (lf 936859785516154954) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190661) (lf 9150404799263056248856) (lf 99516071190661) (lf 99516071190661)) (node (lf 99517816152213) (lf 8486466143189543338036) (lf 99517816152213) (lf 99517816152213)) (node (lf 14966939803) (lf 1117015861346893920) (lf 14966939803) (lf 14966939803)) (lf 3440955)) (node (node (lf 720662262378037388) (lf 810733699934355484) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 69823350956087) (lf 8855446061760190873654) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407143297191) (lf 7453340366678639755276) (lf 131407143297191) (lf 131407143297191)) (lf 3252619)) (node (node (lf 12148056197) (lf 1026906484061798428) (lf 12148056197) (lf 12148056197)) (node (lf 56630687948871) (lf 8265042170506912530496) (lf 56630687948871) (lf 56630687948871)) (node (lf 1153054011731607728) (lf 828759099197227040) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 98961147199499))))) (node (node (node (node (node (lf 286725) (lf 1035926877187244043) (lf 286725) (lf 286725)) (node (lf 125906229436549) (lf 8855473069064303984668) (lf 125906229436549) (lf 125906229436549)) (node (lf 113812943986883) (lf 9150485886046581620800) (lf 113812943986883) (lf 113812943986883)) (node (lf 811059) (lf 909828290536620064) (lf 811059) (lf 811059))) (node (node (lf 702640716170477700) (lf 1117010363385823239) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 4228259887) (lf 8855446056262632734764) (lf 4228259887) (lf 4228259887)) (node (lf 62127843418185) (lf 109959619362888) (lf 62127843418185) (lf 62127843418185)) (node (lf 3211535) (lf 7453367415764194721854) (lf 3211535) (lf 3211535))) (node (node (lf 12147925125) (lf 1008889885857628184) (lf 12147925125) (lf 12147925125)) (node (lf 828761849185206420) (lf 8486511179185817124916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14899822746) (lf 1080989262411546724) (lf 14899822746) (lf 14899822746)) (lf 3375425)) (node (node (lf 2214846491) (lf 810733701947621404) (lf 2214846491) (lf 2214846491)) (node (lf 12886466742) (lf 8855464076158700388406) (lf 12886466742) (lf 12886466742)) (node (lf 1108012517094375590) (lf 8781650055176219508748) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473785))) (node (node (node (lf 1597579) (lf 109955995090955) (lf 1597579) (lf 1597579)) (node (lf 12416508069) (lf 7084369473998944649260) (lf 12416508069) (lf 12416508069)) (node (lf 1477224663142154308) (lf 8486511185782886891584) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 7986798647) (lf 909828290939273254) (lf 7986798647) (lf 7986798647))) (node (node (lf 1187857) (lf 1117018061242564708) (lf 1187857) (lf 1187857)) (node (lf 16040452263) (lf 819754093328646196) (lf 16040452263) (lf 16040452263)) (node (lf 1008921229322158224) (lf 1117018059967332428) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 3195163)) (node (node (lf 117659959230615) (lf 8486403077401597247512) (lf 117659959230615) (lf 117659959230615)) (node (lf 135802505322663) (lf 9150666023434607001652) (lf 135802505322663) (lf 135802505322663)) (node (lf 123160269340878) (lf 5682263784414951669772) (lf 123160269340878) (lf 123160269340878)) (lf 3457353)) (node (node (lf 35736342700049) (lf 85767007715356) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744817) (lf 1035933474257109050) (lf 141300197744817) (lf 141300197744817)) (node (lf 61030076604459) (lf 7674755343157132083220) (lf 61030076604459) (lf 61030076604459)) (lf 83567984181259))) (node (node (node (lf 11074117765) (lf 1008911876090232843) (lf 11074117765) (lf 11074117765)) (node (lf 783720904639398026) (lf 94565114003500) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 44535388921925) (lf 1116998269160849472) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941693) (lf 999900283755282474) (lf 1941693) (lf 1941693))) (node (node (lf 14027202705) (lf 7379400274593406222360) (lf 14027202705) (lf 14027202705)) (node (lf 132504104607919) (lf 98964502691892) (lf 132504104607919) (lf 132504104607919)) (node (lf 14967038151) (lf 1008923972731666518) (lf 14967038151) (lf 14967038151)) (lf 3162411)) (node (node (lf 10805780629) (lf 963853891597418520) (lf 10805780629) (lf 10805780629)) (node (lf 16711622839) (lf 8486367065097252634678) (lf 16711622839) (lf 16711622839)) (node (lf 15369789635) (lf 6272568601973985820684) (lf 15369789635) (lf 15369789635)) (lf 3211615)) (node (node (lf 1008911880453030032) (lf 864776898818342940) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13356277955) (lf 8456339514) (lf 13356277955) (lf 13356277955)) (node (lf 69826438324303) (lf 891813891356016662) (lf 69826438324303) (lf 69826438324303)) (lf 1008892087766876188))) (node (node (node (lf 1138699) (lf 109959619084299) (lf 1138699) (lf 1138699)) (node (lf 103915460059301) (lf 963864884029259820) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 8486511190180933402696) (lf 6375989319) (lf 6375989319)) (node (lf 3227907) (lf 909831590682116158) (lf 3227907) (lf 3227907))) (node (node (lf 29139004497941) (lf 8264952076524132401176) (lf 29139004497941) (lf 29139004497941)) (node (lf 12148170899) (lf 900818889976905780) (lf 12148170899) (lf 12148170899)) (node (lf 1843401) (lf 9150612004428334268512) (lf 1843401) (lf 1843401)) (lf 3424565)) (node (node (lf 15944730714125) (lf 6715389547731715719196) (lf 15944730714125) (lf 15944730714125)) (node (lf 12953559221) (lf 1080963973643862070) (lf 12953559221) (lf 12953559221)) (node (lf 129757741613220) (lf 828755799320117260) (lf 129757741613220) (lf 129757741613220)) (lf 3457387)) (node (node (lf 55528894341157) (lf 8412679153700431380508) (lf 55528894341157) (lf 55528894341157)) (node (lf 125907571876035) (lf 1117018059967332410) (lf 125907571876035) (lf 125907571876035)) (node (lf 7584210993) (lf 828759098794573850) (lf 7584210993) (lf 7584210993)) (lf 963864884028997643)))) (node (node (node (node (lf 286731) (lf 98964502642699) (lf 286731) (lf 286731)) (node (lf 10846928735012479320070) (lf 1080949680932519964) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 127008023044291) (lf 1026926274868248640) (lf 127008023044291) (lf 127008023044291)) (node (lf 2023603) (lf 7453340377673756033056) (lf 2023603) (lf 2023603))) (node (node (lf 647185) (lf 1026943867054456843) (lf 647185) (lf 647185)) (node (lf 7449468971) (lf 8855464070661142249516) (lf 7449468971) (lf 7449468971)) (node (lf 101553901283135817486237712) (lf 1026938369496236108) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3326223) (lf 8191246185913173721150) (lf 3326223) (lf 3326223))) (node (node (lf 30238650343447) (lf 7379562404179991855128) (lf 30238650343447) (lf 30238650343447)) (node (lf 34638307581975) (lf 1008905281033994292) (lf 34638307581975) (lf 34638307581975)) (node (lf 191321466306588) (lf 1080989263351119972) (lf 191321466306588) (lf 191321466306588)) (lf 3522881)) (node (node (lf 2080595991) (lf 819740897981153308) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 8855473083357955145782) (lf 1581121) (lf 1581121)) (node (lf 6913040457) (lf 7674539170375017906196) (lf 6913040457) (lf 6913040457)) (lf 3219847))) (node (node (node (lf 873787397950750852) (lf 123154631229498) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 1515687) (lf 8264961094718503436332) (lf 1515687) (lf 1515687)) (node (lf 14027399367) (lf 1008911878103760960) (lf 14027399367) (lf 14027399367)) (node (lf 16712130743) (lf 7305766428382346068006) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288604689) (lf 126452293746699) (lf 3288604689) (lf 3288604689)) (node (lf 35737416622125) (lf 8486322028001467220020) (lf 35737416622125) (lf 35737416622125)) (node (lf 1080987069898621072) (lf 1117019159478976588) (lf 1080987069898621072) (lf 1080987069898621072)) (lf 3440925)) (node (node (lf 1261025489527685140) (lf 900803496814116888) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925142) (lf 100060658876470) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510223393) (lf 6272559594774731063308) (lf 6510223393) (lf 6510223393)) (lf 3342667)) (node (node (lf 87046201075363972919820304) (lf 1035913683047759900) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 141300197695649) (lf 1008916274136809530) (lf 141300197695649) (lf 141300197695649)) (node (lf 1630361895557480490) (lf 6125039690877872898070) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1116976278524854279))) (node (node (node (lf 13221798021) (lf 1116998268757737483) (lf 13221798021) (lf 13221798021)) (node (lf 95668988559498) (lf 864785691555921964) (lf 95668988559498) (lf 95668988559498)) (node (lf 5436448837) (lf 1035937872303718472) (lf 5436448837) (lf 5436448837)) (node (lf 1720444884563640382) (lf 7453340383171314171946) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 5570207763) (lf 8412417942723020161048) (lf 5570207763) (lf 5570207763)) (node (lf 106114751766673) (lf 8265006135112823734324) (lf 106114751766673) (lf 106114751766673)) (node (lf 122609976533143) (lf 1026938371241181270) (lf 122609976533143) (lf 122609976533143)) (lf 3375405)) (node (node (lf 12416458905) (lf 9150593950447406153752) (lf 12416458905) (lf 12416458905)) (node (lf 136902151184565) (lf 900819986133090358) (lf 136902151184565) (lf 136902151184565)) (node (lf 1035953273856082082) (lf 7010456379322219577356) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3514795)) (node (node (lf 2886000675) (lf 8486403079600620503068) (lf 2886000675) (lf 2886000675)) (node (lf 15235342531) (lf 1080981565829988410) (lf 15235342531) (lf 15235342531)) (node (lf 110620845065368920025317422) (lf 1071957876451164182) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 1080949679992307723))) (node (node (node (lf 614411) (lf 125351037075467) (lf 614411) (lf 614411)) (node (lf 130304007577741) (lf 94565114150956) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027448519) (lf 1008916276150272072) (lf 14027448519) (lf 14027448519)) (node (lf 3449251) (lf 909834889216999492) (lf 3449251) (lf 3449251))) (node (node (lf 10182836931262867980292) (lf 819738698957897752) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482805) (lf 1035926877187440692) (lf 1482805) (lf 1482805)) (node (lf 1646745) (lf 9150621011627589025888) (lf 1646745) (lf 1646745)) (lf 3359031)) (node (node (lf 10477894764999764770828) (lf 774704902915325980) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 12685058205) (lf 963870382929657910) (lf 12685058205) (lf 12685058205)) (node (lf 6912794663) (lf 8781415867995595816972) (lf 6912794663) (lf 6912794663)) (lf 3309935)) (node (node (lf 12148056227) (lf 8412724189696705167388) (lf 12148056227) (lf 12148056227)) (node (lf 125907571875973) (lf 126452293746746) (lf 125907571875973) (lf 125907571875973)) (node (lf 141303419363537) (lf 7453340374375221149722) (lf 141303419363537) (lf 141303419363537)) (lf 1116987274916986924)))) (node (node (node (node (lf 548899) (lf 1008906378532012039) (lf 548899) (lf 548899)) (node (lf 12282290339) (lf 810742496027377708) (lf 12282290339) (lf 12282290339)) (node (lf 1035945575462789314) (lf 105561572606016) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 8523817079) (lf 936849888569327652) (lf 8523817079) (lf 8523817079))) (node (node (lf 81605370723245044590002182) (lf 1080987063388209163) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702699) (lf 8855473077860397006892) (lf 11879702699) (lf 11879702699)) (node (lf 123709085573321) (lf 1026943867054456908) (lf 123709085573321) (lf 123709085573321)) (node (lf 3277077) (lf 8781650087062056714310) (lf 3277077) (lf 3277077))) (node (node (lf 84023517438318590189256710) (lf 8486367048604578218008) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11437512780695877238806) (lf 9150611980239078457396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364418639) (lf 126452293779558) (lf 69825364418639) (lf 69825364418639)) (lf 3227973)) (node (node (lf 6375596055) (lf 8264961085922410414108) (lf 6375596055) (lf 6375596055)) (node (lf 1441187619047604256) (lf 1116992771199942710) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 8121098341) (lf 7674566191972782178324) (lf 8121098341) (lf 8121098341)) (lf 3408255))) (node (node (node (lf 2483200005) (lf 136347495383047) (lf 2483200005) (lf 2483200005)) (node (lf 1515697) (lf 8855256905078282829868) (lf 1515697) (lf 1515697)) (node (lf 14027399365) (lf 9150611986836148224064) (lf 14027399365) (lf 14027399365)) (node (lf 1117028512710705334) (lf 8781587019075087368230) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805715085) (lf 1117024657037197319) (lf 10805715085) (lf 10805715085)) (node (lf 11216124826914795126800) (lf 900818886352912436) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1605780) (lf 1117024657037197388) (lf 1605780) (lf 1605780)) (lf 3277089)) (node (node (lf 88520954929301) (lf 1035911484024651800) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115288719541) (lf 1035927976698921014) (lf 106115288719541) (lf 106115288719541)) (node (lf 15101206689) (lf 7231790286609372577804) (lf 15101206689) (lf 15101206689)) (lf 3211601)) (node (node (lf 123705863938193) (lf 7379562406379015110684) (lf 123705863938193) (lf 123705863938193)) (node (lf 9445602264933595545760) (lf 1080973869248479290) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 15906676909) (lf 828752501456273430) (lf 15906676909) (lf 15906676909)) (lf 810733698323546123))) (node (node (node (lf 1187973) (lf 1008916274136809479) (lf 1187973) (lf 1187973)) (node (lf 24741897609229) (lf 900814488574951468) (lf 24741897609229) (lf 24741897609229)) (node (lf 1695823) (lf 109959619117128) (lf 1695823) (lf 1695823)) (node (lf 17249018081) (lf 855785096081817648) (lf 17249018081) (lf 17249018081))) (node (node (lf 10403094675) (lf 702645113209454616) (lf 10403094675) (lf 10403094675)) (node (lf 16174686353) (lf 900818886621462580) (lf 16174686353) (lf 16174686353)) (node (lf 2040023) (lf 1080981565830152278) (lf 2040023) (lf 2040023)) (lf 3178801)) (node (node (lf 10404098780955983101962) (lf 9150611964845915668504) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711688377) (lf 8486403093894271664182) (lf 16711688377) (lf 16711688377)) (node (lf 1603336999258325028) (lf 7010483400919983849484) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3539301)) (node (node (lf 11476983971) (lf 900805695837372444) (lf 11476983971) (lf 11476983971)) (node (lf 55530505150531) (lf 1035951066443415610) (lf 55530505150531) (lf 55530505150531)) (node (lf 131957436235982) (lf 6272613645666841002010) (lf 131957436235982) (lf 131957436235982)) (lf 85770362912779))) (node (node (node (lf 1663115) (lf 131948912148491) (lf 1663115) (lf 1663115)) (node (lf 8707709976289488486564) (lf 8412679162496524402732) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14966972619) (lf 9150611991234194735176) (lf 14966972619) (lf 14966972619)) (node (lf 3383707) (lf 936857586492899398) (lf 3383707) (lf 3383707))) (node (node (lf 12147925139) (lf 8264961083723387158552) (lf 12147925139) (lf 12147925139)) (node (lf 169328347742228) (lf 98964502839348) (lf 169328347742228) (lf 169328347742228)) (node (lf 16711950489) (lf 123153758896224) (lf 16711950489) (lf 16711950489)) (lf 3522871)) (node (node (lf 103914386186381) (lf 9150359765465805717532) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244535) (lf 8412724203990356328502) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407143526599) (lf 936849886958714892) (lf 131407143526599) (lf 131407143526599)) (lf 3359091)) (node (node (lf 12148121765) (lf 9150593952646429409308) (lf 12148121765) (lf 12148121765)) (node (lf 47833655337027) (lf 136347898544186) (lf 47833655337027) (lf 47833655337027)) (node (lf 1153054011731837104) (lf 7305676353091263610912) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 864790088797028363)))) (node (node (node (node (lf 1335429) (lf 1116992771199516679) (lf 1335429) (lf 1335429)) (node (lf 15503646887) (lf 8486313016404165951532) (lf 15503646887) (lf 15503646887)) (node (lf 44535120453701) (lf 8855401031261475225664) (lf 44535120453701) (lf 44535120453701)) (node (lf 8523800679) (lf 828759099599880230) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 123153758814219) (lf 1433739) (lf 1433739)) (node (lf 11745452199) (lf 9150666019036560490540) (lf 11745452199) (lf 11745452199)) (node (lf 123709085524113) (lf 123153758814284) (lf 123709085524113) (lf 123709085524113)) (lf 3277079)) (node (node (lf 118209782161559) (lf 900803493458673688) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841255) (lf 9150620987438333214772) (lf 105015642841255) (lf 105015642841255)) (node (lf 15101321431) (lf 1117024657037197418) (lf 15101321431) (lf 15101321431)) (lf 3227975)) (node (node (lf 35736342732825) (lf 9150404801462079504412) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691421857) (lf 900825483422728250) (lf 106115691421857) (lf 106115691421857)) (node (lf 1621361844068073572) (lf 891813891221798932) (lf 1621361844068073572) (lf 1621361844068073572)) (lf 3539327))) (node (node (node (lf 1220741) (lf 900825483422728203) (lf 1220741) (lf 1220741)) (node (lf 58827831894059) (lf 900814488306401324) (lf 58827831894059) (lf 58827831894059)) (node (lf 12175202411205714526218) (lf 1035933475868033088) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 16712130745) (lf 882806693443436586) (lf 16712130745) (lf 16712130745))) (node (node (lf 1450129) (lf 136347898544135) (lf 1450129) (lf 1450129)) (node (lf 106114751783085) (lf 1026919677798334516) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232641372183) (lf 8486511197877514797142) (lf 52232641372183) (lf 52232641372183)) (lf 3227943)) (node (node (lf 12416393367) (lf 8265105198911463276568) (lf 12416393367) (lf 12416393367)) (node (lf 12953526455) (lf 7379562420672666271798) (lf 12953526455) (lf 12953526455)) (node (lf 7181475939) (lf 8191020978444014092300) (lf 7181475939) (lf 7181475939)) (lf 3359063)) (node (node (lf 864779649611399312) (lf 8412580074508629049372) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 1597507) (lf 125351037075514) (lf 1597507) (lf 1597507)) (node (lf 69826572574827) (lf 828759098526138390) (lf 69826572574827) (lf 69826572574827)) (lf 864776894657298439))) (node (node (node (lf 13490135185) (lf 1035937874786959432) (lf 13490135185) (lf 13490135185)) (node (lf 1351104630041640972) (lf 900814490588217388) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449747535) (lf 8855401035659521736776) (lf 7449747535) (lf 7449747535)) (node (lf 17248821441) (lf 999900284157935664) (lf 17248821441) (lf 17248821441))) (node (node (lf 12013756563) (lf 8412490000317058220056) (lf 12013756563) (lf 12013756563)) (node (lf 3959857203) (lf 8486403092794760036404) (lf 3959857203) (lf 3959857203)) (node (lf 15101255833) (lf 1117010363788755030) (lf 15101255833) (lf 15101255833)) (lf 3309873)) (node (node (lf 1286173) (lf 1080947480969691160) (lf 1286173) (lf 1286173)) (node (lf 1414164371814629418) (lf 900819989488533558) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 129757741859012) (lf 6272640659568023879692) (lf 129757741859012) (lf 129757741859012)) (lf 3309929)) (node (node (lf 15235113123) (lf 1080949679992700956) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 123153758814266) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1080995317645164718) (lf 828753601236353050) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 864785690750451723))) (node (node (node (lf 81000833945388945089052676) (lf 8456339467) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8707709976289488437388) (lf 9150548925446248644652) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 16040845519) (lf 9150620998433449492552) (lf 16040845519) (lf 16040845519)) (node (lf 3260685) (lf 999913478834339920) (lf 3260685) (lf 3260685))) (node (node (lf 12147957909) (lf 819738703521300504) (lf 12147957909) (lf 12147957909)) (node (lf 103916265447589) (lf 8855401024664405458996) (lf 103916265447589) (lf 103916265447589)) (node (lf 1818826) (lf 1035953265735155812) (lf 1818826) (lf 1818826)) (lf 3473723)) (node (node (lf 846764701413228692) (lf 7896017197248293535772) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 69823216705591) (lf 9150593966940080570422) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805189808295) (lf 8781505939988143390732) (lf 135805189808295) (lf 135805189808295)) (lf 3375481)) (node (node (lf 15369412773) (lf 8855464061865049227292) (lf 15369412773) (lf 15369412773)) (node (lf 98530627489893313900199942) (lf 8412616123096857378880) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1153054011597390000) (lf 7305703374689027883040) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 1008905279020367879))))) (node (node (node (node (node (lf 286727) (lf 1080962874132037643) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 9150620974244193681436) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 127007083520195) (lf 900825487046672448) (lf 127007083520195) (lf 127007083520195)) (node (lf 679987) (lf 936849888300892192) (lf 679987) (lf 679987))) (node (node (lf 774698310208405636) (lf 1117010363385823243) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7449485359) (lf 9150593961442522431532) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 9150666034429723279432) (lf 62128917192781) (lf 62128917192781)) (node (lf 3244303) (lf 7674728344649111994430) (lf 3244303) (lf 3244303))) (node (node (lf 6641530511650192507012) (lf 1026904284635545624) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 846776247694688404) (lf 1008905279691817012) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 794701) (lf 1117018059967381604) (lf 794701) (lf 794701)) (lf 3408193)) (node (node (lf 2214846487) (lf 8855247889082935050268) (lf 2214846487) (lf 2214846487)) (node (lf 12886466734) (lf 9150611981338590085174) (lf 12886466734) (lf 12886466734)) (node (lf 1108016365720617126) (lf 828744804740546580) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3506553))) (node (node (node (lf 1335443) (lf 109960491499578) (lf 1335443) (lf 1335443)) (node (lf 1368229) (lf 7379517379178834346028) (lf 1368229) (lf 1368229)) (node (lf 114912455614661) (lf 1008911876761583680) (lf 114912455614661) (lf 114912455614661)) (node (lf 7986667575) (lf 936849888703545382) (lf 7986667575) (lf 7986667575))) (node (node (lf 2214731789) (lf 125352782102539) (lf 2214731789) (lf 2214731789)) (node (lf 16040583343) (lf 7896026217641687826484) (lf 16040583343) (lf 16040583343)) (node (lf 1080978823360086160) (lf 125352782102604) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 3244315)) (node (node (lf 117659959222418) (lf 900803495471939608) (lf 117659959222418) (lf 117659959222418)) (node (lf 135801968320663) (lf 1080962875072053300) (lf 135801968320663) (lf 135801968320663)) (node (lf 1843297) (lf 5903624713299868942348) (lf 1843297) (lf 1843297)) (lf 3162443)) (node (node (lf 53330676293657) (lf 963856087936090140) (lf 53330676293657) (lf 53330676293657)) (node (lf 141300197744801) (lf 1116998268757737530) (lf 141300197744801) (lf 141300197744801)) (node (lf 1630363545429098570) (lf 6125012669280108625942) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 1008889885857349643))) (node (node (node (lf 13221601413) (lf 1035933474257109003) (lf 13221601413) (lf 13221601413)) (node (lf 783720904639398026) (lf 1116987273641410604) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5436448843) (lf 963880277192048712) (lf 5436448843) (lf 5436448843)) (node (lf 17181802684) (lf 1071957877793341482) (lf 17181802684) (lf 17181802684))) (node (node (lf 1204243) (lf 702645109854011416) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 7379562419573154644020) (lf 12953460909) (lf 12953460909)) (node (lf 16577716439) (lf 8486529212276024311894) (lf 16577716439) (lf 16577716439)) (lf 3195179)) (node (node (lf 1253525) (lf 8412724187497681911832) (lf 1253525) (lf 1253525)) (node (lf 136901614297241) (lf 8855301946572114755638) (lf 136901614297241) (lf 136901614297241)) (node (lf 15369789603) (lf 828744804203675660) (lf 15369789603) (lf 15369789603)) (lf 3277151)) (node (node (lf 1335331) (lf 900805692481929244) (lf 1335331) (lf 1335331)) (node (lf 13624713411) (lf 1008923970718318650) (lf 13624713411) (lf 13624713411)) (node (lf 69826438324271) (lf 909828289865531414) (lf 69826438324271) (lf 69826438324271)) (lf 1026906483658555403))) (node (node (node (lf 106507) (lf 109960491941960) (lf 106507) (lf 106507)) (node (lf 95119232770189) (lf 1008900880974053420) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1008916274808094792) (lf 7449731143) (lf 7449731143)) (node (lf 3260675) (lf 936853188446388286) (lf 3260675) (lf 3260675))) (node (node (lf 29138736029701) (lf 8412526029114077249560) (lf 29138736029701) (lf 29138736029701)) (node (lf 12282388643) (lf 963869282075770932) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 1026943868799320160) (lf 2040033) (lf 2040033)) (lf 3473717)) (node (node (lf 1946378261) (lf 774704901707366428) (lf 1946378261) (lf 1946378261)) (node (lf 12953559213) (lf 1116992771199696950) (lf 12953559213) (lf 12953559213)) (node (lf 1892455) (lf 7010528436916257636364) (lf 1892455) (lf 1892455)) (lf 3539307)) (node (node (lf 55528894275589) (lf 8855401011470265925660) (lf 55528894275589) (lf 55528894275589)) (node (lf 15369543875) (lf 125352782102586) (lf 15369543875) (lf 15369543875)) (node (lf 62129856716849) (lf 855785094605422618) (lf 62129856716849) (lf 62129856716849)) (lf 1008900880973791243)))) (node (node (node (node (lf 548875) (lf 100059450884107) (lf 548875) (lf 548875)) (node (lf 10847144907794593103878) (lf 1116978477951549468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 127008023109831) (lf 1035933474257207360) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859763) (lf 7674737335355692335136) (lf 1859763) (lf 1859763))) (node (node (lf 253963) (lf 1035951066443415559) (lf 253963) (lf 253963)) (node (lf 4228243495) (lf 9150611975841031946284) (lf 4228243495) (lf 4228243495)) (node (lf 101553901350691461298487312) (lf 1035945568885194828) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3178773) (lf 8781541996272953114686) (lf 3178773) (lf 3178773))) (node (node (lf 47832447000599) (lf 7896071238244798824472) (lf 47832447000599) (lf 47832447000599)) (node (lf 11437260579116744491030) (lf 8486529193584326639668) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1826911) (lf 1117018060370149476) (lf 1826911) (lf 1826911)) (lf 3547567)) (node (node (lf 4228112411) (lf 7084369465202851627036) (lf 4228112411) (lf 4228112411)) (node (lf 35738356162593) (lf 9150620988537844842550) (lf 35738356162593) (lf 35738356162593)) (node (lf 8121098343) (lf 6272613642368306118676) (lf 8121098343) (lf 8121098343)) (lf 3416479))) (node (node (node (lf 1409392645) (lf 125351036928011) (lf 1409392645) (lf 1409392645)) (node (lf 12416589989) (lf 8412535047308448284716) (lf 12416589989) (lf 12416589989)) (node (lf 14027399367) (lf 8486529200181396406336) (lf 14027399367) (lf 14027399367)) (node (lf 16577781975) (lf 8781505954281794551846) (lf 16577781975) (lf 16577781975))) (node (node (lf 5436088337) (lf 136347495776267) (lf 5436088337) (lf 5436088337)) (node (lf 35737416605713) (lf 8855256909476329340980) (lf 35737416605713) (lf 35737416605713)) (node (lf 5839151171) (lf 126452293746764) (lf 5839151171) (lf 5839151171)) (lf 3178785)) (node (node (lf 153933305790484) (lf 963853888912982040) (lf 153933305790484) (lf 153933305790484)) (node (lf 9076626847213796245654) (lf 963870381587251254) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101321425) (lf 6493920523659648335884) (lf 15101321425) (lf 15101321425)) (lf 3391821)) (node (node (lf 106113677893785) (lf 1080949679992553500) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197630113) (lf 1026930672914726970) (lf 141300197630113) (lf 141300197630113)) (node (lf 13355938164155175485482) (lf 6272613643467817746454) (lf 13355938164155175485482) (lf 13355938164155175485482)) (lf 1116976278524854283))) (node (node (node (lf 188423) (lf 1116998270033264704) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 8412580083304722071596) (lf 1417261) (lf 1417261)) (node (lf 44535388872717) (lf 109958276939848) (lf 44535388872717) (lf 44535388872717)) (node (lf 1720444884563509310) (lf 8191210146121038413866) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1812127763) (lf 8486204919017992585240) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 8412580087702768582708) (lf 132504104607917) (lf 132504104607917)) (node (lf 1108007568553853078) (lf 1035945569153761366) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 3391789)) (node (node (lf 1515673) (lf 1008889887871205400) (lf 1515673) (lf 1515673)) (node (lf 12416622745) (lf 7896107283534492270646) (lf 12416622745) (lf 12416622745)) (node (lf 1876069) (lf 7674539165976971395084) (lf 1876069) (lf 1876069)) (lf 3391845)) (node (node (lf 11476967587) (lf 900805694495195164) (lf 11476967587) (lf 11476967587)) (node (lf 15235375299) (lf 1117010363385823290) (lf 15235375299) (lf 15235375299)) (node (lf 110621361578709332299202606) (lf 7305766419586253045782) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1116978477548142599))) (node (node (node (lf 1155211) (lf 125353654517836) (lf 1155211) (lf 1155211)) (node (lf 103915460010125) (lf 1080958476085723180) (lf 103915460010125) (lf 103915460010125)) (node (lf 14966989007) (lf 8486529204579442917448) (lf 14966989007) (lf 14966989007)) (node (lf 3482023) (lf 936856486981271620) (lf 3482023) (lf 3482023))) (node (node (lf 99516071190675) (lf 7084369463003828371480) (lf 99516071190675) (lf 99516071190675)) (node (lf 169328347856932) (lf 98963160662068) (lf 169328347856932) (lf 169328347856932)) (node (lf 2039961) (lf 1035951068054077536) (lf 2039961) (lf 2039961)) (lf 3408183)) (node (node (lf 88521223397525) (lf 8264916049926136627228) (lf 88521223397525) (lf 88521223397525)) (node (lf 12684992669) (lf 8855401025763917086774) (lf 12684992669) (lf 12684992669)) (node (lf 61029808365607) (lf 882806691430170636) (lf 61029808365607) (lf 61029808365607)) (lf 3342703)) (node (node (lf 15369281699) (lf 8486511165991677591580) (lf 15369281699) (lf 15369281699)) (node (lf 15369543813) (lf 136347495776314) (lf 15369543813) (lf 15369543813)) (node (lf 132507057660081) (lf 828752502127362080) (lf 132507057660081) (lf 132507057660081)) (lf 94566456066059)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1008906378532012043) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15503515811) (lf 7896017206044386557996) (lf 15503515811) (lf 15503515811)) (node (lf 1035945575865450695) (lf 8265105220901695832128) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 8121147495) (lf 999900283352629284) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187979) (lf 1117015860944044039) (lf 1187979) (lf 1187979)) (node (lf 11879702695) (lf 9150620983040286703660) (lf 11879702695) (lf 11879702695)) (node (lf 132505178595529) (lf 1035951066443415628) (lf 132505178595529) (lf 132505178595529)) (lf 3162391)) (node (node (lf 84023517546408279848181766) (lf 8855301930079440338968) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 11437512784544503480342) (lf 1026919679543509044) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364418591) (lf 9150666050922397696102) (lf 69825364418591) (lf 69825364418591)) (lf 3342661)) (node (node (lf 1318945) (lf 8412535038512355262492) (lf 1318945) (lf 1318945)) (node (lf 175926222913568) (lf 9150666024534118629430) (lf 175926222913568) (lf 175926222913568)) (node (lf 7584129097) (lf 6493992585651732906004) (lf 7584129097) (lf 7584129097)) (lf 3441023))) (node (node (node (lf 4630683653) (lf 136347495383051) (lf 4630683653) (lf 4630683653)) (node (lf 101166882275492) (lf 9150404810258172526636) (lf 101166882275492) (lf 101166882275492)) (node (lf 1646789) (lf 1026926276613275712) (lf 1646789) (lf 1646789)) (node (lf 2039929) (lf 8781650069469870669862) (lf 2039929) (lf 2039929))) (node (node (lf 11879456909) (lf 1117024657037197323) (lf 11879456909) (lf 11879456909)) (node (lf 91882494649641645491191824) (lf 98961147248692) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1761367) (lf 131949851967564) (lf 1761367) (lf 1761367)) (lf 3227941)) (node (node (lf 10268893333) (lf 1080947480969445400) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 100062672142390) (lf 12416639157) (lf 12416639157)) (node (lf 1153045214564843680) (lf 7305577262904345001996) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3244369)) (node (node (lf 123708011454621) (lf 864776895462899740) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602264933595480224) (lf 1117002666804314170) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 131957302001836) (lf 828753600967917590) (lf 131957302001836) (lf 131957302001836)) (lf 819740897712504839))) (node (node (node (lf 1253509) (lf 1008916277022687304) (lf 1253509) (lf 1253509)) (node (lf 26941055082509) (lf 8265042159511796252716) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465227) (lf 8265105225299742343240) (lf 5436465227) (lf 5436465227)) (node (lf 17249018049) (lf 891813893100847152) (lf 17249018049) (lf 17249018049))) (node (node (lf 12013707411) (lf 7379472332187444281368) (lf 12013707411) (lf 12013707411)) (node (lf 132504104607889) (lf 7896107282434980642868) (lf 132504104607889) (lf 132504104607889)) (node (lf 1761433) (lf 1117010363385987158) (lf 1761433) (lf 1761433)) (lf 3211569)) (node (node (lf 10404224882845061103626) (lf 1026904286380720152) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 16711622809) (lf 900819988146356278) (lf 16711622809) (lf 16711622809)) (node (lf 130307497681093) (lf 7305631306099873546252) (lf 130307497681093) (lf 130307497681093)) (lf 3457383)) (node (node (lf 12013854883) (lf 1008892084881031196) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 123152416636986) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957436235950) (lf 7010483408616565243930) (lf 131957436235950) (lf 131957436235950)) (lf 810742494416699403))) (node (node (node (lf 1155085) (lf 131950724382796) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 8486466138791496826924) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 16040714443) (lf 1026930674659786824) (lf 16040714443) (lf 16040714443)) (node (lf 3178765) (lf 999907981276201030) (lf 3178765) (lf 3178765))) (node (node (lf 99516339658901) (lf 8412535036313332006936) (lf 99516339658901) (lf 99516339658901)) (node (lf 101716973740197) (lf 8265105214304626065460) (lf 101716973740197) (lf 101716973740197)) (node (lf 16711753881) (lf 9150666047623862812768) (lf 16711753881) (lf 16711753881)) (lf 3359035)) (node (node (lf 88521223348365) (lf 810733698726395932) (lf 88521223348365) (lf 88521223348365)) (node (lf 69823350956091) (lf 8486511180285328752694) (lf 69823350956091) (lf 69823350956091)) (node (lf 127008828350631) (lf 1071957875780075532) (lf 127008828350631) (lf 127008828350631)) (lf 3391859)) (node (node (lf 11611185285) (lf 1008892086894460956) (lf 11611185285) (lf 11611185285)) (node (lf 47834058006599) (lf 900825483691229248) (lf 47834058006599) (lf 47834058006599)) (node (lf 1085498367919390896) (lf 8191120068630932701216) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 900818886352863243)))) (node (node (node (node (lf 1597573) (lf 1116992771199516683) (lf 1597573) (lf 1597573)) (node (lf 127005875364007) (lf 8855247897879028072492) (lf 127005875364007) (lf 127005875364007)) (node (lf 4899528773) (lf 9150548936441364922432) (lf 4899528773) (lf 4899528773)) (node (lf 8523800663) (lf 855785095410728998) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 123154631475296) (lf 1695883) (lf 1695883)) (node (lf 12819226795) (lf 1116987274044571692) (lf 12819226795) (lf 12819226795)) (node (lf 132505178546321) (lf 1035953265466703948) (lf 132505178546321) (lf 132505178546321)) (lf 3408153)) (node (node (lf 118209782145171) (lf 7896107267041817853976) (lf 118209782145171) (lf 118209782145171)) (node (lf 105015642841239) (lf 1035926878798266420) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101321423) (lf 136347898544234) (lf 15101321423) (lf 15101321423)) (lf 3260743)) (node (node (lf 53328528777241) (lf 819740902544556060) (lf 53328528777241) (lf 53328528777241)) (node (lf 106115691389105) (lf 963875879145439290) (lf 106115691389105) (lf 106115691389105)) (node (lf 1621357445350457416) (lf 936849887495585812) (lf 1621357445350457416) (lf 1621357445350457416)) (lf 774702701744422923))) (node (node (node (lf 1351813) (lf 900825487919087680) (lf 1351813) (lf 1351813)) (node (lf 90067113590792198824411146) (lf 94563100737580) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12175328513094792527882) (lf 1080969471202246720) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140754200477880) (lf 891813892698193962) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 1712273) (lf 136347898544139) (lf 1712273) (lf 1712273)) (node (lf 132503030849709) (lf 1035926877187293236) (lf 132503030849709) (lf 132503030849709)) (node (lf 12618104422856248672278) (lf 1008923971389489238) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3260711)) (node (node (lf 1253527) (lf 8412679151501408124952) (lf 1253527) (lf 1253527)) (node (lf 106115288719513) (lf 7896071254737473241142) (lf 106115288719513) (lf 106115288719513)) (node (lf 7181492323) (lf 8781316788803793485836) (lf 7181492323) (lf 7181492323)) (lf 3424599)) (node (node (lf 1008894837687255184) (lf 8486367050803601473564) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 4765294659) (lf 126450682921018) (lf 4765294659) (lf 4765294659)) (node (lf 69826572574823) (lf 7674638250666331865110) (lf 69826572574823) (lf 69826572574823)) (lf 864776894657298443))) (node (node (node (lf 1646737) (lf 1080973869248479239) (lf 1646737) (lf 1646737)) (node (lf 1351106279510409228) (lf 8855337969871575646252) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5302214727) (lf 9150548940839411433544) (lf 5302214727) (lf 5302214727)) (node (lf 1157561459784024256) (lf 1071957878195994672) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 801725406134829203) (lf 9150359763266782461976) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3959873587) (lf 900818888634728500) (lf 3959873587) (lf 3959873587)) (node (lf 16711868617) (lf 8486529217773582450784) (lf 16711868617) (lf 16711868617)) (lf 3326257)) (node (node (lf 18143888236565) (lf 1116976278525526040) (lf 18143888236565) (lf 18143888236565)) (node (lf 1414164371814629402) (lf 1008906378532192310) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 129757741858980) (lf 828753600296828940) (lf 129757741858980) (lf 129757741858980)) (lf 3359083)) (node (node (lf 8338730055520019054755) (lf 1116978477548535836) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940559313576148996) (lf 1035953265466703930) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 131407076245678) (lf 828755800259641370) (lf 131407076245678) (lf 131407076245678)) (lf 94563100622855))) (node (node (node (lf 81000834017446539126980612) (lf 1008923970718318603) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1433647) (lf 963864886713696300) (lf 1433647) (lf 1433647)) (node (lf 1712209) (lf 1035937873914544200) (lf 1712209) (lf 1712209)) (node (lf 3293453) (lf 1071971072872398928) (lf 3293453) (lf 3293453))) (node (node (lf 99516339626117) (lf 864774695634288664) (lf 99516339626117) (lf 99516339626117)) (node (lf 103915996881045) (lf 9150548929844295155764) (lf 103915996881045) (lf 103915996881045)) (node (lf 1818778) (lf 8855473108646722584676) (lf 1818778) (lf 1818778)) (lf 3522875)) (node (node (lf 846764701413228684) (lf 8264952078723155656732) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96111964126363120197550110) (lf 1008906380545622070) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365720846534) (lf 7674737324360576057356) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3408249)) (node (node (lf 15369281669) (lf 9150611967044938924060) (lf 15369281669) (lf 15369281669)) (node (lf 98531217785703672605851654) (lf 8486403099391829803072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 974947) (lf 8191147090228696973344) (lf 974947) (lf 974947)) (lf 1008905279020367883))))))
set_option maxRecDepth 524288 in
private def p30486 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1baa3aec7730ec91d5e3b987568e4b1dcc39247538ee61d4a304c7930c111d2e3c9875e8e071c0c3b747498e061d2a39dc7030e751c5e38187168e8f1d243b647438e921d72389c76b0e8d1ad63b586b48cc31e34330466b8f1a1c4a304c7750c1114363a1850c802f19ac00b46678cce005a332c665002d198633080169fab0d6c0c7828b06fd3ec60288fb09e7f033c0278f3e895b01cc256424580e60912132c07304c902260378088888701d4221424d80e60932123c073048d09260398248849701cc125408380de020a0adc07102b53af61e58ebc9d670104759408582ee0212362c6c504811a463c6869101d53f4e37386d38ee61b4a7c8c0431e813e1609c81209e9b0a147a6413d827a04827a6c0ad071e0aca363cf4d0d8d3ca601d80b31e81021603780b501091c0629981c08d533e1435446c18e921c021dccf910d810ec61dc864307611cb6381872c8d471e2c35146b99e5208ec35c4ef9850602a479482531df13f4603380a904ae00c403d4fcf8b120ad23a7c0730e9d3f36028856b1e593ab60208eac9f970a842ef468988361242107c051041d025634480949f93093c7e3c03b0166021a7e2c0c51f8711b40514fc1818a3d6623780a293433d6403f498d931a0dec4d04fbf8582028a7dec2c301451a563b586949f77179c2464fb9871e06a27dbc49b0bf93ed6387870d072d3ece1a1832a9f4b0f0c7d24f479e8e02527d8c2891e511ca63c687289f5f03040514f49812a3d2408a4fad86460e2a7d5c29701453ea61c789b49f4f0c2c1c5468d8d1a02527d2c5a5087d3ac62958eb08d071a0c04a4f2d9e5a083a7d1c10309691dde3c787770c113be603d8ef90d8105260a4817c9f430e3c15c4f9f8a5612427a3cf4704213e7614c838a9f371a6c3534f3b802e025479d86608d971d243654f998536177a130c1cf04c13e5e05084aa9f2b132409147158ef61c527c9c1cf04f11c8e38187229f231d243554f599eb20252342c68501293cf61ad80951e7a054a758c09509223ac4341478180e61e027c7c79b072d09860398261049508fe1ad823e9f1b0a641c34f8b80d608fa7c4c37707213e1e3ca86f98f1e1be27c2c76b0d913e0e15183869f031cec38186809ec31b2c77cc7490cfd09ae03780b704d63d823cdc74d0e111e060ea829d04991bde77c86f68e9b1e0c3c0468b8d1602523a0c7410e9a1e6a7bfc12b05e13b3e16e82f08d8b1b1476782b29efb0e4477fceff0ded3c4e78982ee9ef706dc1db4f798c3e14443274f7785ba0bba7bac2ef0dd61c3c3c486389ee70b7c1be835e8f231e4c3c88f189ee311c40514f5781663d5a7b7c0bb03793da616e8f689edb07342b882128d7b1dec35e4f6b809e02547a481189ed30bbc0ec835e9ecf1e4c37b4f65853e0e1a7b1c6c71e9a0ad2763c03d1d8d19e63c686789e4b3c9415a46758cea1e443274f61808a020a7a3cf470d793d7e0db83ba9eab01447aa4f5d830a05847adc09500fa3d66341878b0ced3d5e037803b01051a1e34380948e3b1dec38e4f55839a083a7a9c3c3097a100a7a8c07b05663d3e33c8f4d8f1a1b5a7a5c07508d6028a36ec6dd01291a6e3bd869a9e931a6c7a3c77b0d0d1b763448ec3022519a633486dc810f01bc04346978f161a5a7a2c76b0d513d0e21383f08d731ae41594f4180de021279fc18d02251a963c686a48e331e2c38c4f3d8d4a3cee3c686849e731abc0d54f3787160a641dd4663812a1a1433186a502a91a7634e876b0d7d3cd6358878d0d213cae0398f2a9e6719a43604f31836e14da797c7950ec31e3c3b04f2d8d820254334868a9e570a7c1244f29839a0832793c2b31e4b025436a878b0d053c8e1e3855c9e4302641c54771868a18fa337c66f0ee13bc60fe8edc8deb0a9c1c346738ce61bd20eccef10ded075e0eb81d90c213c7e10483109e3b3bf4788cf110f213c6e08e832e9e3318543274ee99dd21bda78bc2dd1e2b18e41788f138efe1b8e3c786e29e2319d43be86389e1f0aac1c84f0d85c20c0a785c0a10a493c26173802c9e0f03841784f058ca618fa781c6150c713c0675f802c9dff19d43824efd8c42193a77dc1a707253be633a870507253bde1c98ef586261bb638286e58f261bb2336c6e5072619b43844ef38f223bc63c986e09ddf0b6c1784eed821e0c4a775ca810a0e29a23bcc7790c111a8606e86108ce319c43504ee98f261df2773c66d0de20c4a39ec7930e793b963c186e4858b0b5c16280a29dc7009c014854c848b0a7c12244ad853a091a251c4a3013612b2770c62106f60c42132c1cf04ca091276fc4cd01bd3b761a48edb86ca0c0276cc0d3020d3b5676a8ed79dae16242ca8cac9daf32d42c58caa9dab3294651858f193d3b4e5de8bc30b2a2f02768c2b50d731ae4767c78b0da93b361b386469d97026c0df4ec9882618bc2084ec78176050c0314ec58e3e3b0e3b5869c9d83027c0164ebf83a2074c3084ebd88e6104275dc0bb027206f275cc5f30bfa3ade14d8eb588fa028a759c0bb029610dc0314eb18f161cca757c1fd0ac93ab605f8435886a018a755c46d085e1042754c36f0c8d3a9e1b486468e9f0a84124449d8f1e1d3a24ac495093a028a752c64d0efa3a8e3c987909d43186431c4e9f8c3618e274ec2df06ea0d7274dc1d5053a088274cc2b104b13a5e24284891935) (ReplayFast.packedGroup 6 0x4ac7cd50ed87de01242b150eb88ee0f3c221450182a210ec28050e98e961b82873c15106bd439631986109d9b197476650e3867242027bdc6450c823dea870c3552191437e2a1855ca1bb0b9407a8306a1b716ec29f85a687cb0f941f6802ca1b30dec1c950d7808e022286ac629219120c64188754a1a701bc03985b5040209ea868c1f504e5433e0fa8308a19b095c6b250cb8c5218fa864c6570c7d431e0dc83baa18b16c432350c38ea61b9a6eac36700de01cc1678dd4a1830b6c07282f0a17f01bc0388180a17b0da403780712179363e7728f769aa31dfc3718f769a9708ec0398d4b1aa205840b28d8e9aa3352c03780731a5a057c6a850bd836e05fa85cc6271dd937562d982789b1708ec1b185a91b131d7437e4d4b80de01cc0388d4b1baa05a46c44d559aaa362a853c021024e135c0904d938c3642e26aad0a71b2605946aa50bb8df21bba773cee70f2d362e6c58dd6a16b42d418950b9862642de31c90b58ce61e22859c231077542c603a80710a0542be30d82df05e242b63c783129def186c16f83751ded42ae037807102fd353e0b4815f1a9d42a63af8796a0ef0d9c83b4d8b9b1605a46a650a782be058469950a583b6077430850a38a661492850c0c50951118603684610d05098e05b8263010d427e30e864ca13b0e8c1c1509b807e018a84cc5990b2a31ea639c58f0b26162c63950978b7e321a3c8c7910ef9425629e8554a09b11242228d349f17413474f4db9818602d469d43179ba215ac6dc430f861e180418b4f6184a601ec7b08f8aa1270a641c1509180e60a7c0514f49809e3d22847c04d0059423605d814b00c5422e2a490898c621842363c28105661b1c7c5508788ce15a41ff4f4f9e9e0ad2842c4c5210711e420b48ad88e622b2840c2e106da0c0a83fc29f070509b613680b7010d41f6322817d20f714cc27f50799dca1c22728c23b0b7a394278ec37d1e3941de16383baa0eb03dc181504f83ea0c0281dc0d502b522a62de864c8f93413c3e484e7115122b61e584129123194c32348718b6217f2418c6eb05dd1f263e48870900b0ddc1b047c9915a1dfc81d88910df2142c3e48805106141ce0fe8304a0e318cc267506f8cb60b4c2fa506d86ca07f4184506b8cb2191a834c2db06f60c4a456cf031159419e1b28646a0cb0b8418250638e961b32830c6fb1dca3b3a423c50f09fd206e2de85aa900b22b4034806b06c63dcc1b082dd10360dcc1bb8805108e0cd41b6865d20bf06dc1da505d8c8a190c2f9505b8cb60b4c1dd50598efe18e282bc65b0c8d414682882f0a0ab040425a50538a8e151401650518c0218e2827d03b1121412e8258536a09b1e6c1c9504b836a028a824c103060d411e158825aa08b1b4c37e504383fa0c02820c2dd06c540fe0e78246a07b01b40359032a077141c438503986920c2281bc2c7076540d63a68638a06714f42d65031853e0e2a817c0510e421c747998687001a083a816c06f016a028a815c3c508521042814c0b9204f011c7a050258cf21c6a811c0c31eb11d9602784bd0eca3b1408c437f850a0e3c34586c106fd148e29184fca04303640ad501f813602642ed501d81ba056a80dc6111d7e00b42a282068227064c1868112a033147427e501781aa05bc0ad5015815600cc227807e9ea709440e58f52a027011c04350118aea15e4308500f8a9a1842806c2c7010d0f361e686109e7b01ac1458f3ca0170db418043a9875e0ea4323500988da104a803c60b0c7d40161708300a00710c4031500188b61a0a2f8c6ed07210e7e1cf83828bdf17c42f786469fff0a343434ffd814212927fdc35b031e054a7fcc2991f813fde1df83fc9feb034c09346b1835601f433c86b09fe7083c00a83fe9fe30a0c2b585e50b993ad61538eb49fdf01ec0748fed8d2619ea7f5c69d04213e967d280e89fd301f428381aa9fcf0b741ae4fe5889e01f27f1c46d08213f8617786e30e0e0e427efc46d09493f7604c838684df09c4137864687430e843234fdb898a10427ecc02b07e13b46141856b0bca3b441074fd781d604547d2c6970d1d3e8625e81189e731a0c79c4f9f81e207b40164f9b822a3e6c0aa4f6d899204927b1cebf040d3d761df83fe84ef0a9c23d80a284e709dc32282729ea70a047b182409ea302d40434f47804e036c18182069e5b0a9c05146c580d609440e586c49df3030c0df49a18e1a0e4a3c9c3c90c211e3e37286e08f1702a401882570f151e3606184a486630cc4091408580860212198c63306550ca6194860d06611ae602886b88d8b0a04362478b80ce3d423c1c0671df11dee03389a08ef30144796477580a23d1a3b9c0a71eb908fe035823e8edf116c7cf476d850a3e823b5c06d1f491da60298f6c8ecb11847a9415380d2054a106c051041901fe033807e848301ac120415580d205520abc06902ad0ffe02983fe80f7019c03d43fd80a60ff2201c05308051006029840084270144109421180a2084208cc04f023104560278114822f013c08b4113809e044a21ec06d087901f6033807c848701ac121443f80da10fa3afc7830ef11cfe3c1873e8de31e0c37847518f061d42397c78f0e5d1b3e3c786ce8ccb1dec332475b8ef61d6a35bc77b0d6d1a4e3bd86928d071e2c34147278f161da2387c78b0e4d1c36387870c8dff1c3c37f46eb8e1e)) (q (ReplayFast.packedGroup 6 0x166c63852359a0a166464052338242133a4c2c9850a162bba918c507189d48be2848a08931714244c5518d81ca06748c6522d8456160a915c0f909f148a631892278a961842912c043016e020a911c2db1e29484625a80e10b0d0bce772875105e648442aa522180960fc290fcc2b243b14244e1521b8a8e07bc2af52198a0e27ba90bc9ff0a16329290ac1a711a5484e3178610a187430c84a521187a644e2907cb0b241b14244c45209a412482e4ef850713e9482628585091935481e0569114a40b0dec74f919b0efa14a464acea31df9276664a85070a122762901cc9d1817302c28589ba993b141c28489b6992b325428589ec93c3278464e850b13ed2786283850913c148066738ae98a0e329a4bdc97b15d2142c4bf497b8a0e14244bd498195d6142c4c051ff809a012425a51fd8b623c8a8fdc35505a608da797c5c3239e3cbc84f51d58b6247528fccee523ad3a561bd8e94a3ef06bc0c1464b8b861874325505985b61ddc82c51f58e861c828f9c2d30bed47c6288864aa3df0b542fe51ed85a60eca8f5c5b923b5430e86182f4a3d3441c8cb4f999f3217f28f3c631065d47962a191c78c62471a8f1c1e51e273c4c74f4f7585b63dd28f0c6530ee13ef616a8fbc8ee318b43b851df843a3eca8eec1e51455476e15585f6a3b307948ebc2db05dd475632985f2a3a7446c2c182230bed47460f0911aa39f14fc2e185a6a39b01147a051cb85b646fa8e4c2ab04e9471e10e8584a38b0b2c8da518d86f646328e1c0b91e8147061e7854ca37f078417751bd9e5209f28ddc46b088546e616585fca36f0f2c2398442934326843ce51b583f209d2789c2db1e2546ce76782f105b62cca8d8c1a3033a251a8bcc36722f1161e2c38638a35f16542cc8ae0a35b1d4484a51ab8b2a16644e851a980ea00b4083915aa2d345a44de51a7833a466a8d2c5950b2e320a8d1c6fb206b185481a51a1867a0ca28cfc3751f1546760d1919b86f63e2a8ccc6550c8d3e3e7c78638a32f18841bd864ca32b08742c1519383b23f9a791c3cf1e4507760ee81cf0abd4646779864ca31f030c255518d8cda3bba8c5c4770bb545ae163916aa31318742df864aa30f052c0df4e5d8c5215fa6fdce5b1bf614ac72e4c7b8b7a170c63d5185821e37328c1c5bd0b8633aa2c3c5870efd460608f9070a2ff196429b517da08207647bb47918f2218e22d7c53f0b8616ba8bdc37717c945e6163827ca28b4514640511da23a3a7a8bbc75d0f3219328bac1a31f1545ce2df909ea2e3164c66f516f86ee3da28b6c1f90ac945ae0fc827ca2d3067c4895167885a160a8b2c37d1ee6458e7c3864c800b0a140024f1d8c423c727cfc1fb1f3d3cf60c78f3c9e8f034c7a3478380a21e0a358c0a70d613d860548f60847f019c11f516188de14923b2c1950ec9450e0379142a25700c489550998b1642627f2c0ab1fc93ede32c8fb68edf02bc3b7476d815a1db23b5c45f0ed51da614687688783115c1e0507586da41d2897c02f225d443632d910ca2bf036487e515786f63bf2836c34920d9099614f8264a1a70dac86950e381ee438a134c26922ad1fee2d885e10ff621b28abd15322ae021a8aec44322b70f1c25a515982763b2a8abc01d003e091c0508442a2ab01a40359040a2a7026404d82470056110a8a8c47d0542028a8a7c479098a40aa831c1e504b91fee3fd806700d61f840f2887304ba418c81e47fb8b6621d23fbd1510fee453c40387fb0b3620223fdc7fb09ce1ffa8a8c4e50ffe1fee28387faa29f16c440187fb0a0e1ffc27287f70b32139c404514d8c1e16127a6c2511e9917ee0e685faa297188c30c861f1a3545262cb85910b3634028a3d14518fe16ec64251458b7e16f463c4c738b12165c2ca8c7c98df31d46398c6ea28702cc75a51418a9600b27f1c3c51fc512b632d85f887830f04222843c83ab0754256513f8072108c2a983dca27b0dbc2ebc659223d17562ea80a10bad43e62b890f8a27719ec35b81e8a273038425a4f119e22192a358c02f0d6144de0c380ad1e9144d60ca84bd02291a4606486910d3144ce1588396a26305e4323512f82d2029c03e46b182d21ac27f6c02f014e3fb2896c56d050602b48178403001e0054880512b84ae01fa894c5b121bd449e0b88f40a24b08ec74e51238b7e0dec84f5121839a1de27aac2891ea9447e2d98646a23b1dfc3718eee8e3f1c7c38e8ec30d0e002c08a511b8a86157a3b9c0690ee5446639486ba8b0f1b8c17a45838b0e182c2c14dd3830e374a72bce3f04a6395a7f6c1691fd9445e30a864aa22b07248804f1986ee3c62889c3c308793fb603e8fed01d544463368ecea21f16c42ae510d86ce0b3c1dd43418c5a0d048644fe18b6a191a74ac2db1fc10466109869d023138de0e28369037d38ce74a8e330ad238da74ac56d0ad63a52885c4d50a4944261bd8efd220f0e44882c70d0f39440e2a18584a2030a0c3bc50ff8dda0e4a87ec4cb027e048a87dc1c921f30a4410750f7807602cc0314fad88f6104a365c2a31f591aae04d80990bbd08fe14380a90d0d00161ad8253000a054c00180111ec100163558f450d9619f411f800500f53d861408f60a1eb013c0ca868aa1e70f3c30850f1812e0f1c025802c826b04d409145fb8512084a2fbc5f70c8217ea877c17320753e6e0c680cf02be) (ReplayFast.packedGroup 6 0x4d7e11d8fe6800b02a4002501ba03644a41f393990b62486c9c0501ba7324df42d8921b203619642fa85fd09324d7c2ae8545096a177c079809d00594d7e9be85b1203619642fe83e72732486c297933ca0374df42d8921b2036190c9af501b8b62415c9c49399273615942ae84b50c1e182c079901aa7370f9c2d8905727124dfc9ccc5b1272f0fbc93e537d8b624df4118911aa72b11e427e53938a5e13f29c8c22906654e3e307860b06594df611882d50b6215941f7806309d20b0c2d8855f0a8e0b542b2901307de0f9c9c7864326fa4cf29c7c0f91d66060a975c61525d54e361b481b7030523b61bb88eca0af0da482b45238a46028a9c5c6310b093ff61f78ffca71342fc07c925a83e7151c0f9855ea70f1e042c093858ba609329c1c09903894e06858937fa68200b29bed3290be611f42ef5345a68a31128a5c261049a026405082a1094a17da669d14b19a50e563cd8394857f09ec13e82bf04994dee170908aa3230ddc8c88f76a6f308ec4024259847609629bbc51d09fd43a687485a8a6eb0fe466e537384a20e429b8c3e7096943361288fe69ce3141c5e14e398c86060a709ce39219a384a730ce611ce21924739536f8d5617da9abc07526ad4db632185f494470dec1bb8a22a6d70ddc1af5369a6564392559c37515654d9e2c192f51d794d960ac84fea6c70a541245273a5ea49ca9b0c23b06b94d7e99686ab0be94d76355932c9fcb00cc7f2535b839e092a9acc0d902414d5e1e3802ca6ab0a9c1c55353819204529a8c2cf04f94d3e14f824ca69b4cd4510534b82460cba336c66d05dd4bae8a592eaa69349d42815347854e177a999d333153d41a63109068a68b2fd41ba8b9aa6870ddc1c9433186620ca29a0c159267a4cfe9468502a67b13f427f844302b23b023c7d1d70f1e41a2996c5fd265a17d285ac615216a3c0a97fc23b25fd4c96318932b0c214c3e9879324a6770ddc595533997b614445e75337878a4cba99acac304762c8a999cd1f04762fd2998c55f0c1e15142a3830701e303c4016532f85c60b940164ffd86da0f9c7fe532b85ce4caa784d1811e124392996c47109494cae174802ca65311bc25253278bbe17da752c6151d493c4630a8f109ffb040c99041dd83ba3ff42fb5325974e0df45a44ffd9ffa093260acc150a0e30b2991c3770c9e3e1c1b05321a1ba0c1c171802ca63f2fbc2e18beaa63b16c415081dd04994c6e319931985d2184278dc6331e35047608e8328a62f03dc184531586ee458c1b0531386ee0dec597530da32e4c34326531186ee0d72485c37512154c3e1bd930d86ee2cea985cc89090632da984c6f10f2d4c1e316930281af035c30852d58c2a4b52982c09b03894c0e174832aa6030d1c19552ff9eee0ddc8c952fd85ba0b6c59852fb838a05ea97cc37722e5334e30b8cd2a5ef2bc42418ae0a5eb18bc2c0490d97f22cf4087890ca5e7185430c8cdaa5e3185430d8b98a5df060c05c9012a5db16dc8cc52eb8c3a33421c4c09907114ba654b81e516394b9e80984b4a5cb0f1420a52e3964a165c57152e18a7a169a96fd09b046d4b762c68d16a5b70d2482d52d986f60e4296bca9d03ca2c9296ac61f0c422dc2969d1050c9926861bd89a1232d19d62878674a5a3141c57552cf8a0e3292966c65b058a0eea965c599158d4a2e3178611228315248a047418a964a2a25fc61f021e455c3a084be8f2318543c851ed8cb647b2964cf79206b40d43cb483190624252302c7511dca0bd417780e10c0a4ab695684b4a58f07b40fd802ca58b18c410e8549080e1612961c2a725830a8c2c152bf86a6416a944c63325114af62a49212a5773e0424550598c36416295cc2d5093e17da95bc6210c4e33128f4c37b0b7a47a295ac0950e261462947c4eb15b1460e8c1928f19f147e60f291f8a56705440be52b186aa4352957c10306054ab61e985549de7455c77991d6a2ef45dc955c53d0b514aa677d92a7a0f20bc2952c6e30d3d4a8e2838ca0a543141c62548dd834e237294fc5b70c8d3d860e68f60a53b026c2924ea59d4a18e283ac34f20e9410e1a89042a53707f42b0420581fe0814183529986aa416a94bc51123114a567a89293808e0602948c3570c7d05362de9196829305340a44fb59f6a1e72947c5bb19dd4a3623a8442a46f054491b528b842e1612944c3431e354a1e2a18560a50318c494052858b62446a941c5b10ac94a062058584872f069c1cb527f8b6247427a8c17d1ea20602844c543211149f60ff8564a4f7188432652798a7e170c2d4527785b6186c188527588ea1492939c4110b0549c60918328a4df11d4922526d890e122456a526b81e612d2934c10303fa0c1a933c53f0b7616a2915d22b096949962c2857f0436176a931c50715dd49862838af0a4bf166c56e4b219642166c56f525d87d213e292dc097038a42aa92cc09b2025495e2838c12a4ab141c497525382fa060405a81c4a4a30a54123524f83fe1582926c3d100593cd60758f350355492e2838cb8a493141c65a52478a0e32ca922c3c70885490e30a8f14a22f16f488b51fda3fa110a920c2250c7d48fe0d983b6a3ef03e48fb523d8c6208742a185809e0f181c783523b8b6222428efc63123bd441e883864ca47316142c0847b08213c1e78384b4a46f065c0be5235879e1572638d2350b2a))) (q (q (ReplayFast.packedGroup 6 0x299c24d901b20ba17dc111822f0b0629b4123840b080e46dc532802d021e3d1c6e38dcd0b4a36ea95cc5b914e647ee1bd8ea4a3971f8c1b282d3069247b48e585d30715472e95c85f7092e028c15191669def3bdc526836505a60d248f6823704360e2a77bca2909da139446c8a67034e134c532810f1dee28fa8dfc4e514cd42a60fe85430ac24a1453790438b360fa452a49d793ae29c419d862d0c7e190c8028f0d009242a453782e10fc6410c53485970b12295453592c5043a4b1c7a3832e93af275c3abc75714d5275e19b82e10fc618c410e832b065e461c53485950b3229bc52a92c513ae4b1c06c8edd879e18424ebcedd13ad461e0fe85430602436e322855ea1530cec78249f18a9210342c249d7846e0b0e16183868eaf162c2c9858f14d2295453781fd079316c41f4856481df16c40fe921b1d5e157c18283c9009603bc0164745820642022acc54314d2165453784b70a92299c3a284fd14e646dc87584430a2211ac2ac47458a1e150c534859914aa16545378a730a4a1744204846f0ab317dc2c182ab05a6293410e910914510f3e27f8503079e4a32223d0a90c9d109628c81550d4a1d120a2c9bb084a19140a285590eae27d44eb844713e5275e94c80bb230d111e4eb89f10c8219144f791bf055616fc1a08995088e500c84f44478f2a1e643b0866f21b6111c2f551bf86aa0eec2c489ed2192182c75985608eaf15644f784250eae163c4f947578b62162c4f64559884a051432289bb256227d42ac85b305a616c44b789ed0eae47b411b821b043a0e2a2acc9bb084a05144f992b113ea15644f687250b362722392c54307d215822acc59513e905164dd81e10ab227b40a289ef256227d4392859513e51c960a289ef256227d432286410b660b4c4b7859913921d5c39283b28eaf0cf41a4899523c625fa392c37305a6416c39285f70ca316e475241458c8a190430e853b0b1227cc16989f10b861d5c2c583b313ea0dcc0a291e112fe43244ca862b05b6278c32882ee8eaf0d542c589f48ab3191432081fd0b6215644f8897f13e61d5c4f791bf05ba26a28dfc1fd12fe46fc37386e10eba3a8c86d91890f8b10ec3c2c50f09f91d5e0fe897f03c24ac44fa87571e2626523abc33d043a18c49c5858108f6176c14d838107650516958864505a64b6c8f690c90c1a0c0c0a28ecb037e4d1c06185f68e4b030c03081be8ae70d949f9442593761c943bf87850dc61d5c3e292b113de18748e589ed0a7610942b9858913e515ce95889ef0cae0d5416991fb0bfa17d48648209087216e4315857313920fe44f144258e4a1dfc37191cb13da4ac44f78589084a27ca8e5c355068243244ca860d0c163bc42af91cb12fd1f163e289baa7fb087411b47c593ea1854392877d1d461dfc3b087c513da16544f9865b05a617d42dc864d13e20dcc95589a906fa08ec4ca896f067a0d9c1d947c593ea1c943bf86e30f8a27cc21a81e103fa50123e2c58f0b3627bc9df89c88e4b1c943e289f327fa27d42c7859513de446c4f653fda5620d5486489ef0c16157ca0347c58e4a10d44f682d30cb617f43e2843913911f162c6859913de4ac44fa443585a6196c94285fd0bea159423885df0d560a9411b8353008210d2392d3ff280227cc9fe842585a6196c4f781e106aa478486485fd0bea2654305862b08fe16e44f187c513da07f42ae897f07a610cc16d89c905de0fe4373872508491f1630e853b0f8a0d944d4897f05ba0df47bb86518dc23a8c37286090ca212ec1895401a7fe27bc2c789f52802501e2c489eca80b26a47bb897ea80307840fe897f068250044ca879522e6500e1be89a8a8031b8c7bb89a8a7ff4ac49fecf0313e91f163e292b106aa195c4f783b3077616244f985fd0bea4fee15393b0a7f34ac41aa834127ef3a6c11b53f5866a3c329f9c33520094fc67b3835e8f1f18843c74ee78c423b9c77e4fbb81623eea9f7c445227d3d6605f8f58a7db117c1e183fca7d7032c0c28154873b0e9c1ce86469f4306547d04dff887202fc6fec52f265136c66ff8dfd097a36c29f4d3d90e0d4f9e30c8f16a7cb44e478b53e38e2a0f729f0c61f1dce3de29efc15127a94f6e9ed8332a7bb44149a150e785be439a9edc3730f214f6637c93d4a7af0b6c9d553d585ba0d7a9e9c1511ee54f4637c835ca79f04ac1c953cd8c1e182c19753cb85ba1822783c6e305ba3c1c30453c985be0dd418853c78b66196c16785f4a78b0fa488753c3a716183c19953c18b624efe1f490dea77b0a849ddd0a5049945ae1b3916a859b04ac166531786da4c5a96dc36525b508161b682049e631974798512b8b6a45b236ec0a9225507ce2da81f2826b034c09a46b9809e1b721bfc18906fd08f611e86b88e3f013c38f42cd830e4d4a15ec2cd057a028a9dcc54908214ede01e8062a09f0dac82753b58aba486c1f253b386d6191a9d8c0c31ee14ebe2d8855ea75b0b749d5c0e51e294ea614d8faea54f4a9c9a14f999f3217ca927c2e905ce150c96283e5249e4caa9d3c5b103ba0db40fe855f0c1e41229d2c377220d4e8e32185fca5f701c4037809725f54e8608d832ea63b0b741bb866ca0370b0c2e985f683bb16c480d836f03f20b2c8e2827d010241ac98e81dca73f150c9cec631043a48e29cdc54507ce1572846d08d03054df61b481b720b5) (ReplayFast.packedGroup 6 0xa0c02887791e4a071c0e6824f048a34b236ac2331a61100669d8401236e34da2e7d1b71a7110062b484210bce02c422c840107fe1c742e744018bce02c421084590802173e39b946c880300542f382870162100415a824f0ad21af41078d2b044e34a412881d51a5910062b48421050e179c05884590db21b5436f871d0e4e1cec84384010b9e12441de83c30a2234e49468d3ca8db3eec283849082833db40a08d30a8d743e469b5061a0c24f52a34c0f9207550c616a80bf0bf94d162d982cb28612e968bd8c3494a72e945f68375172129265c48c3706ea2f9a512ca2516860df45d14a2586f60ddc5994a23974a0dec1bb8b349217242c5128a3b06fa294a485ca2314720dd452448fd91da242c48d48ed91da23f2987d30f2689519e5a0837d17413696a338da5089634eaa33c44f088a34e2536c44514d9008e011827aa8cb3e0424648ef9e921c7c009c01307f923b647688eea8c72aa451681e516e951861bb837b16614cee05f93b698430dec99d4bd197a22dcc1ba8c20a8bf06744d0545d98da141c62a545b923a141c4905459969a142c4c8510b89ce442a433c86706ee209a85fc0f7217d515e74f8ee91d3951460fe9284a2d716d48b540238032008ca2854558a8613449ce545386da040c85f513ba276455aa28c2cb040d365e12a82531b2d513e16585f4a89b1834307857ea89708ec7be52a785ba4a9a21ac5b10869395e11d88389ae3395c6b8514d8c1a4532a24cd290aa634d2a23c09d070d511604e809f0bbd40de1b39036a88708742c2860f06555106321864523714ab6015802905d5180e30192aca87f087416585b3046e0d0c87b827d04e6190c2fe85f5017e4e1400e8062912316cc448543d86ca4372a1dc15b0a0550e655b8bc31e262cb2a1bc5070a1626a2a1ac27b286702dc7a0543186d607d413a52d386ee4b4c9a1542f86ee4fa49a1542d8176426a08ac0c9032a0452a15c0b908d6129a0a2c14513ed50a638c8710a84f23ac0f28954a763174c9d854258ba617d2a11c63106650d8e16e823b06c550861a491eca3930dd474e839104724722a0fc4c51d79507681d85029fb300747ec42018b6a080488d541b83f250662da855ea82f02ec0df53a988fa4ea2a0ac23700c20d6258cc4e507e1287650e8abf04762c6279ac0c9030e3cd2a09c37d05be0d72a08c47d2809503e19b9004a81b0a0c51fc56d147d2e9661e8ba506fa2d12a05c2a10499502623684169efb3a741ba8f7ca80f0cf49fe44c18c0e130289dd10521b100c6018825722761b72a02c2a70bb5500e1b4817ea803429412342b384a60a0415953ffa14a09127f1c0c5094d109e2138fe2a7e70f0c22f83fea57f186c30c8b4ea57311ac92251cb8b66298403c8c52a37f056c82ec01b20b942a616f835e8d8f072c12886c68d8b34bc69486c51a59417601483f0a0870fc4803c02b00520bac3c94f75825634c276cc7170d01371e2da855c919f27bc46781a7137d29be06c812294d300f476c4a6581760712526c4730796106251fd02f07fe243e00780150ef1232648781a703462322487c90f033e26e2514ca29185a246c0cf89c4945328a44fb819d129d28a60d381a311a928561e7850309fe49bc2b049d78b6241ba46cc04f00a20c523f1c69b0cca12bc9a947df86a647b22acc0fd061113864eb81dd94e2077453785950b1e29a4535854309c215840f087e289c3275c53881dd14de16548218a6883bb275c53881dd14ca18642708a150ab229542cc859314d229ac2d88543250a07847ba8a2927364e722acd1bf0ab213b43ef89d714e2077453288d9149a3a843c38671034e12d407081328fc7275c53881dd14ca138450a861924211f7e2708a1513ae29c42ac81dd14ca1f7c53485b10aca0784750877f0dc61f8a3efc2d309c228544eb8a7109da23640ee8a650b1629ac750877f0dc61f7c514833d043a08dc0f087e39eee28fa3efc9d714e2162c2708a150fc6079c0f1855103ba299408784e1142a0b6c4eb8a710c321f843ef8ea11b261df43728315051e083c35d9059095e12c433047e389c228544eb8f1314e115664eb8a710ab229ac2c583e914d115660ee8a6513ae29c42708a150ab228a416d8a7309da23640878dc71b2515661f183eb0fc64cac31881dd14ca275c538861109ca15627a3c1af06d24afa4b6c9f126563c6a0eec4d309c228544eb8a7114aa166c537859914d207744b68a730c2a135c46c93ad147d3bd60f08f1294db115c2464a67809a081a4ebca6d13ae139c53349d793ae3bd41a28a289deb13bc46c89d709c22854313810f06aa293477a8375147d3bd616d8ef51df53bde2e8858093af138450a8a7313ae18fc316862b1452299416d84ef09ce2364533810f27c2371e1be8a3e93af29cc32086530caa195c5378a67149a13ac52a85970b2229a453590df13ae29b626a8a6493af29bc52a859714d2164453585430abe07842708a15096e14447798a2907ce4e72270c4e114e21d5c5348a6d0ca629bc2cb89d694db1384538875714d20d4431f862914d616344ebc4eb14a91d5e1a881fd0eae0c043228643200e157a3abc60d0c1e18fc320855e89c313843ab40ef869e03ba270c9d7145242a453485950b3229bc52a8ef72396293453981ed03f64ae41bd8a6d11b213cc53392c909c22992536c7e3240a)) (q (ReplayFast.packedGroup 6 0x34f469c8d3b1a7e065403694910d1a3dac39d84b70232105420d84291a6a178c5364119822e11e469e80111a4611540ca846d1a765244063828b08e634e403686b90252026c00d840900c5045e0088d23051600a400d84310822104c25b8567023234ec13b8327017e349c0318187043604a408b8d2a823300a4218841128ea524401484310826159c20884b70022348c14580c7032a116c7b580690016349469580dd0aed036634e85fa811b1a9c35e81cd061a0832008c02901b2046469f8011011a34dc12184fe811b023408c8d3f054a34ac0a082a11a5a073414594488283023408c8d3f01b234941538d33054234b41ad8141018e0a5e14e86ba8023023408c8d3f054a34ac1508d2d039a0a9c69980d91a4a0a2c2b380110772083a08cc08d023234bc14a82971a5a34ac15c86bb0832159c7aa441985721aec04681191a5e0a5c69582951a5a0734a35808d023234bc14b8d2b01b2349414c8d33052a34b41ad80db014200a420c8edf1a7a19242b58bec85730364692808d023234bc14c8d33052a34b41ad8141018e0a76352815682330364692808d023234ac1518d33053a34b41ad8d3304ee349c1c7948d0d8e51fa08cc14101b2349403481191a7a11a42b5948d05711006a46857105734454a3e41198232117423384631a7634dc69c84cd28ed0466028948d0282023406c8d2500d20a2c34586691e66046469982771a4e17943b641198142026414f8d2d039a43e408c8d36828303642be8d24811b008415c80a3028234fc28d8d39011a349c0618faf080234ba046c51b1a72176406c8d25030a47d469581411a7e15ac8fa8d2b01b23494034828b00420ae405180a5011a1414699451b8876036428141418572023469980db00524d1c2b390111a6e05042218d388283008415c80a3014a023469991f51a560364692828b08be146c69e81410afb0614a45414180d21dd418581408a3701a40c885059f4e1dd215cd1f51a5614148428d2d039a115406c8d2500d20a2c15c8d3708f211ec69e8d3f03223f3215cd1f51a5614148428d2d08aa014406c8d2500d20a2c06382b91a7e11f423b8d3d1a7206441e180950d1a3d1439681550a1610f215cc1cd08aa0364692828b003643e42b886c322421c8c0c882b91a7a0f0c23a8d388a0b0364a488d3b08de11ac28242b988aa026c1ff841b027e018a008c18f018e0042046c0d91a4a063c0468f45018e009c12680111a59090e2669488811b02340d080d91a4a063c8fa8d2b00a201a406d828b005202541218d3d0572116422b8d371a7213348088a4c857300a406d808d01b234940c78069051647d469580510342025401084550146090c69e86db0d7e009c69d8db91f82349c697838f057217842ee85671eaa173a121c45b08ca34dc80894831f59068601080a52922028c2388d3a811b0364692818f018e00840138d3f04860294a4880a31a7611b4237846b1a6e34f469c8649011a1cac3b585ce811b524469d846f1a7a02347a2871302aa146c0ae85270342456469342439a7e47d4695856b01b234940c791f51a560a2c013824d1a5a07341ad857d0486169469c91210bb300a422a84428afb031c3648f4502ad15de2bb857d0c21173e1268d2c8af702fc69d4327804202fc7e1428ba7de0a2c69f82870b9d0a2e9f7827f018e009c2bd847108f611f423b8d3b1a6e34f469c828b04420c2c21083271a4612f47d08ec527d90c9e01393ef04fe0a2c1108327064634cc9de904c851715ec2b384771a7211f469e847b1a6e4fbc13f80c7004e0934696828b1a660e2c365830b0eca348a2bdd3ef04fe008401380a3049a34b41408d2f0bb215eca3f45d985aa17629f7cd2b051234b413f9085804e0932758c18b1d6141361458d2c88c30a0c13b8d27015a11ec0c38051086243d42b38413115a42141de83c51a7234f469a8461209a1c4489f50f5850602b40c381c9041e1aec35f8f330cd61c4c9f78d3d08b643d4295806d1a723af425b8518a7df11ec262941f229e104469c8d35077a4fba7edc29b1ee11c7e38f83fc9b4b3f6c1e583c51a6a37fc69d8da50846053c48e4fdb88f23f6aa49c01f00c55246057948aa91f10747fb548d815a522e13b8d269fe340ac25a470388ce11a422e84631a6e34f469d8d39085a507a2e7cd2f045234c208cd0b10146424413f82a3053234b46958d2f039a046410786c30e063fc42d285cea91311ec20c459f9a6a0efc2cf51f5845a34c27f5c5e914d909de75984b4842747d42d141179fd6045a08cd0b10ada15ac69b82771a7d00461ad8156801b064c027830d00161a1c7b586bd0022084a005c00b001a0462880c06b039a4402a43cd3f08ce11a469b9475898a34f22bdc06b0af634dc02980a50136026404b80bf017651ec69d8d271a5e11642f4828104a23c940c594751a79521606d86109d63116c7585483885a34eaa40c45d1a750e7e1cf8d30a8ff34c41128d28a8fb1b54694547b817a028aa3cc189050a1a0aa3bc3cb1d55423e3c9908ea8eb061c0c28d231a4a51ce09f9471899229baa37c13f1f293d662328f591a7951b669782351a61124605885e9092151262b6820e8b3f15a469a9449083e421c8fa859ea24301ac890414f829e34c27acc45f08b234e469d80751eb11c9e2f2856b0e4e01ac0068d2d1da20a7c12782488e4f) (ReplayFast.packedGroup 6 0x51847c491eb1d490a5607081031552518c17a428b96a24e9c2cd8b7a84870a2c586836d04861834934428b848618c45bf861305b618e43bf86e30df20bbc0f0828b0b6a33d45448bdd06c6054450a428b8c622dfc16d8613048618e43bf86e323a20bba121cce70c5e3314750877f093a1834317863116fe090c586836d02060c1c0f084b507a6425467a4243998a3a843bf87890dc61be438682430b2a33e2121d1e315120dbc2d9864723ae196c0f08c2d23922f7211ec60f0c160caa108c5b503f2446a008c0ad002108366d581611a8d068647688fd06f60df447f415786d20eda0a7c03d200505060579000827b0d949fa413b98de42646398c86822f0f14208409382520482008c2870d0d0036a3686d5002234fc858800d1a7602fc049846d014634a414e85e504fe523413b8d270ad607241078ed10d7a094436c8d2d0eda0a7c6994011a162003469d80bf012611b4051948d055609dc6938011054a0a841538d2b1a5a34cc1c786d51a5208dc36286c7047a0c2c186813d1a45024e0068d3b017e42c413b8d271a6e024c08b8d3f08e2028c15282a1054e34ac6968d331eaa1af436c8f4d28f9045e69b800d1a76179436a859f029e3ab2049c0bf216215b42b48d2b1a7e0a947b8400d853a00440068d23022e024c87e8d3681270a0c22c84210ada124439b871d0d7a3fca006c283291a09dc6938187001a34dc22c8421147d003613b8d27030e0a0c02885e9291a003421880930d1619a43b68d331a621c9c1198d3f08c234a2049c45708b634e4a0f8d3c801b01b469c806b1a5a024c13b8d27030e0a0ca4684311d7a22b425b85670016003418590311a65046623b829b28f5045e13b8d27002214aca378d3c81b3116420e8f5c818f04ec091408d818a3f6a008c1171a6e0234692801108ca117c08c8d3c802347d469580c71a7a045c69b80112922523406c8d3b1a5e02840a0829b052a34fc69685710bf6446410640118022348c0ab81872915055e0d091f51a56055c18582111a66045c69b856d23ea34ac0088d23009e0a2c01391210ef234b40e4824520fe34a4130824f071a3c9c6974157822e34dc8fa81571a55084608b8d370022348c8fa8d2b061a055e0ab82430ada0a2c8fa87751a55055e0638d3d011a34940ab91f51a560044691804f05161a1c35e82111a7e0a847d88d2c8423045c69b828b0ae20842106c08d1a4a045c69b84fb0ed634e20d0c0c71a7a0234692815780da046627d8d3881b300840529491014611bc69d40c7853a055c69781171a6e068469f8571018e0044691811905720c2c1cf40c7822e34dc0088d23018e0a5414c8d2d1a660c3406c8fa08233045c69b81a11a7e15c40088d23032a12f414581188343055c69780111a46065408b8d37097a0a2c063829b0342090c7b5820d06160c34693909d1a65090e013806b0b9d08360ab8d2f053606840088d23032a045c69b84bd0516031c7a482351ee9055e0088d23032a045c69b84bd04ee44b46934119a05e243c201408d811a045c69b8f5902ae34cc0468fa700d247d469580111a46063408c8d2f291a08342b3828b0ee9055e08c8d2f23ea34ac0088d23061a055a08cc1191a7e008414d81a128f6046469f80111a46063403481171a6e013c145845508ee11f4238868d1a7234f469d8723078612f421083fc841b004469191f51a5608341868d33061602341c5420d811a045c69b8f591a5e055c699948d023234fc0088d23031a01a408b8d370516031c0108f6b097a34f43558eb482af0234a46802702ae090c2e74157822e34dc010820c811b046469f91f51a560044691818d0516031c15382a11a6634b41ad808d02ad04668fa8d2b0022348c0c681171a6e0a2c2b88467064e0a5c697948d06fe0c3408c8d32852f0c9c08b8d3723ea34ac0088d23031a031c14a82991a5a34cc1ad830d052e1da2193c1171a6e47d469585710022348c19383b9291a0ae4697839f861a0e7c69943b9822e34dc23391f51a560044691818d00d20ee42008d2e8773004469191f51a5634c408b8d3708ce06341458069009e1a2c7998571045e43ec694437f822e34dc23380111a460634145806923ea34ac2b88774864f045c69b846723ea34ac2b880111a460634034828b06161dd415cc1171a6e004469180c700420294a4880a31a7611bc2358d3d0eca34e2121c1171a6e00446918069031a031c1458f6b097a34f435c8129009e1a2c36086850d4a3fec1ad8fd502ba0dfc1c687011a4d083622a84590af6028a08cc299053e34bc696948d2241045e08b80111a460ae414e8119041a004469182771a4e061c12183271a7652442b38d31046a08cc6978d29222a1c9c0348d3f1a4a15e42ba86a08487159c14c821b053e34bc6958d2d291a4402106c1170022348c1068243057334cc186829da3ea34aa121c4550052008412180a3054e521c69f8eab2901090e02f80bf1b4a34ec22d8d3c841b09dc69381190ace0044691801b025210c47ba8063046a08b411980bf0e0634bc6958d291a7643d469f41418022348c0108ff9018a34cc7d5830d1a55046601481190862104a08cc0111a460a2c063801b0136115423c847308da34f469c8d3b032a01b4a4881191e9204a48014119805212dc2188414822f0044691804f0516031c014811708aa11e4239846d08f6)))) (q (q (q (ReplayFast.packedGroup 6 0x349c4d250fd86de1354887836f02a213541b3836b09ae43f490f920f06ee4f54a1786fb1dca3b3c0b5921513e94466a1b8bbb0a12269288ac4d522270dbc904510f941e142467d510186de278287ecbdb0a1226c287cc5070a1627ca87ac3752151439e27e836f204246dc26750b5a35e4b8a4cfc37706ea267a84ec3771df539567338e550bce39a284cc61d0b864b4a842c645079e158a833d1a31ff131ce1ba82df18e6455a82fcf731f0e3bf2826d05d0969412657980e513bd40be82e943a922f252c48b81a311a140160af9342a0070ddc3c84a4995762b3478c8b0c944b2894524500182a2211a7fcc37727a93fce30693ba9fb746ac4fe4fd781b6049a7eac60f0c1a42943c0940b0b013f4e1be8efc96e7186c30a8b729f9b4b543138b9a9f97069c3cd4fc38c3e47c2159c0a905653f061b4923e9f7711747dd4fb1832205527d0c0271f4100160c780049f5f117c88946db8cb61b6a534c459291d0e0e1918382881b18bc206414f828e053a08cc075023104de09b8a68827304e453249f18c5e27c27d6c15f27d5334e31b8cd29f3716cc7cd46c588721b127d5c36d26613e9e0e7914a857f16cc15f4fa180364d02669c61519a53e6e1b393509eeb16d48e24f7185ce48a27b5c5b123a53d761e284b49eb302d48934f0180923c02141c28328910e9602383c707e10e6e1cd83a50c8d3d3e0548f4f00f53d3608080f322813d0e1e28f428f374d0c3cd8f029e8b46dc27e4f338b663aa2793c3751d893c7e37883109e370dcc85c4edf86d20b440d983ba9a6f4f1c69b86a09db3043c768c37d05be4f82591c36f11212c1e2a191030afe0a94755421f843e3aaa4c2c98524c62c1a4c2c98516453b1616f90b89623187c1bb8f89220a193a4c2c98516213aae23e85da9c7f03849594db9867a1002590c21d23412c462728b2095df18a42a1911b248248e256fc5b31d9926164c28aef16462b7c9d3859916212bbe577850709ca2c1a6d5c19d1d421e6c9a14b2389ce2c8a6d2c5b506ce0b1c8da43b986ce196c1dc4d3f9c8e35dc1298e5e9a7b34f468b85c31a3934f62de85bf1a2516ee68d8d210b76347a69dd40b04e534e62d981f9250a3f2c8e24d3788e20d9c8f6905b01863cb269ac65d20cd030606081c49a674ab41e64d3184120aac11b4d2f89ce295c2838a5486770cec8024d2d89ce295a376c6ed062134ae16f87769a53116424643db80660f6c76c807c9a4b0ddc78187910f1214a46924d2786ee348c3c84d258e1a4d0a639cee70f2a1e7437186f90e1a31cc7674d238a1e14a427f8151285d31ce9a18f9b26d531be0f28b799aa23c0a59fc43b09f928b611e858091fb0ddc7bc48ed858a196c0ab476b88461daa18cc2a706320e2a456c5970b2a322a18cc8ed054e22b437a836903060354038847d145a149432e88ff0c6223f43088319147f0b441dd4a2d854e22b437a836903060354476807108fa407c15392cd0632177c47e90e4921f0404259924c91ff11f49a348fd807a450247ac187035523b61538eb500e222b6a018386902b183c17482e707ca443a3bcc653289d1dd61e684108edb02640de476b889e154c625438385460e0a3b4cbad034e2e723b2c37506fa301a396c17f008605f2395c049008a0602393c09703851c4e11d92668e070d0c10c838102391c062d48d8906b91b6e1b3911e8dab039409692a51ddd1b2619d8f0c8d8f4c4c59f413b8276452436385990b2633fa363d1491a16153c8a492dc8d8b051c99d46c3869e4c5a360d0530ac11aa69da921b20a60f9493e46a18cb616cc16785fc8d3b0dac99045fb8ac215943078645060d0ce61b2857300924fd207dc2e1067203ec18245d986de05f22e7c40b2329167e3388786881b1524206857e8afb0b8419c8f1a8af70dac0fa940e8aef00a400f81068a3701d423a80a28a0b190432283b288e72534283893888c30da40c144199d961492201c23b07f238fa200c65d06d2417a1dcc2cf07650dfe033828104a63c92144c28922410d6e0a8835b0a0610ec797428b9fa60bba121c5b50ac5052614582430c5e18a4309860d06fe2f1c16f837d02920ee407081031e2e2bda1dcc613096a10a47818ea50efa16e43728f1f0b0505261be83b91e061dfc37186f91eee2bdc1b68103060613e48738148877305740f0839f07722bda1fec0e11e2d0ee61be82df09f21e446c98f170252065401a80c91fad0e7e1b6904886ff0a2c1bf839f120a043c75087870ce20ee425a80e1025d0ee61bf839f0c5e18a492e8bd30b3210dc5d6439f86fe13b45d6859917a64e9c2cd8bd886ff090c145829f9e061dfc37c829e864f02b47924241a8263dcc12086a902a90ae61be82df021e42d214fcf7306fa05444238790853308eca0942979e060dec3c48ea50e1a16e48ed8390852b0dcc752428b8c62184c305829516ea0a2c1f484b50ac2038408181e10b0e2aa214ac6310c5e2da42a7859916a23a843bf86e3052e0a6414a829d886612d214cc6310b2a2dec2cc8b51048618bc5b484ed11ea3a843c4870d102a205c12785b31d52196c5a08b3128c24d0c7c48ea50f2202b40cd82870a2a3c9214bc2430c6218bc5b48ea10f121c343bf87610b2a2dec14b85b31d520b2c32d85f7168216e4a308ea4852f28b414b82d30bee16e45bc92ab04762cc214bcb411662) (ReplayFast.packedGroup 6 0xdac8674181a30633c20a9c1d51e560caa090d0f913ba142464c411388ee110a076c0b108463faa074ca69204a405206ec07322a1036e4c6899f1365024e625850b139502265478a9d0b122a5a041cd97001901166cf8181010602241b5836501260c2c83280451aea40846f58165005e190c3228ebb1c0e08c472d85fd01b6399c002838f1c86270481f82a10bca39fa06dc2650706390c3c18e26812702241b2836b0302020c1768d9f0126036c18280451aea0e148108deb02ca00bc06580dd0d4e1a4c07640dda04237ac733818f133e054a049c08906ca060404190211bd6367c049815f02ca381c6ba80b50386048426e8126812702241b2808303020484094809300a21ef43dc87b71c4e0dd41c18e66812702241b2836b1b3e060404190211bd6032c1768093060a01146ba802f032603a406e868f0d261a8c09381131cb6094c72181cf207e09141508e671cfe063c11f846908ce39f42668e7482270984089409381120dac0c082f901263d5c6ba41139c863fec08940939b3e0bb40c08083204237ac0658e15006a03a4349867b01120dac0c98fd101b902266cf8181010640846f582ed1e1a0c2418190a705ca022472d826b04c2088c6ba8e431c4e00bc0b281cd00a2024c1de92c68127032c03486670d2a024c0744193814e3e147034089861207d404440dd819605947f740899e1a0c0c17280830112399c09081290c1a0c246cf8181204237ac06582ed008a4ffc6ba8e43005e059405482531fdd022618182e506123c346cf8181010640846f580cb05da063c86780451aea00bc0b28121025203a434786a302a9020e0418089061207d402240898112020e0c08d9f1aea037470a8309060a41941b5836505ca0b8c0ad8deb02ca020c72d92511c8609544b2896712d20dd4089d0931ccd020e6cf8d750106060406e830505ca056c6f581650c1a0c241b2836b1b920bb41e8811281bb07d488f8d9f1aea00bc03380831b92060417682ab015203740e781d5207e09141508e27013209fc7338e7f03260c341418deb02ca1ae409483d1037e0d9432e83b28d7303247d28f3e8507020c6cf8dc90192060480e830306ca0f4435c846308d2444a06ecd751b3e020c0c082ed1c860a0c0b28deb02b6037418183651fd1156e2ad83f0a22739f427d8e7a9fd302ec7b7c14b03790f460948f6e8507094c0548d9f005e3724064807b0cf61a4c35e80e9025250b411384311c4e39d40e682828107367c6e480c905da381c095818701060f446ba4fd19c2a0c147e8825505c6396c9288e428107020c044c36b03023d5a022c181008a0222041cd9f1b92381c0c082ed06123fa46ba8045016607d40414fe9830e04ac06483d1805e05a405380e90d2619ec3598fe883030db418481f51f8e0db418182e5061242041769113030244546cf8d7503a2183c306815d07a2381c0958113223f08c472d43d1807e01c4016841b044e08c41e88e271cb613ec1e580a91cfa39d40ca8465281906061b6818087a300fc858802d08623acc1e8511386da0c0c1728d751b3e0bb40ae836d21020c24181860d222644566e48f850305444e1188e5b022604a4095942d1c0d044e06480a9005e03a434786930d2e19ec03d82531c8607549ff8e270226399a2ddcd3d0b7535a603580671ad1080e2da820303e60f92887c337210144061a4937ca1fb18343078580a1eb15dc8ae50e78c861914a2749a5934a12d41b7836b131226c41b389c302ce27a40708ecf0dc2439c1bb8a0ea1cf3d9c75193d502a213fc507850f20a3187c32749a586de444c1b5898913620d9c4e1816713d226944ce837505ba13a425988d321721bbc37c93d502a22c6628184ff08ea45724d2c36f134a00a41e3943a934b0dbc504836f222613944e989b106d626240b389e906ce283c30f9051140e084458c89ff23fe50fc4d250518a7e0b744e18a0f06ee170c380864d06b71e5437c835b1ff12716321864513891bb63768392938b0b2c2fa836f0c8619140fc89c522d940d61ba86f721e9349e6108bb89a47429413944ab88e212aa64ed3e9072531ce28389da958b268c0728900949307e416592830bea27160f98871205234ea101c55d20a6080c2b2498d933e26324ddc1eb03ee00b24cfc99f138a0df44c749b793fe26962cb8a0a92ff27542cc8a0091870e4c38387090dc61d34828416b86e641820b3c4d106ce0dbc26a836b118618cc4db910102ce05ac2848d25286e26920b5c9bb02cf44041b3836b06de13544618633136e05ac0b38c0a82d744041b3836b06de13544618633136e2aec14f8aa882cf059c52489a882cf4bf4a30897f02ce3b3c95386e102c64fc20b3c16b02ce50ba559cab3158926de88789b7161627d46158b7d231a135c4a649b7a41a487425b8509136e348c4d84a49853e2652461d101118644524dbc9b1131231cc4ce48c3936e230c4ddc36706de32724dbc8c30c2a0d9c1b7836b13762e844db8acc9187230c1b7836b12f5230e1b788c30a12349a461c8c309fe143c801836f12ff50dc5dd48c382a2439c28790fd118644024bbcbd90b1e2f52461c61506ce0dbc1b588c30a12142c4bf8977174226de16e84d7275624424bfc36706d640d4524497792ee2eea461c8c312fe26a44dd89779e323e1c7fc48c38a0e26dc69389771f96135c4614d278a0e)) (q (ReplayFast.packedGroup 6 0x1a7e27492148bdf0b4c3c685f68bb33c840df42a9821617bc1548f030efa47fc8a48f030efa47fc4d142a98bde349c154810b13aa176448f837313aa13a4268892d18c2043c5a7869f11e22b94072812e969f1b8c86088f115c9247e5dc89d505be13a4268892d18c242e437786e30df243048548ae502a213fc29992da91e30d94a1041b9837236b22f7c10b28b10aa6085945918aa17bc7818b4f055117bea2c8f030efa47fc274829e8bb3142463642a9973a268c8ce8bac853f2e744d191a71201042e1548d2702160a7a24ec2090b724bd214fc5d9222a0a7c2ec8baf093a1b6c87c449d86d22ecc781877f093a040c25a83d3207242522eccbb918ee2d74642861b0a7a18e43bf849d1a56176457291e30db6298a2ecc369020640e4301410b8552349c2f785d911e23c0c3be86e50efe186c274852702ba1e44752850f08d23cc424c84d117560b7c1898e2f2202042c493891f11c214f425d90588217065437c82b902162b5c21293d49c5f248c15c8c58975724045d590b905b62ad427e810322b917662748bb90bb20dcc1b4892d036e44045728e2f1aa30b7c08790b9215e1bbc0708f5e8bdf0aa46938b5d0bb20dcc1b48b570cb61e44752850f0b72170c7988b550942134427e86470bde3af47a592c11ef523c61b985d985a6431a0d8c1b1030644f47e342a98eca23c42ec829f05512d3e8ff877c8553349c3b288f10bb20e145ce82a9175a4b245d584d712021da47c542a9973a196427489011d3e47ec3c8877d0f1216e428786e50e1a466c96c8197055645fc26884a11756043c85c9069061e0b6427e8ab51e6608241cf8f4b26b60aa22eccbb918ee301c5a78c6d1d3e467c3bf8197034e1be449690a901f205440be85d906da298c8f18ae4969f2ee4274892d05be364c0878e2e91e31d946938b5d16a62cac59e8d5116a23f2c96488f109ae2d3a6a8d229227a13446a85229967a2cac5ae8103096a400c3cd850f032e13f495c917ea43b08ec8bb520d821e0b7c1be920d217147165ad8c050a1231ac81a819d2389349e6938b5b19162edc90e9092a3ff0df47518f6723fe3bf290fc10f27c1487616f837d09d213444958c5f2172043c906c6ef241a3b9a8ffc50f23fd40d689d90012069485608184b506da3e92562c4e91589349e75d8d27053e22b262ac9d50a163152907c1e1206650f421d943aa41b143c37c91ffa15247d60a884fe9c5f13446304d27a8b23aec0ae8e2f0276349c4564e2f9d7638bc0ae8c7716a6349c09d51f1a1ee45e2863c65d036e055a81cc1e120713c7632e90c685130df416f861523f63a7c8cf877f0efa1e2478e818b0df21b94386846928260c447c480ad05113ec63ca88a89a4f18841be82df0ace18e46c98f1d0efe1df437c86e521520d7418880cf1eaa1aec3528fb0915b31dc4568c888ecb349c59e8d270eca2e72693cd2706ea30845ae50f5a1ea4a323a8d0a504951b560ce86d48aab14f437d86fd0ea21b4c3ae855520c6112c2d651eb8a16314a8edc0c32599474e8a78582a38b13a449551b58a122b628d1cba915aa468c6234d519546289c59591ab03ca35428d7cc5113a146b629c85a88d2b03f434a51ab96b63a845a745f18be23c9a899c19d226546962848c6aa34718649d651a189ce45468a8850b0a1231228acc595024145464e48507138d452e4d191498a162ea2896c2bb0592028a893c09900c531462858c50a243314c28589d2936b26d42858bf69cdb026c0de42559a8e36d412a8dba9adf44847368449088a35ba736ce6d089e35ca890cd751cf6112c737511f8502386a88acb510a0e2d3235cc6b91759444e2739020a2232fdc2838bfaa1ff0dd40d390ff1d8943e65958a3d23c62ad2876d1ad0df5433e995832ea14f31442838c689ba7374c632509398a6141c635502595b2141c56a5021a542318a7dfcfbf15c540567f782369ff708dc0208fef817a018a7f5c3331fd329bc9294ebb9d762eda7e8c103221d3efe0f28a609f4b3acc87b81829f0b0b447df4f81833a03948884f5f8df24f7c0be4f3fa3c2289a795d1e11655385e1a48365058e385a75dcbaf0b2a2ed2717cb590b2a2d6a3bcc5b30ef1385e0c98ec7077538561f790ed096937ae31784f89ba7141c6264dad86a60ec2078c0ff01e1369e06981229b2f52140914d958c1a18fa6acc65b10e1326632e83691ebd31c66f78e170a563852625c38b0a092dce03c825e93bb033c0aa49b38b6a3aa24cfc1f5073d2636717856d1d1d25a61ba93731d39259e1b7827492cb16d48e448ef8cb21ef62d993b28f6f012c949471f85a604ea34ac4e906a6064c34a87b70e3e1ee6090859513b11c7e1a984ef09d2064c38f47b786a60d940a5905a8f071e0c5d4848717691e0e241848917811c7e34a92088d73141c5d4469586ca03f4347c1af1f8e060a335c2df05ba2aa2333c10f0f1d17e6014910f1f3e503a26ecce104762f4a006c00d02ca05846ca400d801a057c6ac43d18bb23f1a1dec78104e90e0e5f88597176d0c366388d07234a347217cc07101450a0e09f812481b3113c019841d077e0364a1483dc801f23bc007871e84d718645b9426588ae11242458f8100fd09862d98fb6848b1c6c33583de828b141c2858144847f12842fc41cd97c630cc78c8d0c8387070c0c2818d1b59070e6e98da68327) (ReplayFast.packedGroup 6 0xcf44f88d35081622b475d90b50c2a19947818b790efe1df40f085511ff63c1a332c21d21621c0c94490fd229a103c80f80a288170cf42054495839a16542cc849518d2300c0e685990c6e22b4099859509ae24a47e58eba892b134c099c1330e8a18dc7df4133839a16543a2859910c204cc10e8631039a18dc8588495067a19948ae90b4892b42bc24a81cd0b2a166431b8665115a300c4948dab1d7513ce17080fb22823d7a099c495039a165497985990c6e04cc3328929275a3aea099c133067a1d1424a815d043a18c48878ed509e6338ca1d4133892a07342ca87450b3218dc2748665115a300c49481331e051996272874482671e1c072819d0ce204ca24ac21d0c621d140e685950c6e42c4332833d10be12547ed8987258a34d224ad0b10bf2125485a485f8cca07342ca874510be0cf40e685950b3218dc8588495193222b475d82c718de297a332c745039a19942ca859910c3139462e46658e8a07342ca90af0cca217e2728fda8ccb1d140e686370bf2199427290b48ccb1d140e685950b3218dc27288ad10c2217c60189291d7600463cd819b1d421e24386877d1d461dfc37186191e2e3ddc78c83771f12272c07380e303c614543268011095e1992857c4e90e89272e7bb855127951d160e6858b0b2a1d148578cea87fb0ff45f447458c6e1d1427c81cd0b2a16643a28c690c6e087462e88ad068628b23a2c1cd0b2a13b44e586312162087496287451982252c30c90f9067a34d45ec93ad161143e62ca894b18523a840ce87870f1219c4386839306e643e419b8b0917e7039409947458a12272a19ac3350e89272e0e68595043a13b44e58bf3067a45644f98a2d13cd467699583eb20a9456619e8631043a31642dc8ea506e64526590823d1b2d2fce4e581cd0b2a13b45f989f311a227047e589ae97e707342ca8f030efa3a8c62c85b917e630a47e18c1c98b3087431890b1232a16047a6842909692fce7528f1106ee2f642888bcc939707348ac81cd0b2a42c42fc8cdb164e2fcc65193e6867f498458441cd867e13444e591490c6e073462c89fca29346744e58cc92292254c3188619039a27f4858821d067a2f8c9d6915d162546764e5914912a630cc0e689fd199234346d58be2a30303d40164ce39d7a462c2c149cb8b1e272c0e68ce313f13b561c082c10371338e31b8c598a163b524e5c59b067e272c2728c589397186467186310b36073419f86372162087419e914909ca272c75d8923275a2b6c8aed37b1a694526274833ea21f0ba49d050799eee41e47c44fbf89ca04ea0e6c1cd0c6e3efc09d506782a24f620e6c33f2162443c8a485f916263324750877d1d4630cc6868be3039a40048335149867e42c4671910f86d20cf432e81b7076a0eec1c082d120b33e7c051449586d206dc19e865d076a0e0424a83ba99c7166c31b8fbf115a338c5fe4fbf89ca0cfa24ac2d1092a028c2048f311d6a46527cfc51f09fa3cc422091ba99c741641bb8bae867f0cfc71784d3067e32ec4ec8ce30b1e337c2fc8b031c5e42c4750877f0dc62f4c7678ca381c225b206fc15901bd17e631890e306da0b84858910f0bf20cdca07821d1f3e0cbc4f8812292db3dc425a83eb07c64dfa19fc33f072b141c651433f93b23f4431b8fbf072a0cf419f859b0c6e08744b6840b1d7622b456d82dd24862de407081e10b9f3fec25a440b843a27c479a840b0b9e152c11e9411280a460402c8ec092db08741ca833d067e166c4ec863712da22b45168c5892db25b46668af91792185478b8f1581c236b621b84b492db25b49684a2d8c6228b24b6c21d0c620cf44b68be7145b144478887910b720dcc516496d85ba1864962821d0c620da4858833d0c723c543bf80e10dc63ddc0f0940700b24cac195832f074629bc0be433f872a18dc7df833f12da166c6d6496d843a18c4858805712d936b610e86310c6e01844568c59259236b41b985b921fa3eca1cac395215f18dc7dfc5071da92ba608494228ca3141c49943958b3619441a1914915d20e54769c50718190e5631b839506ee141c76946518b3642bc8a490f906e619447df83952159452631b8ebb115a2ff47e58922a1f3087419486312606510c2058122a15f087431890af1f66087487e85b90b3618dc2768ebb115a2ff41bb8ea4a15f166c31b837300c222b482c8bfca15b069c1c987090e9a3a842698ccc872b0e540d38fbea0b33c0c3c4870d1d4a40e62f28390872b3a9478185e507293efe4ab92c91d4a24fc2dc85ce8ca330dc7df86510b9d3efe61b92c918313dee10e863105c20cac1c382a70862465269ac2e1027a34d4069832e9ebf4e2c1e6939c9e6b087494040fb83f603ea717cc630b36338a6d6c5111e2134d69638572947f06ec51f49cf989e142c4e74d27a462319a5d5c3531e3925ae4b5850b14a92d3e0958f34923f349c1548b5b0d3e247c4e991a5176e0b7c645837d0c4231d427486db09a224ac5308c5f021e2d3c57190ad23b12d3e5db89d30db6298469a91cb190608eca0986fd0da61d74907825c923f0aa4849869f1a4e196c1548b5b176e322c1be8c7522022b8c6418f3314c2476411d91928d3f0aa484982a919161a7c4e991c5176d1a7e69382a9191631d45ad869f15c6196460284e912563ccc2688fbf0cce317a34fc2a919162edc34f91c513a5))) (q (q (ReplayFast.packedGroup 6 0x11dc27e48c3918604cc19e82d323da0ec43c383691df1230e0998f4709da0b0a381c36923ed0c8e099833d11aa0e0416985f7118642c4381865b20de19141dd9023018618dc4be92df06460c9426784f892fb235409982d30bee196c8378645067a0eec8588703035e0b0a4b6cc770b26340a4a2c4ff08ea5072496c1350651235619e88d491cf1cb4043940291ab04cc16988c98cb614142fa48c38cb642c47e2846d0bea028c32291da818b12943c680c5076122b625a91bf09fd1e1e32d8665076515fe2e8840f0afd0b1632d85b90ba2174c75282c501460dcc7e0474d8cb642c4162942501451c0e1c084f28ccb19149d145519e9a0a72279c497093e028a26cc64526d9133619084ce8817059c13d42c393b216648a8412d820a4602084c5830b0211e49dc40578c6204cc858821d00ae27c4084833d05a634d469b8237007e3d8a084c13300ae04b420582c309e617e408484cd0cca0a547e5859e899b23842cc88e68817042420542c3858604b438180570c62087426c90fd0b0613347a244d98266015c2dc8f110a1e1362161c2c309e7134402b42c38266015c084812d0c62087485884f325ea43f42c182c31e061e2438684cb06660dcc1c9839105561d3477d819d0f0e16642a889c88f0f0aac85889ed0aa33d342a884b48e9b1e1c3a689208f0f3c0c3c4870d072614a43c844cd8a1e13349ed474d8b32251a161c12d10c204cc02b81090e9a069c10e84f30b0643f431884cb06660dcc46180e1096a0b0c2a8cead0bed13ce09985d300ae08742798551070e1324a114551843a13148a644f380ae04cc26cc5d1043a27c422184fc825b134c02b4109843a0d0c944811d09b243f42e9838680af04cc08484f3025a154420580570ccb4b2c56740578266042409684f30aa2102c14a88ad0c2a015c32c87870cca12642fb82ab0a6e065c7c747878b723a941bb859f956a166455e440b843a18c4205412d82660424279812d0e06015c10e8551115a167c46485b90f0e1992464c6311d4a0dcc27e84ff1d7a29bc9e148ad843a143c78885b90b0611e4332459f8b3e160c3a2cebd09f9167e0998659216217442e988ac825b13cc099810900ae08742a887450b3e04b42dc85830cca11e43c3c4991cda45fa096cea506ee0dcc78187870ce21854464812d135616644d148c9920e1664480459f8e9a25fc46480e5033a230c1b986191d42167c096474589e604cc10e87450ba2160c75e93948e8b04cc084805709e6196485886650b72174c3a28f110a1e22b6825885f8942028a3a2c4f311923a843bf87610dc604cc27986650b721d142cc8c8517724aac7bb823b03c250fc53147459d421dfc3b086e30cca16e410e8d0917ce4f9c7bb80e103c212d4a1f902b15224e2c11d91ac8ccb087431890fd0eea160a2a8c133021213a402b426185960982279c1330212139402b4109843a18c4858833d05a634dca03803f02121364332942d25b6081a26cc33d05a6501c01f821d0c6242c488784d900b645041c08ef70145042601f833d043a18c496280611a6a199410340578c6e042402b84f888170b8419b855080af042402b821d0686102c14a84f3145a17e656c8599160513ce56b859915f10a565728599162d042602b813302121d142798295159913ce10e863105c20cdc279832a852b087442f8aca8213015c3a282950bf204244bd45f98bf22c0c4a28c58852b015c3a2806111aa0a54084850912f90a5662c88ad0b720a5246ac8d50e8b015c3a2810916191d1602b87451316042619b8f7a80af087402b81090e0624b442f8c190b322fe2496cc230b322fea084c057021225b460c8c1718363c0c284877f13721d84496496d8212015c46a8c23184e3c0c3bf8761181624b662c85b91e221f1497048d5843a217a084cc1500af015c31b810909f1217e781877d0e7a3a8c30a92c91f8614441b9885e919333342cc8c6090c3339c2cc8c6c8e9b255c2cc892c8213015c099874d1e061e24386810906e63a941c885b90556465421685f682133c0c3c386710c2a0874456810910c2278c49e812d81ca4eac0ce812d05b22ba2430c8c90f3614244d341099e061e1c338877d0e7a3a8c30a886111aa04244a2c5b91289042630a873d043a465487e83f328460424537884709852516781877f0ec23a9478883770a1e2f5c59f92e091ab251c4f6819d17e522b610e92c5216231648ce85b928463c44537884690c308747e1851110bf16e48ca90fd07e6508c08484c28e9b015c42f837310c228a446183930e121d34750894501ca27aa430c373026621844568cc519ea3a8462c877f0b7217443b092e10a4a2cfa456d0b1115a25140d38ca3118522b675087890e1a3bec283893a90c3339c856895690bf4b1402b821d21620164995942302121d14514885f1d421e1c3388131129e142446a485f998a14244f54745a58a42c48ce8631216218447a6896c8e07301c2cc8c3680af0d0c318821d2162051c09f8057065e45347ae932a8ccb009c173934a8aa30cac7ee8f8d25bd13ce1c385d3203610bc8ca44d98686087431890b11f66510c87e847b0ba6016c051440b86860874318910f216213ca0e6c6d9056904ce31b8133081604ec26c81cd0816162c2ca8ceb0c6e141c76b449587c600b2205c13309a212540998633039a166431b90b1043a) (ReplayFast.packedGroup 6 0x7d41a793451faa0c02583c38b15db026410d92de959f004431b82a90b360c345c28a8d17c61f7e74f8ee905311afe05692b48b3f1664094856700223c0c3bf877d0dc61be43728aed0fbe2894752879115f21afc567859e8d7f3c4c93b82db236643ec6c986bf032a3b0c9a94af996662d0c5558925145d1f7e1a987de95db166c2cc80110c6e0c345c28a8d05322f8a567c289159d1f7e85887df05a6199426c93b107612ba68a0858095932b342838ac895c342c425980f30d81297e5f48593176929662a190b1009215722fdc5930b1e297a255c9c51ee910265ff858f18050ff65fc859b183904762a19103078a48e2024c3e709550046008804907fa04741f4850109a610242fd858f09ca27be582850715d917ee008811d07d2140402483fd15e213942afc507161104761fe80490022157c2a3811d273e0f9c52c455f83fa157a2a3c5470b1e497a2a3cae10b262c6a280c1fd0bf50ff6024801107fa151c28083e90812139466986390efa3a8c2c789ef15d2141c9f2897695d332a46578c970a22445a4f7cc8f0a0e139465e47c58f8a141c28584e513dd1f164ed850909ca325a280c54707fa166c2c780110f8a0fbc1f3939f18fe3134781877f0efa1be43b08ea315d231fc63c9147222e143c99e8bb103e6140452d47c58a8e0ff42cd858f15f2334c3e24af98022151c1fe859b0742422425a81e105b2038492185870c32318252cc631043a48f4881901f029e12d22a3c3fd0b36163c0248011216204742698c7f14b20fbc1f38c4d2656151c574c50b1399296630a87c5896a038478b8bb087fb012452c8ae907fa4bcc3e28cb70a0e139467c47c58c721f14658850709ca33c23e2c77f0efa3a8c3b091cf0f8a192a1feca5900220fa41fe4a5980922be45838a590092344468c801119563c0c3bf850b140a1be41f383ef21623e8482981ff17d2506c50a8a95162f05441b14b0780920ff457cc593190232242e18f031e221dfc287876109fa10ec8e74ae989a6012400890b115d2164c30b8af907de0f9c9958c510a8e274257cc049096a038478b8bb495d32964024801121620ff41f783e719564cac2858a050a8f43942a3938087fb012452c8d190c2a0ff425a4ad58a1632aa565c4e92455296602480110a86047420492f3273a0e841f381e12421140611d83630a0216aa204d23d0c620874881847b280a42c49278fb3081128b632e8ea694530dcc20049eb83fa503a4e5c33d058e32622afc55f0c8a503a40acceb081f141c655411d8c6642c42a1821d247a3cd488189f1081e4c6c08e81ff102a176a0ffc1ff03de00b240ad28706870104893411d8c660874881840f247a0d0ca02811c8813150c31891030b02102440a45fba16215842fd85450a8e04b24d3c099014212a240ac631280a365ca1146a9a29e2c1a1d0c54321624a1c1f783e726490e661cc83a08957150c1f793248237407c25540498092139400893a7009219642d886a90bfa17cc08d82d5102a11f47b78536902b19642d88f990b624e6ca2a46a9802201242d8939b23764e4a0dcc37120d5069656a850b12f1046e32c90b1067a0b4c4eb81b910e20a9c9fd885f0775012600885b12162069435483e924d6069400885b107d23abc85886a9102a046c02484b4902b069400893c50c160fa494190b1102a089c119832e931740a481380b726dd157e90d90b1066e0b840fe855f060a15140964983919e06740d18948834b00449d39151034a00449d388c38b26230c345404981a6041c024895092ff14948fe84fc92db473413c4951a16215942af88c987de414a1dcd10d21624f1c35093fb07710c8e1698d58834b00448949285009a150c2d890b127364c92099c9830a162bb202bc50b181d00460d284e502660694464913d00ae0c8c00888c91fa225b43c389510b262b6c52c8925175d25465458b0f17be249678187890e1a1dfc37c837716f243347c448c98022069402b84e510b6164c049485b93f2142c64f4011834a0c8c02b88c91fa213a44a884e50b161f242cc8c7f10b62ffc62d892515ba00445d8495189a20692464c5990b16069402b84e50f3727342858c4c8f0f30bc2c98bfc8e8f16648b845cd8a0e327a0d2c323026617842e687470b261e1c6738c2318c623247e88b0312a2251c2698cbb1d421dfc3c486f90e1a2f4c1bb8b790f363e247528fe7034a170c7a949518b9a1e1c3a3859309da318a3c3c5cd0f0e4802464c5cd13b11e1e3c385cd1a4a223e2838bbc8f0f17341918ed28e8f173402b8bdf0b9a015c6818057064630bc66f8fcb12a20ddc96484d7198d1a2e46489ee8b9b1e1c2c5832300ae04cc4bf8bd5184a33bc4a4861506ee223c3e485e10f36400c75286390336069428784690efe1e2437c870d1f120a1c3458f250e8e17348fa937892ff015c4c5858b12fd24d628389349317262c02b858b1a4a141c5df498b8646015c2c58507181d25fe2838cae91ab141c64748c98a16325a461c50918e51e1e27680570b16166463f80570b32162c6328bb10b32162c02b83231a4a2ffa191c13300ae42c4191878707020cf4169885f20b606ec05184990bee23fc46a485f85a642c4322866520de11c442f4787864604cc0dcd0b1067a0b4c4648787076206e423880c30936028c15292de8647230c1c0832300ae177c4bec47d11ab)) (q (ReplayFast.packedGroup 6 0x4a1a267c4cf017200443de84d109d21f7c31b891f12661aa64708ae515ae483455a44cf8172004431b81b90f7a1f7c1b484cf01f213e2267c637123e409426b862f0c36488c07084b5252a1aa49ac8f45099d1f7e3de80b90022445455181b7144e2d5c1b48b5d0c2a218459547bd8172004431b891f0afe02e40d28c550172088c3c8861b0c72488c3be91ff1589088e05c829483730ff494281fd01720ff49d3822303724542111c3fd04460ff49d3879181724542213c01105510ff600880b9055318dc15442958022516205cc3fd04220ff414a80b90b3616640088b85084e30cc74f877d0dca13a44a984d119923c9c5f1442780222e1497883670cba0b1c2138e1716264f5c4fe81b7218e0dcc2688cc91aa22f8a187c209061d0ff600887bd0b3602e42cc87df0f2218dc14a84e906b24bc446884d107fa261c4c2885f143d261e31c877d0dca0b6c78981e1250e3fec10483150622043c0d048d1946a2d1c5578b39124a2e623c8c543216207f4280911b07de0f9c3229321265e077e096821703be1d3c3c8824890bf2b445da8ac087fb0ff45e68a7b176a33523efcd05170a2a345f18bb518651ef62cd80b90b321ef42bf80b9052a217c2cc859b0f7a00443ef88d092ff42dc93b47df9266261450f8ac10fbe2c9a499c1b706d2447478980e103c2060c9439013013202dc1c590c691a3166c05c829510be0da40db801125e22e4c51a8aaf1672218678b863901c21dfc0be86f9162d217e42f857f0172166c14a801109d224cc43084d112fe279c46889af057228324bfc61b0a164f5c49b493396ca142c4cd486195e2142c4c3485f8b3602e42cc87bd959e3432213c4e912a50a5614a8211084d1a3e7fe85008aff42c4280906d1de20f9c171812c884f02e42cd801125e2109c5428b7b19e22f6467c823b0c723ba4a09442780220e5400892f10c72141c3be8bc123fe32da1cac50716c90b0e0fe855881f30da407c868e852b02e42cd8599072a38ba05cc2c304220b0c05c86590b6616640088427144a0b2c2fa85b90f7a13a47528b89052a44f45f48bbc884f16cc9e386a10ba212843a640b98586084416180b903ea0b0c05c836b0b660b2c58d82cfa1ee09f205cc2c3059e0b2c00885990c6e28942bf826b0c721dfc371886103c202e491584270b723a945c491d70529109e2fb8427044e160a05cc8610022289416585b310be3a942dc90e70bee3e9c13c80b923992186008826b0c721e24386877f0df228942d988610b723a9461b8b8917ce217c1b791c890c30b2c2d990e70bee09d413e80b90f023f7c2c1485f802230dc4308a0122ea2e222bfc2c3059e0b2c2d986370022059c31784d706b22bb49dd90f704f10b3e161857f0cb63ccc16193c70ba61a8416783670b6607ac0fb824d238609e22bfd3c70ba21a847cd80b909490b0e16192850afe217c0fe81b98b624e9c0dc485f8afe0b0c111d2850b62196489484d10446174c32c885f0c8d15fe16193a70b624e6c49991290a8615fa2cfc5090b3d25c6789897a926725fc2e8893309fa11bc23c8f6a926746dc8dd8f6a8aff18bc2bf9245120f140c80e86108b3f142c5af42c3802216641618933120e167c08184b512e22a441b681030c3618e43c4870d23f616e496c919b0556065c97785f68b3f0b0c2cc89330b3e13a400889070c3618e43c4870d0efa1b944b88a91002218dc1ac85990ace0dec8fd92d9051216e415585f709424b7c1049277157925c630d86390efe1be44cb8c36920f28bc5c18b890c2a18e43bf87890df21c3457c810306da2d0c5c48a2516660e4c91b93788b3f24cc16185990ace0044512859f0d86186c54886390efe1be44cb890712e1265e5278c3105322e8a361cb4316ea2e2447b8fcb1665167e2cf85990022289431b90b109ae265c54889ab23f616e43619075159607ec99b944c9357293c6188c2318322e8c7bc8f870531265e0088a25145e2e0c5ba8b8916d62ccc83a8f7904760b649e887948b3f00441c28599144a18dc2b38af90c362a4431c877d1d4625c47bc859f06b213e431787511c76265c483cf8b0512069c4834997949e30c411d8ba292e3308c1448bd292670b0c4f284e90b32265c499897113f626f45da89aa9267286c2858933234e329a50dc50b181927962cc89d88bf313fc281851f21e90b0e161869500220b4c4788349160d0b0e2cc89e50c3618e43bf86f90586286c4c2829505322af2161c9e5058617e4555c61b244603847e3938c8bf3166455592d10bf12aae16189e50c360da42cc922301c212d494a815115564a8c6704aab8c3618e43bf86f9111e0d8c775488f911e2f4a4f2c2c30b32004451782d313ca431c1b98aab0c2a2e22555caab170618e43bf86f926be2cca4f2c0110b3226065ba850716c10b0e2cc899705862604169865b13ca19145eb49e58c36488c07084d10c721df437282db09d22fa44f288cd21720dcc25a8eb3076d2fa630d93d70a1624ca5ebc61b0cb617d42dc8bbd27ae142c2748932977b28044d5837d1d49265e2cc8011132e142c5b04b3f86f64b6488288a880ef054403b94028f23028493942238bea088c2f984270b0506c61bd91fb167e1e4207bc36d01ee06c2548cc371a122a445f38bb58476515a57ccaf917112cfe2e38e9f0f121c348fd846923364b640c583269637) (q (ReplayFast.packedGroup 6 0x1be475186e50bf20a5c4cb840f09c117e6858836d02060a7c14e84b50bee0fac1f1822f264117662768092884f051405c80932162109c2e782971e061df48ff888e89c32a2c5ef829919f90a5e008858b052e13842838a82852f3c0c3bf86f90dc60a5c8f18299157d109e00880932162109c2e7850709c22a945968c6f16c1173e1a4829e8813133c00884090b162a6468a8c3d176a2fb22e6c0110d86109c2c58b451a4a2cd2213c011084d167e0088a250b16288a0a2c1450b27139404945479a06478c58f44cf80222e242c58b90828b05144f0442796ee162c5ba4145812600440a283e90a024a0c0f0897101dd051605c81450022276490180ef0b164814345414581720e344ec81450b16325c28489da881f0dec8cb85c30ad649dc4c2440995222e22162d01d20760c0a05cc09309ca02e20d8c36d02060b1205cc0b9012606c408190b106da0b1625a83eb07c64c847d092c6853f040c1b68fa30606086e1f583e3265d06c604993c10ace1784008821b03624804162830f09a609ac31c877f0dc61be43b08297047640cc21d850302a241041b08ab3159106c60498011036213b414f8ac905123494554429f9e061df4751877f0df21854008829f1216193c80093d4853f2de4781877f0df2079449289970d8506c6447829f03622b249028aba83633c0c3be86e50c2a0b6c8f188d9148a1f6c0d88a3a853f2cc42838b2c843702e404993c1002242c4169813309a609ac31c877f0dc61d8414f9201058a0c3c14b823b255616e410d430f94e6141c54442c597ba141c5e2429f8022024c05c84d3216204cc16982c5043717dc24b90b10146149410d81b881ff16c482b40f181fe07ec0f680f0852f26140f28f131eee2cda14ad365246506e67a2858281ff0db4805830901fe4cba078c36d01e24cbc18141a58e9a174483741338132026c0d9838b11d902e604984e513c202e40499203002203bc27692050266232c1bd861509a618e414b91fb13c61df421685b9021e1b9418785828267481428591a7126103be2cf80ee817302e4049801125b623c403084e50bb102e604993c1012602e4272897a81df264c2838994817302e4049801101de04cc27289d88267024c27291e309c2141c4b740ef9326141c27289948173024c28584e1017213948f189d88173142c2848093002213945af40938172024c0998637027603bc085c1fd21621a3a077c093052a02e404981330c6e04ec0fe90b10d1e166c04985930b9d024e04981a50266004431b90b1081e042a049d0b1017204cc20481a5012607f49d7860f1de203bc0dc89cf136a315414f8bb512d506e600881a528b1024e0d280b90f36162c04941a5817204cc20490b1034a06e4207c5b103fa3eac9d7860f040906e609980b9081206942c9859900222e0464f85070e8e44040dc440980220ff61b585b3268a07d41658e9b04fa08dc1b8c34f21ed06962c98599026602e400890b110b616c49cd9397265e3bc40d2850b1332280c4b989bf176a26b2111c50b24310696654878716c504ce05c80110c6e04cc0d2891f0446186c21385b503f20dc41b786390efe1e2437c870d07fa47242078ecd0811109e05c81a50a8e04cc111861b002218dc48f8371081e17342c785fb1902109c26884cf18b9173605c8133034a004431b891f06e2103c2a382230c3631e452d842709a2316c267cea124461dfc07086f920fa05441b183fc884f42c49cd921b272e4dfa207cdd30b1e429a1b8c1a502660a5605c84cf235e142c2c78c4c834b02e414a813315ba162c56d93a7052a04cc0d24295852a4e9c1b8429581720a543de83718266109a14ac133081e17342d8829505b61aa432c896b139e14fc32387910a1613a42fc89a306e205444eb85b91b151e4609989c709d2247426891a28d5304cc8a8429582660a522e6c40f0b1604cc049440f826602e43cd4133817216642c9840f0a8e2c3c9d385930265103e2c9859b0b3202e42e68cff0d52103c2da81f927363e844a8440f8b36164c05c8a951a2200445c6840f18722ed452f440f8b36164c05c8011171a344454a840f19d6186c0db836910c2297a354c59b0b2617342e7c0b915aa28122e6c0b90b9e1aa489e85930b324e9c2e646a98b9e4e9c2e786a90b26166405c8011170206e42c9859900222aac5c046a98b9e4e9c354478794d6303c5da8bbe8d53164c2cc80b90b9b17343a345cf8f0e1e4432c85cf0d511e4605c87910f7b16cc16589c522da07e44c5827c8f23164c2cc89f90a121d1a3c3c0b90d521e1c3c886590b623c4c0f0843506e2191a3c8c593002226642858b628f0f02e446146a9817216642c9885a8b9f16cc524457f92da09d2267c9cd0b1e27421feca5f0b1e2ec2111c01116aa163c5ac41b98b26166405c8a8b19fa2f7c5da8786817302e410883fc816b02d413c40b98172004431b891f044606e40fe87bc837306e405c80110c6e133c3c8857f09d21aa43b283590c364474789897f01c2078410485ce8f2313442bf41b98afe02e42678637002206e45138b59167a0ac426891ab0f121c343b283908aff02e426780110d72409488a861b0c723c4c3bf877d0f121be48ff870d180e25a45314223899e02e400881b90f22134495f822312d626d44e791af05622cfc62a44cf8172004431b891f0afe133a3ded0b11ffa) (ReplayFast.packedGroup 6 0x12d21a5c1030695231e49683b08697050c275834b002248222b9c2df0a8308ec2e18700869715041a5454ba69213fa1a5c349069615cc1b288c70a960ec2463d017083213fa461ccad0a16281a430c5bb1a7d148e43085228a8315040a14573846215ca3ded0f3283915ce0a1854106923b6c30690c9069b024c904434b89a6050e1a4814286734eec13941438f7a0d940a188c30ae604f419c8231044e3b1c1a6857d00c627ac04b82610275050e96d83651d8e0d2c0a183089187230c1618231007e0d941a580631e420ec2461c36506123b1c46182370f0e0ec2461c365061200f405e814700c5223e38b8d3f1a5d0a56183860d0529222e2628f44895b3ad4256434ba85a0d2a436cc8718a6121c63547bd86921ef2435c929123a121c49047bd85860d943e282d101761ef41a684f890bf217c4a584851261218622080a28f0f0a8c1c547178f0e1c5a3c4d32f0f11217e2418489126d216e154892a8bdf17bc2b5856d1cf117be71185691c550d361b2834d0cae0eea1a5cec70611050e1a5865b06ca08c40a18f1d07760ecc78690b10bde4d542fb45efa7f602842f74585813206fa1e6c3cd0b091f8e7a087df81324eea1e6c3cd1d821dd23c3d1470f0d045e23c81168f8b426c031810506111ef632e8a3e84ab258466c8a9d172e043c12a47b99cfe39ec2d28e428f37026c0314791897a39e22a5c2c5095213fa2a4c60f0a92152c3c4c12d06051e1e63d8c888eff043c5be477d9f8a14da3b6c48319691d362518e7e89531494050c0a10715030e06184a88287050c8594747a45e33ca38bd14519091b0e31483510c7d1aee82993688d530fbc82a469d8c2a0f1c28146958b660b2c167468f9ff24014767468b86fa45ca13dc07300de09ea011c5b300e601bc01182788ca3080c9d34639869e41ca30dd371096a0fbc990437984221ef2088c37902220c4a30cd1b512f107c60f8869c8c2b4cfc27f45fb8a86484a2fcc8950a121f322f6c19d0a8d176608080f320a5173e10881f90b6a4fdc13a45cd9efe41a22cfc76d20590f960fe90d30b6a0f942cf44f389e617f22cfc2051f55164e4658507118d0c3e2da81f9061e090a2c3c2091ff515469cd84148a8f27040d389f280af233c4c18056899f133c8d8916918451506a2985ce899b1834266423f8cb208fa048c6191f99002e048800a85870d94161429fa8a60a7a28ec0291f410c7e18f8fd68a0303443f14425938a34e21bfc0a906fd023e0c884248017023c00544e1815a51e20a0c18b0281133e4de88cd034e27b2161c34905861a52260c19d21b112be13e827b0576093214ad019236e0a5224ad41d088640ec4a24427a816160a207c3e7265d0ef6285892e873f4d8c11b4395a8a60cbe7d1821b073d0a3e858928a84c30b843188337043a0cbc08f908b258d07be09692c7061106c632f929e834b043c26090b88293197c32340b9933e3e8c86e82e307d61252049c09309ca069405c858f002205245bb850716c505260d8809307d24a1c0f081c904c2150c0d2801103de12d407080f305d6184430981490b0e141c55241c9881e06c604984e5017206942ca80111301069604984ed0b26069405c858f0b2a06c414781c90ca2251a0e4c61b0c721df41ca8507191a3284575886d10d607221cac61b0c721df4581888b111a338465d81c985b63c4c88e803501c60722147c4d3012506c604990b10362164c05c8595034a2762107c5bd1f850726372810f21720c540e4828f041e1aec3308541095e18220d2c0930b260e5420781a509da134c1f4928703c2150c0088f13096a03cc0f782eb0c22052428388e315ce2adc15c8af4872b024c05c858f0b26103c1f4842713dd0cfe320864304e902e605c80110b260e5405c8593077a0cfc88e80e1096a10dc04943bda162024c0d883bc872b0e545bd4427a272447214ac51d05290f9630782e305ca0f9494d440f81260f7e1f4850084c3164c0d2c97b04c2163c04981a50f8a0fa400892871dea03ba00bc0170e2e0f7a1dec09309ca0982135c367058e2eaa130c0b90241085e1f4912a834b1ee405cc093216202e40d2836b042e040c25a83eb07c607d499042178172109c0d2c1a5017216cc04980110c6e0b2c13086a1288217dc26781eb042e09ac0798dac84d7024c05c8261288216cc16586370022069435084cf03d617dca0582792162085c4dd82eb07c6134c25a863502e63b7210bc6ab042d098621c8092842f502c2bf41a581720694a2082cb0bee103c2e8901b21623ca404080a2834b02e42d98093093e13840d280930172098431b82cb0b660044858821706de134c2a883bd04d607840f5829d01c203cc17586390c221df40a485070b0e50e455291ff15e9085e00880b90126127c31b90b1042e47342a390e70ba613ca2a3c49f059616cc207857f0f02459a10bc2cb0b660ef4a0a90e7042e3ca469d44e18b664d143c0842f0b0617b49d944cfa82a3a6c13a4427859616cc1b58426877b0ef4a0a442783ea46f2207c2cb0b6609f413c81eb270910265118a52828b14fc6c540b98126051420480b8852f42c414b44098b6242c49e283e9061f4e5c9359052852f07f47d540b9812613940a280b9052e133c04990b10812173c900830f0b16151a14bc09309ca051405c8093084e167c2ec85cd1e063a943bf877d0b72)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18842a18211153a0a6437d86ff0de21e7479393c9261a127466c409d81720f7c04e40ef83fa0dac2da83e52256506c0f983ed0c1612bc3f18388813b02e408580f106a2024c1a482c301e20d44049930f013a0d3c0ef80ef22e61e7438685910361077e0498c050b2230ea04ec0b903fa03c41a882c32236150c94382110c8a027420783e703be186a077c0930c76441407741b192562d6c26089d281df25645c784c1140d02e607781b103ea0dac18390b101710bf63c0842683630b0c07780f106a20cbc17e81b086e3024c6208b4914a20a645d3432f858603c41a880ef013a0cbc183c0f106a2024c077829589ca48220d8c4e5036109564d8850b178503be078835101de04ea0dac46d1fc503be07780f1069e43dc119822d04aa0db40818183060e06d4306860f00c6007c14a923884ab0b0c0788351069e08cc116809308224c3c1c2837121ee095418390fd203e40740de8d55136d0956078834f01de08b4321863500823ab403180bb04a918d625a841181e20d3c077822d007a018c04d901f0b0613442088ebd005250ea1b8c85b190e274c6028c8b16b6320c2de945e860b28242858cb2860726742858b66851333744b1810f1735086e4af89610b7a258a077c0f106a203bc09d41a38346234a0f7c041096903be07883510586197c1a780ef06da040ca2986470b6e267c7ea81ef03064344982912c83df0dc407840ef858603c41a880ee825b04b481740ef8ace482490189e101de0a2488c40f7a6c61362078c0f701e20db427484ef069903de07b830303de07f49d7860f060907be0f7879b09d60c0c26986350d860f8c858821b060a18440f6854c919b024c98748ada11e0c1238bd09b046222b2361c4b5060703c407b86430c8a041418184e50d850c0e078836d060603c4321871701ed07be3cd84e503dd22e60208062915b12842fe479b81e2190c07b864505c603c407b84b50c861c5e32281050d8750c403142e380823ab48f7806283df07bc07840f781ee13ac38b84e501ed07ee0498a9f0126347c5fa8c45224a2e6a07bc0f709ce07ec171440f87de103a12ac537203e474a0fdc0f106da07ec12a42ff83fa0b96172902f09690b9609684b4813b024c04e809f11710956078864506da095417f836d09660c14172943a85ff446c259812c84ab03c41b68255283a12d212ac0f701e20b0c467836b06da13a425a84d1024a3d5c049930f070a041499d8063203e454c05e8e5504a90b165f2823b151d03de078836d01ee07ee0fe82ff03f612d41f8905d0a9107be049836d0c861b0c90440f781e2190c38b80f71b2a0c1207bc0f10c861c5c36185d505860e1407b81ef01e203f425980f7020a22b416186430e2e1b0c2518385058a1e6c20b40f781e20b0c1b680f6915b135438bc0f106da0d32096d26f115903de06d920313c21424a3040f1825a0a7c38b812d01e203dc3abc1031f4a3e8a0c9c1871e7103c638b80f10eae23340c992ec81e303c4171c5d50586024c1c282e281e304b407892ae91e3257c484895512c6487446f40f1825a03c44668f5d289a45341528eab231613f2467c6550d8503c6a2980f09173176c45c48cd820604b238bc12d05861c5c46648b980e60e1445887ed1072230445c930f1ca11c5e467871711e2413c9a28fd507f923c6096801f020623c2490cced0a0e32b2478cfc72119238698f8bf491a34c1485148cf853e04b23e2c56b0ad238b238bc12d021604b416187170206064c2db86470cbe135427787c51f8e38e2162c2c51d06108c74547178e2e04b2466c0f1217e496a465cbdd185a0dd45bf486d8132026c2ee47c5a60a428c27e4717878e3e8a34fc69f17a11b1e310864d1e3e1e5a34fc6c706fa4c4c5cf4389a86a09d2096c12d09d20e2231dc0930b76346c61d9197171d169672b87ec8ab33a5c4364389825a0e2427792088a93456ca1d4389825a15640fe82c30c6e13b44f2869e8613067c0ce8c2a834725340d18918825b04b4272830389d60d32180cd1b19da144466842c58842107c74341ef8e2e39a2096c7c521ee026405e812d209e07d43068338825b1f140f784e7017e026c16183890132025c05e82c506020c0c0f681fd207e04b4259869f061217dc993809320224c3c46543098136134427383890d3e0c244658e670796105c80884231c923a2474285a506190c265128599261d0b163e281ef09ce02fc1618389017a0b94162865910e21a7c049930f287646dc46542c58f8a025c02a932f03de139c16283091eba4dc4113914d02750b163e282c307120b140f784e709660bec2a492870126407c171454989fe14c494f43cd8a16234a171d30f0b7639a20f7d0b103de413c0fa860d119907be0f7809305c60c0c3068f0524110b8e99d82e305f607b40fd8789005207bc3e28231044e17dc355854910c227c41e642e383de0c043068f05069907be0f781ed03f61e2401482e3096a4d5ca1d42e383de07f41718861027618ec94f48618c5237aa171c1ef05f607b40fd87bd0f1107be18082e321ba07bc18481050f8a407c17188cf01322182467d01d081a152a466c7c521ee02f404c83389197398c2108e6690c3088480a436599e6144466b43499972142c50742c385860d221a5c8d30a1624e2044c86101110d261a484e502850d261a4834b02860d9418190b10436) (ReplayFast.packedGroup 6 0x2d42bf479b937609ca3b6c5b503f247c2256c0a3093212b48bf469da106293427e46558caa1dc20a2c6f30cba1dc4274823d0b761a740a8876d0a16282450389b1131205144ba476d95e62f0c6568a711966051616e81448bbf33ec67b8b0b150e33cc5ed82dd0bbe1cac67645df8b7a14fc3898d8b0eba05443cc8847231113ce2d884f300c2177a279c65b05a60e0427945dfa3da0da42ef47578e5616ec49085070b8a29c45e1853f0a960b740a88d8a8e5718c492785430c211bde3189129043a0472379c543247a08749c5847b0de60b042ed46f3843a150c318923d26324e2c23d93fd03fe0f142ae94050a091b0e46482608d7f18b431f864121be446c2a1821d22064c641e281fe8a9b18c42a646bb8f3a3de212fcda71fd101de37386e10da63d9c12f807727a918ee169865b26ba41ba2efc2d30a0247b41d885851d96177c26c46398c8219141dd4635a5d6193a30dc1010f6e12d22ecd30724e1171e4be94048b8b491c679457da49233da19bc65d19323b7c16083368af707b410e91e706521bd487e455585d2034c2aa45598ab233dc3b68c86871342941c440f581ea346a1b2c3651a3d15ce9258cfa8aab08748f3454da3ce034c9a5434984760d241b1454186ce09d413e90f7086e12d40bb934f0761148e039806f04f107ae10a81eb046d140610e86312291130601382e7042a4d2a24ec6e30df2103a236c65b1e65109e79b83b488230b1c0d7c36906a606ba207cecf1c7e4f521fecfd914cd07260e484ae87db08742a6407980f2418a1f2c2d3280d0f7e0128522812312dc04841a58c4e06921e4c0f3121d0dc6027850086d710dc7d24351815e3ac21a7c10115c10d260f28554866f42f482c412d89ca07d4096823c811f11a40474331a55a43ca197d35709f90c261f383ef21624cac28e90530c21099605582648393010c0e441af835e0eea183c4b50607405c2a542ff87de0f9c35d42e5836e0da447342c3823a4a1a11ec1f5096907ce3c0941903e64d3c11e4297a60649c2121c24304c3176425a42559e42404a126c3c9274d07f605e827c83eb15dc24a41f18d3e1d941fc840883930e247c88099049906f632e8646820b1e4c08241938b623eda082cebf201d03ee3958f5081e3514c08184b507d60f8c0f8802c81df19c4379409d81de135407880ef0c5e0b0c04e833705c2087419580fb288e03c41708337043a479c08f8105251503ee16180f101de027419b821d0afa15ec0e4908120ca098404b87d30fda20e445881bd1a9503be07882c301de064c04e82e10c6208741959447070e0a9c0fa80fb221e2ba20fac2e123ce07b6537854a832713a404e80f10c620b84077821d23ce461c9a58da704a9043602384ae81eb4dd464540f181de03d47e880f08217025c03140fd994a141c67240f581ea13ac0fa80f581de03c407a862d05c20a5c07883071e1903d607a80ef01e218cc17090b1052e03bc08680f081eb03d407780f105c203f431c82e481eb0b0c07780f105c207b407a810509f2042c11391270325042e077810501e207f4a0786450276042c03141fd820a03d407780f103fa27ac24a83e7060507b607780f105fe4192086c2e120ca07b40fe810c860f190c3b843038c8a42142b1807120a50b161628d0685cb13b417242978f7a125214ac4d320990956272904c840b007411041fb89a248220fac1c9052906c642f886a82170b540854193870e0cc2086c4b50c223b8c45640ef866e02760c9810d013a514407783fc83270b0c0788351013a04340fe8093261e4ebc30785390b62486ca289283070a0d3c125819321ae06c40fa8a9f141e4ccc65c80791acd07d61a581fb03ea26745ca8b8f033a42620fac20505be07d45048541140d081651b81f512e907ee59d89b111c2517a0d8c093261e294461d8c41169231142b98ba68327081414b410d85860434078835111990436086809d11de024c08682c301e20d3c1a8819317ea258c6878b9b266607ec68f86fb0dfa1bc43ae8ec52066337421d9018832703c4086819306da0d3c2728756832703c41a880930606064c0d880f106a2024c086852704aa07d450487cf0fa225d418489fe83eb067481a41938362024c086852701e20d3c1a8890911be1ebc47d87ad05be18840fa815d12be23c414c823b0b8e171437d86f91efa1bc438382af0626064c1c941f581e20d3c1a88093069506c6086809d11de0b0c078835101262d245d38c45069e246408683710df61bc476284d1183d043616180f106a2024c987809d069e0c1c0868cfb03ea08e49a29332821b0c1c16180f106a2024c987809d069e06c46798bdb16fa225c672894d1132188416f8309150e4d1411c94131efa45dc37d86ff0df2171c2e286f10f3a1c1c85c83131dfa0e4c08686be86130b7c310829904761bec37f8f7d22ee1bc43ce82af055a171485c83131dfa043495a41b1858603c41a8834f012606c2183c2c301e20d4411fc09324ae30aa0facbf512c62e6c0d386f71d39077e465946128cd06c692b81b11ce2492c2838939034e40d20d8c50716cd023e067808e81730c2405c81a713e9042e355823e8173246418489c2813b03c41a78351058602e40fe8093013a34744b08c43172e34843108bf1021616ec8cb92d30f2a1e740ce86f90e1a282c14c836d12ca2a72085cbf1172e)) (q (ReplayFast.packedGroup 6 0xce629e91770c021c02180c339122d04f65f5813d1a3506f615582390fc5064e7b493d503c21be413a87071e1d04f63c8813d18760ddc0c98f771ed21b8437586e302a23a8c383885f060233b20c9c54105560bb409e8c3b06ee18d47f386ff0df21c1c42f8ced037a21ac54b92e90562340468b8193274d21ae09e8c3b06ee18d47f386ff0df21c1c42f8ced0df63b9476780e106de13a41b5c36b096918d60f085410472094431a8a968a8304f461d837707221c342a0463585da04f461d8377037a0dbc31a886b0e1a1bfc9a18197081d21ae0de813d18760ddc3ce854105561f8c69e864d1242134497541bd85da06f22a0c79d027a30ec1bb83910e0e1be42a0485f827a30ec3ce88fd19a20ddc77d84d712b118d609e8c3b06ee2c743708ea31ece15069ea815112420c069bb88470c6906f609e8c3b06ee2c745038f8109ba25643ce84d70c6a13a4180413d97d6150409e85b506ce217c0de8a068abb15749d3485f8a8204f42da8a2d124104f6680885f1a2604f45c78d1b0b7618841be864d0f2a1be43b092e108764f4c281485f8db6150646185410f21216e16f829906fa1bec396c6f12171150654b813d171e150468091f90df6248454b872d1a2515064908a971a2613a42a086fb0e5b1cb45f54541827a2e3c4ac82db11563b9437891d71dde0784070938d09a2334485c8373145a431c136801b008e0cd6361856083b318842a0413d924213a449088c3066a2c7409e865d036e344c0ec8a97102b0cf483b41d991862fac76781d90e5904f649080e1027a22ac38f41bd8a1206f46764791813a2c72396c2dd04760d8c1ae815106e606dc1b490c702fe02dc396900c8f173a043c88dcc8cc702744c2446782ca032c034805308ce0a1c3314199833606643c547ed9612162458147e38b66259a3e9cacd16120ac450c47b795e6141c585478d80d63ffa3b6c2c701f11dae8a1831884570fcc11585ee8eaf178c246472b81262e5a38fc4d101111c5e046847d0a6d1b060f08d308be717cc0498c868d2f464c767468f8c420c449848efc8d0f0b6c1bd92a88c730df490f45f389ce429a2f6c1a70bbf171c2ecc4d50a01171e9ee88fc8b4b425c63e457786fa1c022a6c23b21d23b3a2a4c3550771151e0a592988a031404623850709ce315a2a0c29906fa458a280c09318bd13ce55181e5144d042e00c810a89bb1c3437586ff0d1d13066458c0506ee2eda1e4d079176d09361e4824d0bee16c47918112849b08c412644ad8a222c42126c40507924ebc04990eb23aa093490444358c16183c9c8938e880b0f2403a85b10cb221c42f984771f790f262d891bb257248d21ddc05300da117c343439f98c6069c5fe43398a8e067c2f68c28821b013408643379e9a12d2196c1cf013a081a181c1e506050c960f282dd10610bce0f282dd0a7a05441b182f30df50c0e04e8ab084df107469440b181623f2479240138d2e1c6425e8465002644d207dc26f01f50b3e43681c484334c143c64215a60a463a09bc417082a026ca49412d825a13e40448137043200f410a4219a1ee13e431681450c7d04de27c862d025a022410c8137007a15dc867421989f212d4020821580c63f742ec412d825a478427c412d825a13e4316863f0c82190c1158227059d04b610e84f90c5a085404484a30c7e08ac11390f70606051476381010966018c94e886d043207540968325111d04b60968e1309ba31c41288dfa864b16342cb8814860713e431683030aee04dc01e932b065a3f740314303896a010482e806326ae4a7427e42199bde354c700876b1c0d05165328e38826b11c42ee412d949e2374540408980aa04d40a284e5067a0fa4395912b025a02240f5d35b073d051600880550b4a19740a285b10e2e10d20a2c33d00aa16943b68337028904d602a8227026a01641f484b50d82035450a4135844e08ac87b833d22d6024c2d28c99086a0512044c011011104b619e84f281130d0419e85df0baa16ec3ab934d1c8d015604484e500a9022602a8059067a0224962821d265615346d6408980aa0cf46d68089058e0b4c115812d07760ca2096ca6f026a04dc7e3940281130cf402a8dad025a0da4044830320b5022619e805500be36b409680f3043208dc4638da7279a0e04051808903d626ec2028441079102260968219067a01541a082371b5a231c1c0903f0a96171c0b98011011104b602a812d1b59086619e80551b5a085410c8227095a0c940968369086e1e0428084c10a820ce404286388a030cf4183905a898305741a0833d071a17547e384c1002216ea260ce5f1c8e35dc70c82810f1512b619e83b1095a05bc2a544ad867a505c1d843bb8b6e0e6a1d1d42711bd06ee8b084fc825b40ec2a54055867a04b410e805505a2018c00d801f02464f349ce4055867a04b42d281bb043a0e8c8f3833d19324b7c17480552656041c2a443a38cba0cf483b86310982048c00d8207280d06ee096821d0a02169419e81bb07464b7a096c5010b4a0d04096871f067a19741c08639077604ec25680bf0cc91eb60f78062825b16940db812c8a030cf41a087ad0a021eda3dece2308ca38a23dbc33d0e3e0ec23d6c5a5067a14d428083410e3e169432e833d06820ecc332813a8b4b0d0427c457f8b4a22c22aec3e904c21572006c00d1bb200346a78d8c816b) (ReplayFast.packedGroup 6 0x37c40948003007203b47dd8493091a3894715852708aa116c7968e291c3e146c2c282a102ba001470d4039889e00cc05587370e6a1c5433c807f049e094c70d832d0a9e0f82007c1290006003c6db812b1b32053c05b803d0d8a388c7108e27077e107404e80af00ba377401c8d5f02c2016a01cc00f1b6e04a40958d99007a000c05b8e210d8a389c0a78e23077e107404e80af00ba3774067806908b2061c02780178006021c00b8e1d046e17a40588267223d005e11882631c22386c01c85530396005a02ec0d5020e05740b98d5f00b7113c1ed400f8252003c53784b726b201c4001801122be02dca38805b1c4638843de8e27083e3fdc21c872121364b7c3a18e11011a154c2f785a080b702bc53784b70006457c05b94711c46388471487bd083e29a4295871d0e6e12443b7848b1c3a178c2228e2b02323892007c1290006377402e8d9902be032c05b8e2100b6008400d8063083610e42188e271c4602bc1df800f1c46014c22c80031eda004405e8eb501ba387c79e8e1a817b388c71585ef210e178c109400f8006016c00d80630862388c21c8e2708b202bc20d80b71c4237746cc815f032e38a4295800f1abe0f44794405b80b6366400180b7213638447ca8e210aa6048c01b84b70996388c3de83bf083e09147fb40b7886e010480a823125bd01760948003007a034c031805b89a6048a001c003016d003e22792bb1fc9000e08980bb1be2000c0598d5f001e058480e8ddc801f016c71080bf1c4e02cc6af81130006003c05d8df103123f9433b86a300ba0c7c80e8db713ba377202ec0bf1c4e02cc6af805b1c423f9433e86b5017a38740898003001e02ec6f881890c1e183442f80a51c3e0ec4123838f00ba26e40d48d97052e36dc087898e828310c4711411382ba016c7108003001e02ec6f881890c1e183442f80bf1c4e029405e80b31c3a357c019844f1fca044c33e867f0d021ad4334873b1f7638ac3b58e1f071e0a140d681a9056e04a42408d97111e1dea02dc003001e02ec6f8818910be02fc71380a5017a02cc70e8d5f00ce453c21b8e2300a611640e1805b09663664017811300f619dc0e786831c3e0a1c18c8e2a80b702ec6f880b31abe070c21b80bd001e000c42f8247063e36dc0a0805b1189091e70e8df11c3e0ec47d441c382d21c020c4c189030e387c18f8db68227000c3068099049e094c0e1400f801e1314711400f801e38840598d5f006602fc713844f096e29a438d87290cf2044a007c0bf1c4e003c22c914f1c45070ea008e1a801f12dc0e184c5099236dc0a08e230006217c05f80a50136026405e80bb1c3a37c40c3800f050e0a047158e1b03b6091c7b286a10bb5050605d81411be1070e1328e1f096e217c0528189017a387414284c50992388c6db800f028304ac38041138166357c05d83511be1000e05b80bf1c4e02940a08e230166357c05e80bb1c3a37c40018e21089e00cc2f4826f0e6a1ca433c8350800702ec6f880bd1c3a02cc6af80bf1c4e050471180b7014a000c2248e2509f6377425981851b32119c0898e2a800702f470e80b31abe02fc71381411c46116442f80a50006384436e86810e7617a424640038166357c0a08e23016e10ac05d8df1017e389c22c885f014a4a74293848b0e6a1a94394867906a23ebc89780031c4a366427d8791028e369c6ee81c302a910ae21b8041098e1e4c2ad8610882712dc53443cb8a12122a1a8c0a500fa3ebc43541cf86e60e3c27083b1107905060a0842a832b11743ab4141816e02fc713809b098a217c15585e90862420c3ba85f30af217da05bc0b7017e389c714852b04c902de71480b71c4602cc6af826500ce014c05f8e2710be05041a880bd0bd238720a0c141017e389c22d80bd1c3a0a0470d81950e6a1ca433c81cf1c4a0f0c224843c839f02fc71381130dba38440e7940a8227113c08983c71c410506715842b00ce014c05f8e2710be0a1c2f3835104c902de7148141016e38941e580bd1c3a0a1c0898e2a816f02fc713845b016e1cd43948679082610ae05e8e1c882702fc7138287050238ac70d80b31abe112436e8e11039e0f04710804d0176104c3798df08827026c04b83c5085600b42098ec90aea035a05bc85f017e389c052848b0892357c05b84911c3905060a080b31abd065642f80bf0922389a0a0c0bf1c4e38a422d885f014a026c03381411b6e013c0ca86830d1a1ccc3a4848b089e388428c84b7205505060a08265817637c20a0c067017e389c714845b10be026442984b71156050400080bd1c3a22b47128265049e095c1298e11207e386a456c05f1d7922ae42f80bf1c4e029404d87330916113c8158e2090a738a40c58067017e389c22d80a5256a217c02f84cb10a5223e0278db690d71e44712485f883602fc713809b012e217c2118e21017a02cc05d8041078a40ac8a78e1d1abe37c420984b7099638a4295818b1b6e013c44782871c5615d4992886a911f02fc713845b00ce029495a486b850a3c8470f485f817e389c2108e228fc73774a398db68f23058427d8ddc8e0312cc6cc46f3a25e366207bc74f01ed1b4619e86f285f306cc17c45ff84760d762de835d0e021bfc2ff879d115118d612c8d8f0da10d6e16e83770b8614fc84f835b0e0115ee3ca81970939137e1a284f709be15ea2a0c62d2601))) (q (q (ReplayFast.packedGroup 6 0x2f1c08781251b0d05862c6815f89d62eb20a3c36902de109a0a0c1710b3d04fe27284a682732f3c484810f1675048e3bf8cc2815f02bc51b411981ca27d201cc4e50071045628389028227238c28388e50226139c47541138c6e024c47540fb880a13f428f90b10cb23ef4297887081db050c4c240dd9ab6355c25e8d4081b3027457140d3930a170c59440cf8c3a441a063c61d0c46337205ec5450ac502de9418ead10e102c65238a9f06ee2942057c303170d02ae1b98db880ff2bc42af8011164e134457e8aaf15820ae427488e880fb08ec19c405b86ee0ce2021c02b003e081a01dc53f0b86004a018cf272176449200ac37b220d004e11d82df0aed001671a856d1d25000e0018df11d6600ea001c0030a1e00c427e40039c52016c7118003000a1084713400580fa38a2001ce290156000c03e80131abe005403e80131abe389c05780ab01a601040188e2500b6388c22f805300da001423e8e2b0086387411593f30e3a01fa021c2870bce02c2002c06f015e00c471283c308be014c03680050006028c13f86850d1a025479c87290e461ad421e83ff017a121c11580b11c39004e0218d9902d2004a03ec00300fa37f2055c003015611bc03e80c7094902ae0188e2500b6388c22f83c300fa388406380ab0e6a02dc1ff805300da389c0578a6d019e1a14069c185030e1f8a067c5e10ace09fc2e08e2b08fa1772063ce2100fa00c4712805b1c46117c0218d99000a149c2978e27015e111424587350e7219e435a912f1abe3ca487b815d027e23d46db40b780fa00c4712805b1c46117c38d871d0e6e02ac293852f1c4e02bc222848a815700c4712800301564ca4713407d886e10e402d8e21006238947138445015e388c03e826f0e6a02ae39483c080fb42c400185e90bc6387475b8e2a80b7010c26284791fe100ee02184b48063010c25a80431b32016c6af803b002605a4018403b818e034c01d405b808e000c7a0901300b6034c03a8437016e0e9427484ef0b6a157401d80930ab2389a00ac15d204d004e00a8e270156010c6cc8005000610dc75980b71be204fc6db807d1c4611640678e25002600bc5a7401380ea004c713852b1c5211d427d8ddd01b2120c24385f281b3013c0218d99005e000c3b9827f0145033e0c384490a5a1ac203ec0151d6637c400180b7027e36dc0c38e2700863664002914f00fa38a4069852b1c4a112435840159c4e010c6cc802f000a38847f2867b0e3a1a4c07580431b3203240658db71bba04fc8af8a6f0826388a009c5e11c4e010c6cc802f002601f47118015018e388200ac459002901f60218d99005e001426284cb1c5236dc34880ce8027178471380ab0086366401780131c4610c475e8e250892115c03e86770d021c3c39d848f01b23acc8a78df10a5638a206cc4311d7a389471383c11c41004e2f08e270086366401784590026388400ac44f083a0052009ce270086366400280031d6602dc6f8813f1b6e03240098e2508923fb2009c003016e04fc6db8eb31be2389c2108e27000a004c714847509d21492069c4291d79033e0218d99000a12dc26581151b6d016e0019027000a134426983a509ae4e9ca15805a818f000c26b80b6814f194c865403b9c4611ac00184391bfe129c2528e29014e357c01d8087227a3ca205ec00505360a9c70e8e1f015a3ee2053c527014e14d46f840a780ce119402980431b320014001818b014e05a479c827f1e95023604e81068087000c02184e500b901fe858845900061cdc1dd827f014611f471581950f1a0a1c2248e1b1c3a098c6af4013815e14ac00986af11e901760a393b680b706c471340438086051c00193b68087010c2598e2100b6389c00284ed09a61134497404380b6389c25b804300ba001427584ed012624e202ec4b3089a3882021c0030086053c71140438966388402d8e27083a051c0028003123a13e40d8844f1abe010c7c88b23010d016e001805b00ba4ca427e405d80b6134c0dd405b800a000c23584a5007313ac276809308e5005e237846b09f900160028e2702523ab4007c6c5096900160028f29025200e47118053000600140078df102ee366402e805b1b6e02dc71083bf007605c46ee818d00d243dc20d84590196005a02ec0050076003c6f8803900ba09b41d4405d9be2388c22c80531c3a05c46ee806902f205dc2f4805d074e387c0c782850161017607d823680b7003c6f88005025243dc20d803b02ee36640b88ddd019601a401c8e2308b2014c0018139016e14cc7108e29077e064400b4039800a04a421890f6806701049ab4005800a388400780319d6637c200ac0ab28ca01f2002c4231abe113c01980050032006c01f8e110aa600e402d8e1d0dba00c433d801527c5016e02d81408073154c2278033001e37c4094800325be00e402e871507c1017622780ab001e37c4094867b0e6e3f94245815d0a4e505a02dc44f0066003c6f883f3077e03641ee85ef0e224ea438c8e2914d212f425b80c71b6d00160078df1216204a40018063000a00e46af82311c22113c02d8715227e0efc0a0405b889e02ac33d873707963f9201cc45d08b638ac9d48e28800b357c22780ab001e37c409480031c3a08dc2f480051bba00e424687350cf23f940ae84e5037d00e622b845b1c4a13ec71440058bd242c422780ab001e) (ReplayFast.packedGroup 6 0x196c26a84d7010a134c0d9813126e20504590813a82830c8496f4131810a190406083a9073a059c0bb901704f21e0419484c909fd030626b864102ce07040988177018104c626b81c10c82059c9298f590183071406080990261021632082e702ce0eb426b822f038212bc042814124a50a4e9c48726845f0eb4320863302ce135c0e0829324a608bc7ac82790fbe0712149c3ad09ae07040bb84d30c82059c26a822f04f23e9c32f41fda1ee07f40314285873610d20d1c2cb0cbd02e605c81a284ff0cf42aa41319fe609e2048d2d501223372077c10f026203bc18a427581323e5a138c271226109be04c809b093e0b5c993426d94fe170c53c4267821e07b2132cec70969098e2c4858d0be5096676780e6848f02740544245896a0e94281423194c2163454740dd81ba36c41298df51bee12f46d7422b8ca616cc8dc42158a0e02a2109d18319d105060a081711cd9045610684e7022908360498908840702741ac4115822a039a0f9c345013a1354275812c83db07b4273945a8313150c0c441ed812624aa0e7c37d24f5070e0d385c6818f185c063407f80fe2c92088c627022104ce04b8132837f487c30384be835b16c4329912907ce2bba008c055002206320c7cc0505622982008c011068a13bc0d687710c82486c32183410c5a19540c781bf03f244ac0f984af04ea0fbc1849432837f135428085f3049606fc0738b9d147a2ecc480820f05621da47da41bf8be6070c0df8a57149617b446b41c398ce249c2f68c00837f16f411d8e4714b217520d6c65528b900460d68011031e47ac43182ed09d21c7c5db8c8b180a13040df80e11d9e418437081511d4613fc9bb850f20a214020dfc9d30d52218c2f9937109a24cac28090890c3e04f42d292d325f2441c0cb8795056212744d28a60835b024c84941a58a0e039a0c7d3a701f645420c6cb4d031a024c5ad418d8a0e139c5a84055a04213440c78b53031a2ff40a188592542318c2748054832b3b14280418f86160aa48898c74831b06345d78b53123e063c63181a5032a14020d2cc63071a31dc26b8923073e177a0cad0ff09de248a0c7c4e7123d063681080110caa31d20b2c6a1278e11c421240a9831e018603080a9161215240bc40a982f202a45818165161608442c78b0482cb05e40548b0300c20b1c6d281f927f102a604980a9161501860c68b0902ca2c0c2cb8ad909a6063458481651606165c56c8061160a065455484df0b2a2c2a0cacb0d15ee26140c68b0902ca2c0c566859715b205343cb86f101ce3c9c27688e4831b06340c7c093161506364bd8b2302f105960308b05042205e2030c06100222c2c0bc880123c22c243f6859115b2080c28e897a80c32c345548acd02f2039c0c691970f2a1be474e823900c22c2c2c7858b161212ac58140619552465c3ca86f91d3a08e4335817902ca063c2558b090b22018456c4165a32e1e5c378837b022642e40b2418f9606163427b8ad8831b039c3358acd15522c341bd862502f21ff43ff85bf0b92172c2b5868f06f6093c9e486ed0de2062c38483271f110626314811d0ac105e60c48b09130a024c5858179155206349588acd0fa647a4586417981262c2c27580931616063c2778345100205e20c7c093161620040c6818f155206461a286be831f2c344c281891612024c585818d25621f4c8f48acc831b2c140c48b0901262c2c2c8928e831326140c68b0501ce024c58586290ca628648f092b125220624554418d81ce26140498b0b14324784554803b1619062656681130062059626a8af682c316c42ae415f86fa17fa054c597251d00de0f2853d05ba08ec7bb917d10621b9c37080370da61d747b3906304b216a42d68fe701520594225829308c6063c7ad412f8a6a0852073c0e709d604ba073c0e7025f024c5ed40e7825e20b40b080e7068a1afc0af40e782c2027455d812f17b22eb459881890c524ac42778211174224145218bbb09460ac424284d5178e039c08781ed1b7e08bc11482c2831305840c68bd882c304bc32985b109aa4e6c5778160825f027455d8bd303122f6c097818917b62f4c5d691e10b2e2f620bcc4d5025904be2778179256204ba0c4cbd30b322eb20bcc15f02c305e45e9816117a905e626a81790311057e5ea8bd912ee16440af8bda825f13544828b31178e043c0c840e7920a039c097419197422cc45ee81df231a41a44d486730de21e743848191232e0e442f28bd883232e845988bdd0f1e07945918a42831b13ac5d6859117a90626277890482f32f1c2758bad105a16c432991e127362cc45778bd507f202749cc921b157600b40bc86e1218214744d44179813a2aec5e38b310dca1cf40d28373025e0d540ef412f978e2cc40878129025e04946e0818903be06344d4841901ca36cc1da83b102f20d9c81d9225041906365988bc7021e04a40928dc103be06241b483b51d660c1a0c4c65703bd04be5e38b31021e04a4097865703be051e0928dc0825f2f1c598810f025213ac0a389a9218203943748671025d051e5ee8bc703da13fc27e8dc11b963af40ef86490f160da423b83b3076a0a6c17c40e7a5fa24145988bc7021e20b41b9812521721bbc37190c1135212a479080a1070a195c1b484ff028e42440518f9d084e361c6dd82a31b7a05c407380031ec2351a0bcc9051662)) (q (ReplayFast.packedGroup 6 0x489a025c00305a6196c094804b0bea17dc2828c4b15da10bc961404b80060b4c32d85d10ba6312c2fe8033817e028a001c2d30cb604a40198003046e10c421c85fd0bee141415288ff288a1b2c1c590710111000e0018033005204a4113805907720b4c32d804b0bfa0c8c2fb85050086081c47f81d3288a017c02c8f2d014211ec78480888097012c02f842f092e126c2f793471c6e47b2025c2d320b60ec433284d9092e4d1a019c00305a604a401480332136026404d80bf264d00ce09490f7077200cc00182d30cb602dc04982311c260b142c68bb70476320a014c0930279000e169865b071a1784094863723c2435478285490c2618ac019804b026e43dc0928029009a0b6c031810f1b7a37146dd8d470502014c15986d90d7a1d6c042856d07f6000c077837f044e06646da408584a6014c14082db1eaa296c549859d01de107c1fb883103320dfa031c12921ee04dc019850100c629dc5e58ccf1ae208ec210841f1c863ab471e40638a0204a409b803300c629fc520826d06fa021473c93551cc50216094858d0ada29d40018227016d018e87b8d710ad215b469f80030d560a941028062809b43dc09b8033010a01345158b2f16da35c411d856d1c26089c0014085a1ee2cd45c58a3116aa08ec6b88e130842426c05f8e42809b43dc019804d16ae28cc1fc8d70809b43dc019804d144e28e41fc85c31cf216343558a2f213602da026cd7107f20632014c98500522a8c5508aad1422100c5534029930a00a40878dbd1b8a36ec6a38a1d04a60fe4509404ba1aa478485882d30cb609bc21c85fd23e614140508f2c806707540f5402995f62c0450b803b1571009e28487b480430964054401f80222b8a00dc01b003a1344061401b801a007c00d801d09a2135c015401b8036012c00e84d3004213448a884d309a2354c127802708d602fc2524027896e009c70340218096354c00d84d3096e093c70280291c0e112401080278066380c07480268067381c01984231c0100ce1e2922080531b1400d402789663802010c09318a5006e025801d09a600340b384d109ae0704101802b1b22354c0198e05287600ac10181c1004e008400d802920ba1e24700844b0126412449c403389a612d414a8fd90065012e00e8f28803f135c101401d803e059c26984d7003a186c7638063016605fa00ec4d5003e040426b84d31fde0074038801f020203cc8a0862f020605cc006921305d60744691401d8096007400f810109ae003426981671fde173c09d404b89ae0034101801f02e6134c8b582c7003a03cc038804b0f3609cc11280848097135c0068203003e05cc163816f02ce40c41db8641046645e200ec2cb003e16cc0b9816704fa007413c86db001a3aa426b86530406078483f810101e601c4016810302a2024c11c92ad28164c3c95e804d1cd1007e02586db003d020675980630166060a00fc4b501020f9c00f84d30096050c26a84d1001a04ec26b88612085020626984b509ae07bc1f881f90b6a059c0fe404b89a6059c025808109aa134426989b3274e197a040c4b509a601ca025c4d7003e43dc846402b812602e200ecf9304f90036269801d010218cc006802b020a439425a84d109aa059c09d85b3079e43bc025402b803a07dc006908b0c66007475f84d7010213540b384d107e212d40158f011d82025c252808d016a496a015c00d2116035430a401d89ae134c0158081001a007484584b500e701041f8402b803a12d401585b3010213540b38fd9021a047a015c08109aa04ea00ec08109aa00742d9813b043a00742d9802b1116160c80f93b68057020400e84d50b6604ea00ec081001a18cc872802b003a075c1f6401d803a18cc006833321ca4f340b384d109aa191c1cc86950cbd00ae00690e5003a059c319802b0c8e01cc9e6833307324d3c7c6833e80e7003400e90e509a213540b386470f0201cc19f401d818218cc0b3801d0391030626480c0823f05dc09d40c18202047c040800d0c66184414784fd09fe470487790a5081502060b385b5042e135c0fc808107de07f2040c1f90126059c2da827b09aa090c0fd4073850a068a00ec01d07110036307800d1b8e135426984d702620504080912700e60504098810105ce0ba40b390ab005a087c7f9822f010209e42d9888b018108be03981410262040417382e902ce42ac1ef802c843f0aec16483de82ef16cc0fe414185c2003411e4131801a12d2025c2cb1f4e09e2006c2e905ce0034025806f005a0f8c26b90f6818304c409d404d827a23848be80d28097059c00680730966060c17382e926ae183c3198906801b01cc17482e702ce1344025804d07d6011c15f84d50946060c049815b0ab20034905407380e601040604131a29a513410f84cc818301cc00f84b502021252039c4d10182135c9c18072810b27c409d407389aa030404285b300e6135c26993050b6a176c09d82e705d2103401640858182021475480c389ae0702060c2e705d20b8426b80c1235250ea060c2c700e60b9c0d98167010a0cf4174802d07660e041ef407382ce01cc26882931b4a059c268809f0526375406184d5004a134c1f880b59baa01d4037833d1ade21dc43d859510dd0216268864102ce02149958523075e0a4a042c64102ce135c06083a9010a16147f980b4810b1904060839d0752) (ReplayFast.packedGroup 6 0x1ac0598de31eca37b2059c06d00d602cc7b283451c8102ce03680671af639940b883471c1a069c08a409781fe02e40058097070a01a4036806700d602cc3f7882106ea42a46f68d7b0dfa05d4369875d208e22ec32990c5114e40f445940b38172002c04b838500d201b4035880506ee1bfc726879d0f0a193c3098750812f01a4411885110220df47b986ff0f3a1e1477e400b80d202d428780e9020a002c41188111ee63e1c7e9400b813a041407480b50a1e01a4035800b0fe6025c3f8400b817202d428780e9020a02cc1c2800b09f601a408f80e7101e0dec89d8de7034e0d5c3d0411f80d2019c035932306ee45f430e86211a9a07840f287c904d2446c40c40b380d201ac05987da820b03a405a850f017201a404e80c3020a1f6c3eb8127285d030e0618844820b02e408291e10281041607480b90016075405a84fb00d20414383879523c2047c41982b107220e5c1b987a1068e15046f281db24a1047e1bb88fd02750416034806700d61b3c37c9047100a478441940e98172002c05a84fb113a21443f7883b01d2041438386f922aa20349ad836d0675041644e806700d6478445d82b1208e0e5c36687b31ece438c8aa880c81d320ec3f7885100d2019c035838510420dd48548d4d0dfa09a436990471176194c8988dd7034e1ecc03483571bcd002e05a84fb00d201ac0058851107604c41c2882106ea3782005c0b509f601a4035800b023e208c034806b070a20441be8de0801702d427d806900d6002c0988385101e0dec6f0400b8a1e01a4035932306ee1874310861f1bc20e141c382a31bbe376c18d800b1b5102d605c806900ce01ac27f80b501d235ac0ba8105108a22740738141100a194c86286fd111a1d7481e8892820b01ac05a80e909fe019c6b581711bee02e4082885101de069c72787b302e60e12082c06b016a03a427f80671ad605c46fb81051046069c3d08173070a203c1bd8e4e82e70d1c722410581d201ac05a8069020a187c9918173068a39120b9c06b02e5041608284d5108505ce1c2881106fa393a082c0e900d601a440293230dfa1be430e875d0e0e04143e4412780d201ac3f387dd0fb61fbc0d393230f3e187c27187e481d302e407487e70a0e1f82074c0e901ff039c283882881d303a407f87c9017201a4033806b06c21bf4369875d024e0504449903d04ba49fc446412781d201a403583610df21c1c093413b80d201ac1b086f90e0e1bf43698067208e4d0c1c881a71106138c0bb41278a52141c1c98840820b01b403581050b5a16ac29c85b91cba13542758ebc820b212484e888109c61ea2074c0b509fe02e426a80e9027603bc0938105035903be0ba817301dd04ee2888649027503fe26a80fe820b019c0358104824f20ec428806700d635b437a8d6706ea041441040ff8ace02d427f80b900ce01ac52680ff0276049c44481991ad212f41fc8d4510ca13dc537419990a201ac0ba817302e203bc0cc86f50a5237e20ccc06b1be6392c0d383f90f6613dc432412780d201ac288861d10564c5442140ef80d2019c03588510fde20ec1ba80ef104103fe2b38a4d016a13fc05c806900ce01ac07f817502e6049c0cc8649035a21443f7883b01df1b24406915522fa1bf40f286d3114e411c91d80ee833301ac2b48e4a824f02d427f8567149a03fc0b980b91fba4b9a07fc06700d635a42b88d5d01fe3e0c6b340ff80ce01ac07481ad097a03fc5378d44816b13fc05c806703aa1d3c7b281590ea218ac3168629024e29343e48199016a068c0d68d610ae235e20d6c64910a220ec1ba8820834735f46c18d49097a1a7a0ccc0b9049202640b992e682ef1e7c3d182b10f550506034806700d6211444e80e70fce22544029045208d04ee034806d00d6211444e80e7112620146c485aa826301ac034811f868a377a082c3451ac903fe033806b068e3592077c84b11760ddc41940e9908622241bb882a81732c8c05c40c38a0e2102060c6ff0d7502e605c806900da01ac4228893112a227440d87670dfe201407340b98a0e01a4036806b108221d443e887310361d9c37f80b7900a20a205acd631b0a15c46c040b38fb2025e31093228087010c2738097009b01343e84097915e02744048097114640f43b386ff22aa20da04bc097008619744d940978fd622bc04b8373008606dc1b4865d00ce01ac04e880901661b3412d82ab193206bc19e87af103e0b6c268888721721bbc24e8836816701a47b38363106d025e02190c7058e1fac45f8043218e0aac036806700d60b4c45b825b0d9a1d2c031c81b115d017e8aa80588087012c04e805f008613ac412859125621f22021c0630086018444e88170cd6455426a84ef06fa1bec43f872d0f4d010e031804305ba141c26a84ef10fa1e9443486391025010e32b804280cb362440d406389de1354032808880bf017c031809d00da01ac0428061113a039c44991550dfa1d742d7903d0f922234046c4eb09aa06b2042c5090a0e1f02031c5f900bf017c44a850710e9017e1b486570c8e03fc448809d0fee017c3fd85071125017e3fb87fb09aa141c2a580e7111a0bcc3f3404b8096226202cc09d1011013628588788097141c43c40438fee3a9c013403f8702028a001d0b10252000c02183b9009600fc1f2404386463ab4894403f807e18c402182072656)))) (q (q (q (ReplayFast.packedGroup 6 0x534563865701862ad426a86470a020da476281990c3103b60768c00829b05dc04e902502ea05f4322801f031a015491d85f30c823f840c7819d0a0e068c52e8a5709b613a40088501029a07b20d1c18f0c8a063402a801f247617cc158801123d2139c693419d831e1914320818d00aa3f8400f923b0be6313c52a82b123d200420c7c645003e063402a923b0be619047f08a63190a0ac40c7944b1771066627a81ec831f00440c6c18d031e298c0cc8b5d23b21b847b38175180e32148928bb8833319040cc418f82ea063c5fb818f031a29540f28c4f25fe2ea2013c377004e4be20ccc771003d063e0c68175003e063c2f991e10a0e13bc0f684d50a0205dc52b8bfb16a20794333418f831e141c320801f0ee2063400f8d2d0562079483c8e951655063e2838175003e139c5fd418d82ee349c0bb945d02ee06340c78c490c8a007c44885f309aa140410784ef0f3a07b438681a726861ae20c7c18d0a9e05dc28388570c8a007c44885f305da135428084ef03da05345a8834502590536087814c831b05d40bec177222105360a6930920d105de273801e82eb19140ba81770be6007c9588355228e1754870862b031a13bc280817503da04948c241778286007c082854703d905d61a0801e82e7139c636416da342007a06cc09d2049007e049801e815743dc9db818280870ddc207401f81b2007c6458055015630140b685f3008629840c781e50791010e64591eb13a60074280861f06de05b40558c050be62edc2608c830b7a010a00fc54f18a60bb42838c6b09d213440f68501176e322c906801e81574484849814315c62edc0db865d02da320c0b98c8b0156205453040ab85ba17cc05585fe82e7320c0a18ae3176e06dc0b685f306d22d6c64581718c420df424e8fb082db0364849816d14c205c402a81e5176e3ddc3708f6705ba322c8908173180a4bfc641417382da298443181b71f3e320c476837326c105c69d3912082db16cc890836f18a6141c8358c6a82d702b405a4119823202a20abc76d035d052e0ab90b11f0904ee09d865301f616c426a8131253a458475c41418f8a263209dc24d09f90016002856b0ad238c2098c09f0a49049e28e8650823f047c2738028823f235465e410586aa000a07fc22d031103be4b491d681d318d407340bd87ce02f2064c21d23be29bca1140258a861b44012939c81872b941be8ab48017002c79c40c18016481a05cc00b256902de0058370816b002c79d40b3801644da04bc00b1e9102560058660811b002c04a408580163c9203dccb314e208ec5e1406d8a8618c4858806d043a4c64881840703fd01b6943842923c901ae93692f680d303047f34067a196190488d406385163a6202fc00b030e03241668f490d321a6c33c86b300f60ab40d440598cae41dc02c82c700be4fe4139405f829602ec275909a80b30d0432b814b206e0b1c87b84f1282e09c43c38236809b18848b2404b88e624e41e6804b123219740db804d01f625844d989631f3e027408988df12be012c48c87b1022a0b742ff83731f0a055a026c04d01c2255402589191272257c04e81130f623e7c02c8151022a0d2446f82bd02d6431a02cc04b12320da40db817f09ca43da026c955009a012c48c86db12c213942cb81ec809b012c48c8369036e05f40a8895f12aa24e404e811311be0d241064037801600da025c963041a0274089804b11be0d2c026896100b20e8c97f895e80b31ec40b0404d91be0ddc04e811305ba17fc4af404b80960d2c89e847280970d2c1bb8961013a044c00e836f1286187c4af821b008722a4013c57b25a5002e049804300160134031400b80160164031805f0a121f9a005c04b09de017c031806b001614243d3400b80be02740058067004e02a2033c063033a017c025806900ce03940b686ad1dca4304284889523c2205a035c05f00c6019c03590470da61c2c28491330f4d019677f8f8880c7012c273800b00c5016602c80650a1621f2032c05900161f52031c0850f85017e273804a80b3012c02f806300ca142402c406580be018c021806500da025c284808c812f01a40358833100a212a046c06900d60234402884511de1fd2046c7f311de039a036c06500be018c8aa850b1051019602f8063009601b403586fd0eba40f42d787c90166025c0328833011a20ba059c20111421424477888c812f002c4038027100603ec05440658096019428484e711190196034806b0b6a446c0f0917c80c7002c034806d00d61eec3e587cd012e16cc37e875d207a16bc3e387c9223608040f0917d0f69017e005806d00d6017c28487cb00ca025a02fc06d00d6017c40d87670dfe018c28580978016010c034806b0f7620143df406380c6010c420406380da01ac40d87670dfe01a405b405f809601662738892809b142c420404b809a002e02586cd1ece010c005884d00d201ac45f8805106d012e005805f0fd6012c021884d00ce01ac82388b701f6228c831805880bf002c41b800b0096017c45f806b0dfa1d740ae89a500da175c03188b68097012c005c04309ce030c04b800b017202cc1a2806900da019c0358d731bd239047b28e6506ee03ba059c0970c5a002c05c806d00ce01ac07380b306e602d41a28d731c8205c40ea8e0506560e3c0ed92511cb102d6034806d068a37a2059c06900da) (ReplayFast.packedGroup 6 0x27458a837705ba028c32787950f3a1be4386835f0726065c07540a3813a2c5416e8015186a0ddc0ae851701461b8c37c82f105de4c441af80cb006a072c0aa86a70d6e07a4127803e8147143c00a8c3506ee027458a87070726065c800906101c2139425a84ff09fa0e9407b40479996005461a809d162a33948bd819d1ef214445c3879505b644ec37c819717ca03ac1af4015813a03f41c6804701460052023c04701f9005661a8015162a2e1c16d81b70cba012c0b882f101c212d49c68f9f04aa052a0b8cb8705b606dc32e86e10dca13447cf8ccb1e36052a051c0f9008f2f9405180471a1d028e56f8d0a802b30d44e58c35145a30d40518d0b002a2f92051c5e10b6d011e6838369036e027458a817113962e1a01fd2cf151e30d45d28ce509ca1344665861f013a2c5401d80e1096a41747ec803f02a232747b48065032e094407b9323008e143c197403f89ca41ec0cc403ba0c23b3c0a886e10cea13fa00ac1b71a0e343c1b488a509a2332c0d181b7151e229400a8f310a3e23b4051803f170e00ec80d813c802b06dc1b488a50932126c476803f02860dcc5c38b15093a0b7c3778f47002a25520d1c09b02660cf4966419da2f633946658f790f3a1c340ce8efb12a90676672917b19963de43ce870d0f2a1be48718b150726065c5f280eb1ff103de5f2815108c2060c61a836d06de2c5454780f71a160ac4687806580ca3fe207bc18306de11841b68d0f151e2c5461a8be502a22e948b78ff90df21c1c1c882ab04a2095c5d284d901ee1bd46b34199848a05ea075cbe50dc63b3c070815102f603ac4aa81a719ca139412240eb97ca1b8c7678fad0d4e032c7bb80350d26057409480ea832b2e545f7837d1a3d063e0c78c0909ce141c60b418f8126307a0c4d1dd16d505f601b854c818b0d4c2d880fb20de196c19182d308e24cb479080c482ef0f9c1f7932a82eb16f44c2417385b60dec336416d83c206f20b1c58d0185053621f845282230f5c061408f8c420df47e980151ee61934047831281db164400840d9890a0042061c4e50021018637086e31d461c1c81c864c808702b40c58084803f16442cd813c80332fd45f885bd17dd005630f837d1dd900460bb80d9002a0064021801f00222ffc26a84ef10ba015604e80888033004400c8043003e0d04277883f03e500660308042802300546e98011003e010c2778061104e07ca008c0430616007c02a81e1068a00442a780c309de087480a801903e5015600a8f770dc61c1c6e98043003e0154277806103da3bec43381f280ab010c00a8c65029a03b452c805481db215c021801f0a9e13bc0f940618a9e0274185801f032200443fc4043803e030c958911128ba007c88a80ed0086272404e8061231a0662021c01f09aa445400f80ed013a018416d816302ba2154061814d0a02002c371804323ae474402a400b86f61bbc38387951dc242e4088839122ae465c14880ad0a2a002a021d115003e03b404e806102c6065c37186f923b2295c1b7804301cd058e076911506f6030c00f83930e0e1c2437186f1013a018416d91d720d23b840f0820902c613540c4805482c7007c8ec8a57003a13bc133850081db44540ba81ed034e44ec288819d0a01030e00a8dd2816712ec0594015802a030c00f8657029a3a9c4ea850902e5030e00a80c3029a007ca2e919906de3152061c0c3002a0274572830b003e478407640c3802a2d74531945d002a02745728c07003e030c02a813b09ea17cc26d81ed056214043b285f11771030e00f91d90dc213bc37284db03da1d940ca8bb8802b00540b6809d02fa2a8a00ac18f02da00540a6801f034604ec2f985bf0d1601343ca87970f3a027437c86f10e1a284c061934303f247240b1836f12f1068e1be82df02da005430e801f00aa098c0ce8501013a13bc50981ed0ef2043c2dc83132612427a0cec4d5003d05b600a801f02da063c0ce813b00aa13bc0f685d90a760df416d861d1d8a043c37786731dce1b8c37c8d2b0f3a145c8eb90c11fce12c484f81e3051a170c120419d82da063c1be85f30d161e5c378801f09aa1404762819989de07b20c7c015003e34bc8a586b906de05348cc801e82db007c0c785f31e5600540c785f302da007c30e91e109de15243bc81ed167a1d942dc92d3213e3e040cb879513220dbc24e416d9e7e007a076c2630021009e2df861d004d0056076816d0be600540c7c589002103b604e816d0be616fc30e801f156a063426a850101da4a5c27380a881db1e543b0871301d9063615893a482fb007c32a902482db005400f809d23c22a8c0b682dd165505b600f91e1013a13bc0f68105167a093c09d805509e62a8c17786e11d461354273850116a230847bc401582da005402a8263013a0c2c30e801f09de07b40828ac723b20b6c3708ea30dca1354280890d09ce0c545fd856b1f8505b600a8055013a093c00f837b09de07b40b6919713421e543cb81a70dc61bc48ec817909b6065455a416d813a007c00a80550b1217cc329837b0c3a05342dc856b0bea0aac1c887070e121b8c37891d927922ad200ac61d003e04ec2f985bf02da0ac400a416d803e04ec2f9817d0ce61e74345816d173905f600f80c302da05d40f685d905b60c2c3b290b882eb13bc00f416d803e053432b864706d205b2061c01f013a)) (q (ReplayFast.packedGroup 6 0x139403f801109a209bc274804b241a08c42c88a590051020e159807700fe08dc0d481d9046202240418029047a49e43ae8799213e0dcc19e801f04ba10042838178811308dc03b81a90112024c0bc408980fe0a4c041823d0da20cf400a807d1452007a041c18d06ee18042ff407985be0df41ae4049867a3d1c001804a807744f400e403786ee08da00fc01f0a16027412e8195069a077401b819904ad00de04e80372162058c044834c806f007c285809d04ba06541a6826303ba47fc37090c1024d007e04e808f033a01e40d1801f006e07e40ca81630106187c858834d03ba00ec07084b509ca012410fc0110437165c00a41a3833a01e4858819502c60d340ee8377034602262748088833b058c0418195069a13a4025920d0339085e07d801503ca0444106c83100ed00de1a68165048603ec00a809d011e0794124829100ee044486180370339058e268834c803f0d340b180fb03f2139400f801082c700a400a8163069907e6122850b04a906560ca850b03ad07760e4850b0339072e47786db02ca142c0eb825d04ae07240ccc377033106961eb80108327088c4ed405d80ba12d20b8c2dd05b606ba0b6c1a50391059e0fe850703b9059615085d6827b09740f281dc8047120c008401d803a11b401180690292032e236801d00d2032c236801d00d20dbc15d82ad0017002c086c50703dd002e466815d05b6011c28380e7206a065c24e800a80d323340eb825d049a095c0e4825b04c6144477984ad02da01a2011c0230575024e283825c80470ab4236836f027a08fc011824d03920ddc47e857b0b8d008e2d9809300ee11b409e861f06de08fc011850701ce14741ad8377005200ec3188f7101c212d458c810d02a245049c381928293141c134413d803a03ae12d80cb8a0e09c2049c16506f20dbc065407781d605c4049807706f2089203bc0eb02e216d403b85e1027a08342688167029104f6049824100ee08bc09e861f03f2072c1bb864f0f3a137433141f9896e0aa4331813d00ee08bc0e58377012609040cccf81024f13a4025409382e203ac10b8127044a01dc4d9865f09ca00442c8809282e30964075850b054205c411285b30a0e41ac10d41718a0e086c2f084e5061903ae12c81f900ee08bc0b88225056204f40cc83910e121c2c38286f10cde3a8c8b98029058600541628011090a17ac04e85b9130a48f410f82db22123b8428780ea858b0b0c00a813d02e208940cc8077045e07e415883910e0a3a8c8b98029013a1c944c281e120f2072a161c171044a0964283821b057f165c061419980ee08bc09e8377039505c60b881f90396096410b8161002a01dc117813d0a0e086c268820d0c3e198c1bb82dd03ca00ec3368f6901c2065c0a884e50331024e1088028808f024c023401581260052091c0930245006604980188233024c08c407b812601ea15ec0932671012e049804a8123024c04842bb81261eda057c093015d0ae6049857c8273024c09c40d38126034a058c093016103d604980f4856f024c2bf42b381264d32156c0930ae50aa60498364854f024c96b42a581261562144c09305110a8e04983828543024c4d2429b812616ea14bc09326690a56049887a8527024c405429181261f3a147c0930fd10a36049889a8517024c45a42858126213a13ec093118109ee0498cd884f3024c5b8427381262f3a138c093198509be0498afe84db024c5d34269812630aa133c0931885098e0498b6684bb024c579425b8126324a12cc0931965095e0498c1284ab024c65a424d8126326a124c09313bd09160498a0a8487024c4ba42418126282211ec09315a508de0498ac28463024c558422f81263102112c0931a39087e0498b948437024c6794217812622c2106c09319ad082604985a2840b024c5a4420181262a720fec093150d07ee0498a5083f3024c54d41f781262a7a0fac09319ed07be0498b7c83db024c62241eb812634820ebc093197107560498bf483a7024c66e41d1812633ea0e7c0931735072e0498bee8393024c5e141bd8126291a0dcc09317e106be0498b3a835b024c41c41a981262ca20d1c0931385067604989b0832b024c5074175812629f20a5c093144104f60498d1e811f024c4c44083812627a203cc093133901de049807702e200fc2e2407781262fbc54d809d130a04f400a81e500ee023c2728f770dce1b4c5048cb309d23d5c5b98079009608f40fa82ab01ca0ff4041408f81261d1a03bc09300ee0dcc0ca833d0802171203bc09300ee06dc2e2407781261714049836902ba02744c28a9b027a00540f28bef05ba347c293865d093a3ddc37787950dc201dc7b382ab193206bc19e804b011e2e5209ec09317de02744c28171029606dc07d8d1d02ea2e540ca8d1f0c420da416e849d0dde1e5418891731dfa073c104813d0a1e16e42a18f3122ce4d9c27e41758126052c07d8d1d02e206dc1b48bef013a261468f88b1033a0dcc24e879522e605d20cec14b1b7205c20bac6d1027905c6049830482ab1634008414b8126171207ec093165205d403f40f7812615643a640eb841206e2065d38902c1028e19b8610808f013c40e88bd112e22147688834807f13940db865d102a0b1c8638f21036e0da4055865d0821005690b8015008e343c5f2801d007d011e6878ccb008e2f9430f8015186a) (ReplayFast.packedGroup 6 0x12d41d2870280933dc43188003094645844d3829d09fa13fc06a807508d63d2c81d901721e242847a683b1085a028c18e938a808b12d431880450929011e009800d00064efc0124013803e004c04e800300ee01247a3804b008e075c12d807f04c5011e7a3804b0db602740248003008e04cc048812500f6005403b853d001a02ac00985e10ace08540f2824102e21b9c37088310ea63d9c304819d07b20f54301815709621d64080810d012a021c08781c708a2081c6a140ab803e000c7a384f880f7003400193c10dee031427c40138db6059a006c08f00261b6c0b3807b002a023c04e80130db600a403b853f0006007c15680490b86011c006817d02d901ee00989d7288a01e60b0801e802701e404780ab01760a6c01480770a7e000c14681d103fa01540f7801301cd01e604780ab017601dc00190b105720ab4283805500f6072403c8262818f000c27c40bb813a022414d85d50156023c03b8029000602ec28784ff09fa01c452680550a7e000c28784fd0876169c3ae87990ec613fc53780c702e21d7c0698f2f057a0df439580d783de083c13c40d38006074c14484b91ba102ee04782ad053600a403b853f0c961e543b085a90472369400a808f005202d62c482b88157023c14d85d506a613b407b4093800603aa03fc85b039101be07180b4808b4674051403f8006096c87f8038807b26cc00f402d80060152015c60f0c1a160423d914c803707940fe400389aa1344015801509a6030c15c84d509a200ac2698003003600b404e8167002a00f403b810d007e079410a403fa12a1d5437591d90352091411b403d84c6072404e82df04ba04f4106402d802a0f4c0d2826303ae027412e84b501c2072403d837d0d2d00ae26b802b005a134c25a84d50006080c1f7801f06d20202016c4d3005600b405d87ac805b134c87b84d5009600ac268802d054a128c0228d9f0006381c0958dc926b205ec08c8507045d00b626a84d3044900ae26984d50006135c01684b30b624e6c07d93a7225218ec10181c1005601fc700900902f201ba016c4d5007e134c01680f309a242c4361803d005203b415c407f840607040158e011c060654362806f840607040158e06807f13541a7801e807b000c31785fb01ae3afc17d82ea805b135400f400d80ee08c40a581a9046e034c009400389aa135c049803d07d201dc025802d0c66003401f833d0006054c10d82a51c860adc368829b00fd00f601e804b005a027408d8003096a041c13f802d067a134404984d300de02aa0a9c15303b6092a08dc02d067a134c04993a709a201bc91e80ab853603da037c33d0baa046c03786d0807b00f4055402d805a05dc080801e82ef00b4055c09307de12d2016c09309ae02ac268801f25f612d40bb86330c22155c01640ab815603cc00f40ab8126134c26b809d020e4e9c07084d100ee003426b804b09a6024c04e86330156128c15290b10572141c13481fd0042039c3a882ff0dce08ec72986d308a2411a049c09d09aa134c049405b80ee052c11b823d052e06a4069805a8127007c04981012162068c7a6821d13e24c92055c25d0392093412b81a7254e075a001c33d0005024e05584d5096a0f4c2688093002a02a407381b583ca04fa049c4d5015612d41e98093002a079428381c9027f0b7410640ab89aa134400681668143097409e82ee80df01bc03a8d6f052901fe19e80290a7e02742ea80f701da089c01f807f04d60a4c100408f89d200fe0fc80ab007e023c64c833d218e3cc479080a1027d02ae01f8f3106d206dc24d84a10155055e13c817503a60a64139403f89ce0274047850f036a0cf400f8227218e0dcc790803f02a2055c0d4823120be08da0abc15720c21b840ea8c95035d06d604784e71932007a0abc17105e1023e273808f04520b0400f840102ae0e2a047c20905220b44169865d09ca14dc25381b5011e48b2114c29104520eac85882c10cba3e14047858308f21df2041c08302950a46273802909ca03b414842938a9a06e2148c2d3058e080404e807f0052089c0dc8077053614fc2a6425984b2366c9728d9d031a367c05f88b884b305e40b18d9f28123672122d0ed0531055e32e8157217a0cf464c8f850a420152117c25d01ca0922113c0e109ce139400f938d09d243da104c1b703f3139c00f402d87d222e405d810b07de43dc1f3921b03f200b4079815902f507e61f488b90136491427e910b003d06ee6e4812b1c0d047631483e909aa04740dd8641044e446a0ddc629023a08b486540fd899e030c1804033841203f401981f880371b6c00d4033803e01048588433045e00cc3178245078e3ab427481ba806708bc019821d086602748589007048b05841f84033a16205847a190b1045e160c23885d30065090e0a8850284830274024817105dd08be2198209034603f410d8225a74e007a0dfc51106f606fa111d0ff17d9086e1f484a2841313bc75641f98866128a0eec8f702aa23e20ecceef06f601820d1c02902aa005207ec4e91d59020e07e8082833b106c104401187ea00420ccc3f70021065620e8010831b10840084179884600420b1c41f0021049e2448010820b0fe400840c38b2e004201fc03f05c9027e04e810480070274001408f813e1c5a044c2bb0112072c03f40898576030c10d825d042a08dc2da81a901f6))) (q (q (ReplayFast.packedGroup 6 0x58403b808305ea1b9c3378015003a006c0e481b900320ac406c85ea803b00340018175040207dc058861f00c1006e16e823b00a6018c0f5401589ca059c156805302d9004e03d816c80233e8400590b103fd002e00f8011001644f4009801d06de13b40068003072a0a7c08180f105ee3fa406f4011802613940b3801309ca004404e82ba8023004400d8013002a079402980648017002c00d80130022000c276804b004a00b401381fd038605d2013c00b004a00b400d8011002a0274013821503ca014a016c4e50025002e006801b0026007c85884ed06de009401684e5057201dc2de8035006e002c37a91948017006c03b85bd00220ddc025800b001a000c747901f04be07146e78e0b025601bc6d04037880e10a40224035803600441bb800d0096000c0488385040604949698dc1034e048a016c01309ca00a405a8014804b0194009401b80da004e00982ad003e006c01680150026000c012827101ce027401a80a8804b009404e8507004e0722012c507013a00540618013003a095200dc1a3002a030c009801103c2006c1268255013a142409e8249287e032a00dc0150186004c00f850703ea0274012801b015100b600982ad0022004c1bb816c804f00441bb80150006096c12e813d0069009604e803a802700940e5802700260034058802500ee00dc01681a2806f009c009801503ae07540d28324805b003405888cd06e6004400183770392085c16c80c921161852013c00d013a004400a800309d2012c0168027035209bc044814b0c3e01dc159805b006245dc01482310b7218c410e858302121d12013c02703ae00b416e8025003e05740b2821703ed009e01682dd004a007c0ae8003004e096c0b2821702e9009e0168025003e13a4008804d009617840058015227a00d40f2828f006e05447fc86f9004d00de30f84ff008e143c3ca87970f3a1b8c39f870d1d9e4f3c2614035806e3da2016c025003e027432c8011002a000c0ea8273039208dc30f81a5227a06f40f286050e121cc43b1879707260e4432781970a1e14dc27e847f0876114c129903300ed009604e8035005a009201ad0b5002900b6016803500220ddc00a8003043e09ec153916f006f18140a88797008d00d61518014805b005400f84e900960094151808900220dbc1278003043e09ec145804d004e0ddc37c849d1ff2054483d40278c3e0ddc38387952686193432780ad03360a1c28a8084804b01d400a4011803e00942728015001a004401280c3227a099a012c00d047d004600682570292003412b8015013a08f427281a5001a09b40da81fa801700340088055006a00dc176801f0006009c005825700d20934131803f0059002e00882ad004e009400f803506de003401b80030a0e002c1344027803e00d4008803705da00741f9801f006a0044039803902520dbc00693890006009c10e8631238e46548a68f4d0dea3faa013c011006e007c006803506de08fc02a8029055a009c15c407ba0c20ddc1564073802200d401b82ed003e0074016c01100590096049801189d20044012800d000623341c282890406051a012c003006a13a4008807309ca03d400a84b507a600dc02a82dd004a01d606181ea80e7000c00f803509d200440e9827d001a07b40258055006e05741f9801501c23b3c37086e51e4e073c0b281eb0b1200a4037cf4d238d00460258035003e0054008800d02ba059415f82668023015400f8035006e057400a800302ca139400880c304f500461bb801080ab019400a801f006a05740b68165054500d600f8037002a000c01a81e500aa075413981ad00ca0414014806f09d201d4318807b022201f416c908b00e6028a03ec1e5041901ee02a81c880eb00341368003035e04e43c7406f80aa05b2032c4e502d9015602a806500db13941564065806e0b7400a803503ca01dc0b1883080ab00dc00a803503ca014c01a8055006e00540f2800d027e069412b4055806e00540f2800d00a6095c28384e504d1014e97f8076808f187c423864e806b003401b8015000602c40fd81bd02ea07dc02381fd09d2012c2728011809a187c0298199002200d4327864d0a1e145c14384ff02a245bc64e906103c6079c056806e809b2c448008064806b1e543ce86e30df21c347bb8ecf1fce4f549a181e3006a038c140818502d5011e16e82ed11fa1e543718507014100de01b809d0112052a01bc09d05761394001826f020a00a400a82bb09d2012c0d48237001a08f41bb800304de0fcc03b807d10b616e48ca8230804b50fc0f0820c8027003404e81a9006e08f2006c08f004a004c04e8003001a13b4025804d00ee020c0b8804701c212d41e983e9002a20c405781e5037a05d40fe8ed903ed0126001816f036613fc0248502809b003478a8013004a02740448077008f05c400182b9055a05b417885bd0dc2013475180d6801b007c0068046809b000c02681510a950126785851a808f03e4063400d801a0844009802d843e0ae2012d0b1005a0094001864100aa104400f4025802600b4001800d0b6e01b4012402d802600b41528003009201d40234049802600b4152800309fa04c4023c4ed00a900b619e800d0c62004c0018049005a13f4785852508fa01dc9dd87b8805b003419e80470c62000c03a802d09da0874887807b24ea13fa03dd46902b6) (ReplayFast.packedGroup 6 0x4b94013800b0946006c01881b10966018c01a808700bd00b602b802f005a00560498641002900b6012803f0006047c012803901da0274017802b004a000c0058b6f15fa25040168686807f00bc0058027006100f61a18220807300bc005802701da3302017c09d005600bc0898003007a009c01c893f11ee016c4a38511007d00e604e802b005e044c0128003007a00e401381dd02aa014c009803e805f00ac012803d0072009c039802f013e3b1c01ac01b000600940158077006a029c05580951d6605e473040ab804a00ac99382d50f59027e0158027004a02aa039c02b004a000c01c813700e61b14756805f013e058c700409f800600e40158025026e01cc362805f1d5a027c0b18dc2813f000c01580730d8a00e4012812b04b1017e6e2805f1c0501ce00180390056009409b801b010e05e40394087804a0632039cdc51cd6380c259805f8256367201ec02500be00f401c8027005202bc0d38073013e05545c44073804e00940398003010d00c601484a30062006a043c02900d6336a039c02500be021c0398155199902be012805f005605544ab409f825212dc082810f1b8a36cc03b841680bf009402f80390056256a02fc03d0072009c5c8805f0006047a02fc223005100f601e8057800601a201ec03d0056015a01ec05f007901ae093806a80bf00e402f406b8946006a02fc10f096e00ec01281050d3a371201cc025007100fe16d837b1de64424360868e807300e4013809f094600fc00d8023024e02bc5b282db00ca0dec00180bd243e324201fc09d094601ac00d40398056009c0128029013a02a401f80c5018e030c01c805e818f009401380c6818b009c0128029007e0314063c0c316e90316013809f017a009c0128029013a02a4016c62105b6038400184b5005a0314087812b00d205cc1bd81e10b0e1bb2062cdc50066063400d403f8006009c04f8b7b1296330401f810f00c6370205ec02b004a128c0d8801a817700a405ac2130b7e060201fc03f06f62dea058ce771cf21924731402f9e4200ba057c0310051006600c81f0801704ec005406780ce002a055c0190431029e00c9382814b08ac00540a1803204ba04fc0a70015025600c82ce8127432c00540918322002a047c01903bd022600c869e810f3c1400540838032036a040c779001501fe3b8800a80fb0064204407b8032068203cc019121501de00c930480eb18f400540738c56002a037c653001501b600c8c3080d300640c7406580323042031c0190709018600c8c3280bf0064611405b8032244a02cc0191221015e00c891a80ab006461f405380322452025c63f0015012600c8a4e808b00645a0403f803230a201ec019169500ee00c8c3c807318840ec4037801608cc07f403580322342017c0190389006e00584eb001613bc01b84b50016006c01c8e7509ce000c01b8d9f006a43dc02088b91d663fbc6ba80a5253a381c72d802f02d239f427f8465002629bc082805f1b91006e005801909ce00dc31480a7007618fc00d90f71d66051407e8e06807712d401bc00b006a00dc00184e709663af487b814f1ade4a7449d8931125e144473e403980061a7201bce7502c612cc7374035801613ac00584e7025200d401b81bb1b3e000c2598e6f276e026c29281630e8a39d201bc00b09aa002c00c812914de00dc01a8e0709ce13ac08590f7024a07cc0bd91e103220c040768056806f000c6d340358016139c00c812914c900c6093930a805b000c08b8744805300640058c2d0052194c09d8ce702aa33bc3148771013a4a4467a8b7f0152253c0018cc5021e1b544fb80e700623ccc544402b89de002a014c09d0052339c0618cf8805327840548cf9113e00a4130802b005a2a242b08cf503c203a2016c89f061d00ae00c8c2d113e0ac41878a88805333e4076801b19dd009e273800a804b13ac005401f868a002a00ec61d0c3e047a00cc00b06aa006200dc11d0015006600d8019003a435c02c800a803b002c00d84ef1d5a002c958801b09660064275814309de139c001801d013e0964090897b01ca03b40c9401d803a3acc00d401d801613bc27580190006006c95892e50966139c00e929905a6199200ec1b10b26007400f81050779007e49a8948803b368c6bf81691c1d006e00584eb09de0d041aa801b003a0ec425a8f21276d007600584eb09de0b449db84b48037002c27582648033002c1aa800b0cae0da41a084270016006425a84e7009100660058355001613ac27786571dbe22e200ac00b023a437a009c94912b6144408f4011823e2ddc2888b90801b002c275813b0945002e00f800b2162004a005d0b1001601e4006865f002200f4005401389d2002c00889b309ca0dbc2da853126ca1b0c70a8dc709660202008c09d001a004412b800d00220a140058079002200340f6823d03f6000c00582670a0e09a4272826d05ba01dc11d815f040a03b4014939f0742422c318821d0a860784015926522fa3af41214011803e004400590b1002a056436190db002a054400590b102c2020c00c801d00360384009401b896a060c92c801a803b00540b782768037000c922852509f9006600a84e9003205bc1b540199f8e060c259800b002242c400a815906690056008800b000613fc2818615088202f432290a31f8e05fa008c00b00224dc407081e12162)) (q (ReplayFast.packedGroup 5 0xdec01b893f197600c477d91570e0e00d45e4403786f600ac00180370f2a00c437191d911b500de1bd8621004a000c32691570b72143c27e8ebd005e160a01ac50f0df247d47fc4007804a000400d85bf000e170c5c940078016006c00085c302aa2e0a000c0010b86198a000c001004a0552000c5c3000201b400085bf0b86001a000c5c30b7e159c000800b005600d44ae81bf004e02d201ac00b00063352000c00105b6170c01b8ee1006a2f8201bc37b05b617242e5861d0ade00e437d86f91dca1bc4383906907263dfc01b40398c3a172c2e4800100a215bc01c802b007e0454a09803d04a2442201fc37b0b8600c48ab8be1007b143c8fa8f7280730b6c17781730f1e3bcc74a86e103160abc30480d10976025c0d380b8806f0dec16d86fb0dfe1be4772875f0f3a1c1c77780cd22ae0e4c0598390806b1bbc37886e30df21c2407740018b8616fc2dc8001000e01840408048800f002c02a400185b616fc2e5861d06f600d40278001000e022c46c878f0de207a438486b7039a0e4201ac5bf06f60b6c2e485cb0c3a00d42b58ee0806b19cc378879d0e12193c1c98043072100c616d87950f2e1e7437186f10e1a0bc49e79068801b00dc006402f845a0032016c0750019008e11a800c803f007c0bc81631d15007e743818d1d050076054808f1ed2039a00dc01f0019005610582870d8d002629d801503c6079c056801b03ca0dec16d8621003a014400488d90d8e1bbc2df85c30e5e0ad47a786d70dbe19a42a981550e521cec294850d0d12053200ec0ad002a062c16d8085011a448c35a85290f2a1e5c0d586e30de2173200dc18b05b618842348513232e1e543cb86e30eee1bc47779069025602dc35988f4802b14ec1bd82db0c423bcc8ab868f1dce111c89d81e303ca079c3ca820b030e02b43718eef1efe02dc36c8fce801b009c012800d0056000c00a809d02160244096400d800600ac016800b005e00940358025005a002c018801d005e00d4012802d0016003400d802300ca070c3c14035805a002c05e402f804a00b400580150baa02ec03f86410aa239e40c68163003600cc739401d805a002c08f801d19820094076401d803a002c0128030803b047c034800b003a009401781a7006a33542e192d3179900d609385bf0036028413a81351c1100be012811f001603b44a0402d804a00b400a809d09fe01c4096402d802a0274098812c802b000c0158125004a00bc00a802b005a12dc0138035005e002c09b909b017e21b4790929d003600c404380b0806b00bc0338025006a486c2b2802b007a3fea01ac02b004a00bc033802d096e1904025860b0ac2) (q (ReplayFast.packedGroup 4 0x453400480a300ba407c17e8083014a067c06e80788017000c04e802d00c6003400f80098082410a003c0030e8900160168003013a00146998414800b001c25a8003005600040318283004622e4017809901364c9c2ed800502820024748818d1d19002608f85270a22004c0088bed21fe00ea003c003005600040318ff50966008c02e802f0132026c99385db003e0016044807d003201ec0028e33062e043c0938511173100060008027011d0006000802700390006001809d000e01a40058001004e331400780a88003000c003811f004e027403480e716d23314054866b19764adc00080cf213e4b4c8c880150f3a1374004401d8006001c0348cc516d24adc04e80a9198200d401888a9197d001e0128007004e039c04e8029015200cc89c90611d9e05443708ea3008d001e0138247004e008497e80e700560094014861f006e0134155802500520bb407384ff02a2007464e93d50df61bfc378879d0c9a193c2dc8469000e062c2fb80c1279217945bd4037808a016485c84ff20ce1bba010c003253a143c17680370c3e193c3ca86e30042038425a802b004a22e201bc025005100d60158003004e495449e400f80de00d4012802b0b660294171800e806b00ac013800b000600d44798b690312069c98e8b2e806b009c015800b0006) (ReplayFast.packedGroup 2 0x6c00280010a4e00ac00180770a4a02740168008800b00940038005005a027400b800989fa0cc42214007800a000c000852722c1001601580010a4e000c002929d11720172002c02b000a001c005807b0006022404e802d0e820004141802321ee042c017800d0b06)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30486 : (runProg 6 (evenMask 217) (s30486,get4 s30486 0) p30486).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4477 := (m.poolC true [35, 42] [2] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4493 := (m.poolC true [35, 50] [2] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4653 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h68 h79 h84 h93 h102 h106 h108 h109 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u45 := (R u109 Z2295 109)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s30486 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4288,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z908,(R Z5046 u127 127),Z908,Z908⟩,⟨Z1790,(R Z5594 u117 117),Z1790,Z1790⟩,⟨(R u57 Z2941 57),(R Z7445 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z287,(R Z4607 u117 117),Z287,Z287⟩,⟨(R u7 Z1132 7),Z5292,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2038,(R Z5702 u117 117),Z2038,Z2038⟩,⟨Z3380,(R Z7767 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u106 Z484 106),(R Z4814 u93 93),(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R Z1336 u122 122),(R Z5389 u127 127),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z5855,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,Z3611⟩,⟨⟨(R Z703 u110 110),Z4946,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨Z1584,Z5494,Z1584,Z1584⟩,⟨(R Z2661 u116 116),Z7019,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4367 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z969 u67 67),Z5206,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u52 Z1824 52),(R Z5624 u127 127),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z3031 57),(R Z7589 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4683,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1171 71),(R Z5313 u93 93),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2076,(R (R Z5739 u102 102) u117 117),Z2076,Z2076⟩,Z3437⟩,⟨⟨(R (R Z540 u67 67) u79 79),Z4842,(R (R Z540 u67 67) u79 79),(R (R Z540 u67 67) u79 79)⟩,⟨Z1381,(R Z5412 u117 117),Z1381,Z1381⟩,⟨Z2432,(R Z5872 u127 127),Z2432,Z2432⟩,Z3649⟩,⟨⟨Z773,(R Z4966 u93 93),Z773,Z773⟩,⟨Z1639,(R Z5514 u93 93),Z1639,Z1639⟩,⟨(R u52 (R Z2690 u20 20) 52),Z7138,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩,(R Z3995 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4427 u102 102),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1046,(R Z5226 u93 93),Z1046,Z1046⟩,⟨(R u109 Z1908 109),(R Z5648 u117 117),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R u126 Z3201 126),(R Z7646 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4732 u127 127),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u84 Z1213 84),(R Z5337 u93 93),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R Z2213 u44 44),Z5799,(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3505⟩,⟨⟨(R u108 Z582 108),Z4873,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1427,Z5436,Z1427,Z1427⟩,⟨(R u57 Z2524 57),Z6902,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3722⟩,⟨⟨(R Z807 u79 79),Z4988,(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R u1 Z1666 1),(R (R Z5539 u93 93) u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2832,(R Z7248 u28 28),Z2832,Z2832⟩,(R Z4079 u102 102)⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4503,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨Z1103,Z5256,Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5679 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3319,(R Z7733 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z440,Z4787,Z440,Z440⟩,⟨(R u121 Z1265 121),Z5360,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 Z2277 108),(R Z5839 u117 117),(R u108 Z2277 108),(R u108 Z2277 108)⟩,Z3563⟩,⟨⟨Z654,Z4901,Z654,Z654⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5458 u102 102),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6962,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3803⟩,⟨⟨Z864,(R (R Z5011 u102 102) u127 127),Z864,Z864⟩,⟨(R Z1738 u42 42),(R (R Z5573 u93 93) u117 117),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2878,Z7334,Z2878,Z2878⟩,(R Z4211 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4307,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z917,(R Z5052 u117 117),Z917,Z917⟩,⟨Z1797,(R Z5599 u102 102),Z1797,Z1797⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7452 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4619 u127 127),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1141 7),(R Z5297 u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,(R Z5706 u127 127),Z2047,Z2047⟩,⟨Z3386,Z7775,Z3386,Z3386⟩⟩,⟨⟨Z493,(R Z4824 u93 93),Z493,Z493⟩,⟨(R Z1340 u122 122),Z5400,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5859 u117 117) u127 127),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,Z3616⟩,⟨⟨(R u7 Z713 7),Z4950,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1604 u79 79) u127 127),(R Z5498 u127 127),(R (R Z1604 u79 79) u127 127),(R (R Z1604 u79 79) u127 127)⟩,⟨(R u52 Z2667 52),Z7056,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4379 u93 93) u102 102),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1001 84),(R Z5211 u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1846 108),Z5635,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z3046 121),(R Z7594 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4703,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1177,Z5320,Z1177,Z1177⟩,⟨(R Z2080 u102 102),(R (R Z5743 u102 102) u117 117),(R Z2080 u102 102),(R Z2080 u102 102)⟩,Z3446⟩,⟨⟨Z546,Z4846,Z546,Z546⟩,⟨Z1388,(R Z5417 u127 127),Z1388,Z1388⟩,⟨(R u46 Z2458 46),Z6887,(R u46 Z2458 46),(R u46 Z2458 46)⟩,Z3663⟩,⟨⟨Z779,(R Z4972 u93 93),Z779,Z779⟩,⟨Z1646,(R (R Z5521 u93 93) u102 102),Z1646,Z1646⟩,⟨(R (R Z2741 u54 54) u61 61),Z7176,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,(R Z4035 u117 117)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4455 u117 117),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R Z5234 u93 93) u127 127),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1928,(R Z5656 u102 102),Z1928,Z1928⟩,⟨Z3231,Z7652,Z3231,Z3231⟩⟩,⟨⟨(R u1 Z389 1),Z4742,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5341 u102 102),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2222 108),Z5804,(R u108 Z2222 108),(R u108 Z2222 108)⟩,Z3522⟩,⟨⟨(R u108 Z588 108),Z4884,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1431 84),Z5441,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u121 Z2547 121),Z6916,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3756⟩,⟨⟨(R u1 Z814 1),Z4995,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5553 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2842,(R Z7252 u28 28),Z2842,Z2842⟩,Z4103⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4519 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1112,(R Z5262 u102 102),Z1112,Z1112⟩,⟨(R u7 Z1997 7),Z5690,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3326,(R Z7740 u28 28),Z3326,Z3326⟩⟩,⟨⟨Z461,Z4796,Z461,Z461⟩,⟨(R u121 Z1277 121),(R Z5366 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5843 u117 117),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,Z3569⟩,⟨⟨Z663,Z4924,Z663,Z663⟩,⟨(R u126 Z1542 126),Z5474,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u52 Z2619 52),Z6975,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3818⟩,⟨⟨(R Z887 u20 20),Z5027,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u106 Z1752 106),(R Z5578 u93 93),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u52 Z2897 52),(R Z7356 u28 28),(R u52 Z2897 52),(R u52 Z2897 52)⟩,Z4245⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4319,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),Z5193,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1813 u67 67),(R Z5605 u102 102),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R Z7491 u28 28),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨(R u7 Z309 7),Z4655,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1148 7),(R Z5302 u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2055,(R Z5722 u102 102),Z2055,Z2055⟩,⟨Z3413,Z7788,Z3413,Z3413⟩⟩,⟨⟨Z512,Z4831,Z512,Z512⟩,⟨(R Z1363 u28 28),(R Z5404 u117 117),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2407,(R Z5863 u117 117),Z2407,Z2407⟩,Z3632⟩,⟨⟨(R u7 Z720 7),Z4954,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5502 u127 127),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2672 52),(R Z7072 u28 28),(R u52 Z2672 52),(R u52 Z2672 52)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4403 u93 93),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 (R u68 Z1008 68) 84),Z5217,(R u84 (R u68 Z1008 68) 84),(R u84 (R u68 Z1008 68) 84)⟩,⟨(R u108 (R u68 Z1853 68) 108),(R Z5639 u117 117),(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨(R u121 Z3059 121),Z7613,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4716 u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1197,Z5325,Z1197,Z1197⟩,⟨(R u57 Z2099 57),(R (R Z5747 u102 102) u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3470⟩,⟨⟨(R (R (R Z571 u4 4) u28 28) u44 44),(R Z4852 u102 102),(R (R (R Z571 u4 4) u28 28) u44 44),(R (R (R Z571 u4 4) u28 28) u44 44)⟩,⟨Z1392,(R Z5424 u93 93),Z1392,Z1392⟩,⟨(R u108 Z2486 108),(R Z6891 u28 28),(R u108 Z2486 108),(R u108 Z2486 108)⟩,Z3674⟩,⟨⟨Z797,(R Z4977 u93 93),Z797,Z797⟩,⟨Z1653,(R Z5527 u93 93),Z1653,Z1653⟩,⟨(R u126 Z2809 126),Z7191,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4044⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4467 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1077,Z5245,Z1077,Z1077⟩,⟨(R u46 Z1942 46),(R Z5660 u102 102),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R Z3237 u61 61),Z7659,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u1 Z402 1),Z4748,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u84 Z1225 84),Z5349,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 (R u106 Z2269 106) 108),Z5809,(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,Z3530⟩,⟨⟨Z599,Z4889,Z599,Z599⟩,⟨(R u84 Z1435 84),Z5447,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u52 Z2564 52),Z6934,(R u52 Z2564 52),(R u52 Z2564 52)⟩,Z3778⟩,⟨⟨(R u65 Z845 65),Z4999,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1706 u105 105),(R (R Z5558 u93 93) u127 127),(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2857,Z7277,Z2857,Z2857⟩,Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4535 u102 102),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1121,(R Z5266 u102 102),Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z5694 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3337,(R Z7745 u28 28),Z3337,Z3337⟩⟩,⟨⟨Z472,Z4801,Z472,Z472⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z5370 u102 102),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2285 108),(R Z5847 u117 117),(R u108 Z2285 108),(R u108 Z2285 108)⟩,Z3575⟩,⟨⟨Z680,Z4931,Z680,Z680⟩,⟨(R Z1547 u93 93),Z5479,(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨Z2632,(R Z6994 u28 28),Z2632,Z2632⟩,Z3829⟩,⟨⟨Z895,(R Z5038 u117 117),Z895,Z895⟩,⟨(R Z1761 u102 102),(R Z5584 u93 93),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2924,(R Z7413 u28 28),Z2924,Z2924⟩,Z4255⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4347,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z948 84),Z5201,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1817 u67 67),Z5619,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u57 Z3021 57),(R Z7530 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4667,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1163 71),(R Z5306 u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2064,(R Z5735 u102 102),Z2064,Z2064⟩,Z3424⟩,⟨⟨Z519,Z4836,Z519,Z519⟩,⟨Z1368,(R Z5408 u117 117),Z1368,Z1368⟩,⟨(R Z2423 u45 45),(R Z5867 u127 127),(R Z2423 u45 45),(R Z2423 u45 45)⟩,Z3642⟩,⟨⟨Z759,Z4961,Z759,Z759⟩,⟨Z1633,(R Z5507 u127 127),Z1633,Z1633⟩,⟨(R u52 Z2680 52),(R Z7097 u28 28),(R u52 Z2680 52),(R u52 Z2680 52)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4416 u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,(R Z5221 u127 127),Z1023,Z1023⟩,⟨(R u108 (R u68 Z1862 68) 108),Z5644,(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7633 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),Z4724,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1207 u20 20),(R Z5331 u93 93),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2200,(R (R Z5752 u102 102) u127 127),Z2200,Z2200⟩,Z3498⟩,⟨⟨(R u68 Z577 68),(R Z4857 u102 102),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1423,(R Z5428 u93 93),Z1423,Z1423⟩,⟨Z2507,Z6895,Z2507,Z2507⟩,Z3692⟩,⟨⟨Z803,Z4982,Z803,Z803⟩,⟨Z1657,(R (R Z5531 u93 93) u127 127),Z1657,Z1657⟩,⟨Z2825,Z7220,Z2825,Z2825⟩,(R Z4065 u93 93)⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),Z4492,(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5252,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1984 7),Z5674,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u126 Z3304 126),(R Z7691 u28 28),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4773 u102 102),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1235,Z5356,Z1235,Z1235⟩,⟨(R u108 Z2273 108),Z5814,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3547⟩,⟨⟨(R u109 Z632 109),Z4896,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1443,Z5451,Z1443,Z1443⟩,⟨Z2593,Z6941,Z2593,Z2593⟩,Z3794⟩,⟨⟨(R u65 Z853 65),(R Z5006 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1731,(R Z5569 u93 93),Z1731,Z1731⟩,⟨(R Z2874 u117 117),Z7302,(R Z2874 u117 117),(R Z2874 u117 117)⟩,Z4195⟩⟩,⟨⟨⟨Z267,(R Z4547 u102 102),Z267,Z267⟩,⟨Z1126,(R Z5281 u117 117),Z1126,Z1126⟩,⟨(R u71 Z2021 71),(R Z5698 u117 117),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3373,(R Z7753 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u106 Z479 106),Z4808,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1319,Z5384,Z1319,Z1319⟩,⟨(R u108 Z2293 108),(R Z5851 u127 127),(R u108 Z2293 108),(R u108 Z2293 108)⟩,Z3591⟩,⟨⟨Z692,Z4940,Z692,Z692⟩,⟨Z1559,(R Z5490 u117 117),Z1559,Z1559⟩,⟨Z2656,Z7002,Z2656,Z2656⟩,Z3837⟩,⟨⟨(R u84 Z903 84),Z5042,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1773,Z5589,Z1773,Z1773⟩,⟨Z2928,Z7433,Z2928,Z2928⟩,Z4268⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4291,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z909,(R Z5047 u117 117),Z909,Z909⟩,⟨Z1791,Z5595,Z1791,Z1791⟩,⟨(R u57 Z2945 57),(R Z7446 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z294,Z4611,Z294,Z294⟩,⟨(R u7 Z1135 7),Z5293,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2041,(R Z5703 u117 117),Z2041,Z2041⟩,⟨Z3382,Z7769,Z3382,Z3382⟩⟩,⟨⟨(R u106 Z485 106),(R (R Z4815 u93 93) u102 102),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R Z1337 u122 122),Z5397,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R Z5856 u127 127),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,Z3613⟩,⟨⟨(R Z704 u110 110),Z4947,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R (R Z1600 u79 79) u93 93),(R Z5495 u117 117),(R (R Z1600 u79 79) u93 93),(R (R Z1600 u79 79) u93 93)⟩,⟨(R Z2662 u116 116),Z7021,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4371 u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z997 84),(R Z5208 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u52 Z1830 52),Z5632,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z3032 57),(R Z7590 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u79 79),Z4687,(R (R u71 (R Z333 u67 67) 71) u79 79),(R (R u71 (R Z333 u67 67) 71) u79 79)⟩,⟨(R u71 Z1172 71),Z5315,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2077 u102 102),(R Z5740 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,Z3441⟩,⟨⟨(R (R Z541 u67 67) u79 79),Z4843,(R (R Z541 u67 67) u79 79),(R (R Z541 u67 67) u79 79)⟩,⟨Z1384,(R Z5413 u117 117),Z1384,Z1384⟩,⟨(R u109 Z2438 109),Z6884,(R u109 Z2438 109),(R u109 Z2438 109)⟩,Z3651⟩,⟨⟨Z774,(R Z4967 u93 93),Z774,Z774⟩,⟨Z1640,(R Z5515 u93 93),Z1640,Z1640⟩,⟨(R u52 (R Z2691 u20 20) 52),Z7153,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩,Z3999⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4435,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1049,(R Z5228 u93 93),Z1049,Z1049⟩,⟨(R (R Z1920 u102 102) u117 117),Z5650,(R (R Z1920 u102 102) u117 117),(R (R Z1920 u102 102) u117 117)⟩,⟨(R u126 Z3203 126),(R Z7647 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u71 Z369 71),Z4735,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1215 84),(R Z5338 u93 93),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R Z2214 u44 44),Z5800,(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3506⟩,⟨⟨(R u68 Z583 68),Z4874,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u84 Z1428 84),Z5437,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u121 Z2535 121),Z6903,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3747⟩,⟨⟨(R Z808 u79 79),Z4989,(R Z808 u79 79),(R Z808 u79 79)⟩,⟨(R u1 Z1672 1),(R (R Z5540 u93 93) u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2836,(R Z7249 u28 28),Z2836,Z2836⟩,Z4095⟩⟩,⟨⟨⟨(R u68 (R Z189 u67 67) 68),Z4508,(R u68 (R Z189 u67 67) 68),(R u68 (R Z189 u67 67) 68)⟩,⟨Z1105,(R Z5257 u127 127),Z1105,Z1105⟩,⟨(R u7 Z1993 7),Z5687,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3320,(R Z7734 u28 28),Z3320,Z3320⟩⟩,⟨⟨Z443,(R Z4788 u102 102),Z443,Z443⟩,⟨(R u121 Z1270 121),Z5361,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2278 108),Z5840,(R u108 Z2278 108),(R u108 Z2278 108)⟩,Z3564⟩,⟨⟨(R u46 Z656 46),(R Z4903 u127 127),(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5459 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R Z2611 u122 122),Z6968,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3805⟩,⟨⟨Z873,Z5022,Z873,Z873⟩,⟨(R u106 Z1740 106),(R Z5574 u93 93),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u52 Z2884 52),Z7337,(R u52 Z2884 52),(R u52 Z2884 52)⟩,(R Z4212 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4308,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z935,Z5054,Z935,Z935⟩,⟨Z1799,(R Z5601 u102 102),Z1799,Z1799⟩,⟨(R u121 Z2955 121),Z7454,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u7 Z303 7),Z4649,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1143 7),Z5298,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2052,(R Z5707 u127 127),Z2052,Z2052⟩,⟨Z3388,Z7777,Z3388,Z3388⟩⟩,⟨⟨Z496,(R (R Z4825 u93 93) u127 127),Z496,Z496⟩,⟨Z1341,Z5401,Z1341,Z1341⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5860,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,Z3617⟩,⟨⟨(R u7 Z714 7),(R Z4951 u127 127),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1605 u79 79) u93 93) u127 127),(R Z5499 u117 117),(R (R (R Z1605 u79 79) u93 93) u127 127),(R (R (R Z1605 u79 79) u93 93) u127 127)⟩,⟨(R u52 Z2668 52),Z7059,(R u52 Z2668 52),(R u52 Z2668 52)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4387 u93 93),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 (R u68 Z1002 68) 84),Z5213,(R u84 (R u68 Z1002 68) 84),(R u84 (R u68 Z1002 68) 84)⟩,⟨(R u68 Z1848 68),Z5636,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u121 Z3047 121),(R Z7596 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4704,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1182,Z5321,Z1182,Z1182⟩,⟨Z2081,(R Z5744 u102 102),Z2081,Z2081⟩,Z3447⟩,⟨⟨Z547,Z4847,Z547,Z547⟩,⟨Z1389,(R Z5419 u93 93),Z1389,Z1389⟩,⟨Z2463,Z6888,Z2463,Z2463⟩,Z3666⟩,⟨⟨Z780,(R Z4973 u93 93),Z780,Z780⟩,⟨Z1649,(R Z5523 u93 93),Z1649,Z1649⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7178 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4039⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4459,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5235,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1931,(R Z5657 u102 102),Z1931,Z1931⟩,⟨(R (R Z3232 u61 61) u64 64),Z7653,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4744,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),Z5343,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2224 108),Z5805,(R u108 Z2224 108),(R u108 Z2224 108)⟩,Z3524⟩,⟨⟨(R u108 (R u68 Z590 68) 108),Z4886,(R u108 (R u68 Z590 68) 108),(R u108 (R u68 Z590 68) 108)⟩,⟨Z1432,(R Z5442 u127 127),Z1432,Z1432⟩,⟨(R u121 Z2548 121),Z6920,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3757⟩,⟨⟨(R u1 Z817 1),Z4996,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),(R Z5554 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2843,(R Z7254 u28 28),Z2843,Z2843⟩,(R Z4107 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4529 u102 102),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1114,(R Z5263 u102 102),Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5691,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3327,(R Z7741 u28 28),Z3327,Z3327⟩⟩,⟨⟨(R Z462 u42 42),Z4797,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R Z1282 u93 93),(R Z5367 u102 102),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R u106 Z2282 106) 108),Z5844,(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,Z3570⟩,⟨⟨(R u46 Z665 46),Z4925,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R u126 Z1544 126),Z5475,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u52 Z2620 52),Z6979,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3823⟩,⟨⟨(R u84 Z891 84),(R Z5028 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u106 Z1753 106),(R Z5579 u93 93),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7357 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4247⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4327 u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,Z5196,Z943,Z943⟩,⟨(R Z1814 u67 67),(R Z5606 u102 102),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z3018,(R Z7502 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z310 7),(R Z4659 u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1149 7),(R Z5303 u117 117),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2056,(R Z5723 u102 102),Z2056,Z2056⟩,⟨Z3415,Z7826,Z3415,Z3415⟩⟩,⟨⟨Z514,Z4832,Z514,Z514⟩,⟨(R Z1364 u28 28),Z5405,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2409,(R Z5864 u117 117),Z2409,Z2409⟩,Z3633⟩,⟨⟨(R u7 Z722 7),(R Z4955 u102 102),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5503 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2674 52),Z7073,(R u52 Z2674 52),(R u52 Z2674 52)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4411 u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 (R u68 Z1010 68) 84),(R Z5218 u117 117),(R u84 (R u68 Z1010 68) 84),(R u84 (R u68 Z1010 68) 84)⟩,⟨(R u108 Z1855 108),Z5640,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z3060 121),Z7615,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4719 u117 117) u127 127),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R Z1203 u20 20),(R Z5326 u127 127),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u108 (R u106 Z2177 106) 108),(R (R Z5748 u102 102) u117 117),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,Z3471⟩,⟨⟨(R (R (R Z572 u4 4) u28 28) u44 44),(R Z4853 u102 102),(R (R (R Z572 u4 4) u28 28) u44 44),(R (R (R Z572 u4 4) u28 28) u44 44)⟩,⟨Z1393,(R Z5425 u93 93),Z1393,Z1393⟩,⟨(R u108 Z2487 108),Z6892,(R u108 Z2487 108),(R u108 Z2487 108)⟩,Z3689⟩,⟨⟨Z798,(R (R Z4978 u93 93) u127 127),Z798,Z798⟩,⟨Z1654,(R (R Z5528 u93 93) u117 117),Z1654,Z1654⟩,⟨(R u126 Z2813 126),(R Z7192 u28 28),(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R Z4047 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4477,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1079,(R Z5246 u127 127),Z1079,Z1079⟩,⟨(R Z1947 u54 54),(R Z5661 u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u126 Z3301 126),Z7662,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4749,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u84 Z1226 84),Z5350,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u108 (R u106 Z2270 106) 108),(R Z5810 u127 127),(R u108 (R u106 Z2270 106) 108),(R u108 (R u106 Z2270 106) 108)⟩,Z3531⟩,⟨⟨Z620,Z4891,Z620,Z620⟩,⟨(R u84 Z1437 84),Z5448,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u52 Z2576 52),(R Z6936 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3780⟩,⟨⟨(R u65 Z847 65),Z5000,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1712,(R Z5566 u93 93),Z1712,Z1712⟩,⟨Z2858,Z7294,Z2858,Z2858⟩,Z4116⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4539 u102 102) u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1123,(R (R Z5267 u102 102) u127 127),Z1123,Z1123⟩,⟨(R u71 Z2016 71),Z5695,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3339,(R Z7747 u28 28),Z3339,Z3339⟩⟩,⟨⟨(R u106 Z473 106),Z4804,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5371 u102 102),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 Z2286 108),(R Z5848 u117 117),(R u108 Z2286 108),(R u108 Z2286 108)⟩,Z3578⟩,⟨⟨Z683,Z4932,Z683,Z683⟩,⟨Z1553,(R Z5480 u127 127),Z1553,Z1553⟩,⟨Z2639,(R Z6995 u28 28),Z2639,Z2639⟩,Z3830⟩,⟨⟨Z897,Z5039,Z897,Z897⟩,⟨Z1765,(R (R Z5585 u93 93) u127 127),Z1765,Z1765⟩,⟨(R Z2925 u116 116),Z7425,(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R Z4259 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4351,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z950 84),Z5202,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1818,(R Z5621 u117 117),Z1818,Z1818⟩,⟨(R u57 Z3022 57),(R Z7568 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4668,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1165 71),(R Z5308 u117 117),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2073,(R Z5736 u102 102),Z2073,Z2073⟩,Z3425⟩,⟨⟨Z522,(R Z4837 u127 127),Z522,Z522⟩,⟨Z1373,Z5409,Z1373,Z1373⟩,⟨(R Z2425 u45 45),(R Z5868 u127 127),(R Z2425 u45 45),(R Z2425 u45 45)⟩,Z3644⟩,⟨⟨Z764,Z4963,Z764,Z764⟩,⟨Z1634,(R Z5508 u127 127),Z1634,Z1634⟩,⟨(R u52 Z2683 52),(R Z7129 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩,Z3885⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4419 u93 93) u127 127),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1032,(R Z5222 u93 93),Z1032,Z1032⟩,⟨Z1871,Z5645,Z1871,Z1871⟩,⟨(R u108 Z3103 108),(R Z7643 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4727 u127 127),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨(R u84 Z1209 84),(R Z5333 u93 93),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2202,Z5796,Z2202,Z2202⟩,Z3500⟩,⟨⟨(R u108 Z579 108),(R (R Z4858 u102 102) u127 127),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1424,(R Z5429 u93 93),Z1424,Z1424⟩,⟨(R u57 Z2509 57),Z6896,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3696⟩,⟨⟨Z804,Z4984,Z804,Z804⟩,⟨Z1658,(R (R Z5535 u93 93) u102 102),Z1658,Z1658⟩,⟨Z2826,(R Z7228 u28 28),Z2826,Z2826⟩,(R Z4067 u93 93)⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4493,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5253,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1986 7),Z5675,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z3305 126),(R Z7692 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4775,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1239 57),Z5357,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2274 108),(R Z5815 u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3548⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4897 u127 127),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1461,Z5452,Z1461,Z1461⟩,⟨Z2596,Z6943,Z2596,Z2596⟩,Z3795⟩,⟨⟨(R u65 Z854 65),(R Z5007 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1734 u42 42),(R Z5570 u93 93),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7320,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,(R Z4199 u93 93)⟩⟩,⟨⟨⟨Z268,(R Z4548 u102 102),Z268,Z268⟩,⟨Z1127,Z5282,Z1127,Z1127⟩,⟨(R u71 Z2022 71),Z5699,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3375,(R Z7754 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z480,Z4811,Z480,Z480⟩,⟨Z1322,Z5385,Z1322,Z1322⟩,⟨(R u109 Z2336 109),(R Z5852 u127 127),(R u109 Z2336 109),(R u109 Z2336 109)⟩,Z3593⟩,⟨⟨(R Z700 u110 110),(R Z4941 u102 102),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1560,Z5491,Z1560,Z1560⟩,⟨Z2658,Z7003,Z2658,Z2658⟩,Z3854⟩,⟨⟨(R u84 Z904 84),(R Z5043 u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1782,Z5591,Z1782,Z1782⟩,⟨(R Z2929 u116 116),(R Z7434 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R Z4271 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4295,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,Z5048,Z910,Z910⟩,⟨Z1792,Z5596,Z1792,Z1792⟩,⟨(R u57 Z2946 57),(R Z7447 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z295 u102 102),Z4613,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1137 7),Z5295,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2042,(R (R Z5704 u117 117) u127 127),Z2042,Z2042⟩,⟨Z3384,Z7770,Z3384,Z3384⟩⟩,⟨⟨(R u106 Z486 106),(R Z4819 u93 93),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R Z1338 u122 122),Z5398,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),(R Z5857 u117 117),(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,Z3614⟩,⟨⟨(R u7 Z707 7),(R Z4948 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),Z5496,(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R Z2663 u116 116),Z7035,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4375 u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z998 84),Z5209,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1840 u4 4) u44 44),Z5633,(R (R Z1840 u4 4) u44 44),(R (R Z1840 u4 4) u44 44)⟩,⟨(R u57 Z3033 57),(R Z7591 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z334,Z4688,Z334,Z334⟩,⟨(R u71 Z1174 71),(R Z5316 u102 102),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2078 u102 102),(R Z5741 u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,Z3443⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4844,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1385,Z5415,Z1385,Z1385⟩,⟨(R (R Z2452 u79 79) u127 127),Z6885,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,Z3656⟩,⟨⟨Z775,(R (R Z4968 u93 93) u102 102),Z775,Z775⟩,⟨Z1641,(R Z5516 u93 93),Z1641,Z1641⟩,⟨Z2735,Z7158,Z2735,Z2735⟩,(R Z4007 u102 102)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4443,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1070 u93 93),(R (R Z5231 u93 93) u117 117),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z1925,(R Z5652 u127 127),Z1925,Z1925⟩,⟨(R u126 Z3208 126),(R Z7649 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z370 71),Z4739,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1217,(R (R Z5339 u93 93) u127 127),Z1217,Z1217⟩,⟨(R u108 Z2220 108),(R Z5801 u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,Z3517⟩,⟨⟨(R u108 Z585 108),(R Z4875 u127 127),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1429 84),Z5438,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u121 Z2541 121),Z6905,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3752⟩,⟨⟨(R Z809 u79 79),(R Z4990 u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R u65 Z1689 65),(R (R (R Z5541 u93 93) u102 102) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2839,(R Z7250 u28 28),Z2839,Z2839⟩,Z4096⟩⟩,⟨⟨⟨Z194,(R Z4511 u127 127),Z194,Z194⟩,⟨Z1107,(R Z5259 u102 102),Z1107,Z1107⟩,⟨(R u7 Z1995 7),Z5688,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3321,(R Z7735 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z452,Z4792,Z452,Z452⟩,⟨(R u121 Z1271 121),(R Z5362 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u106 Z2279 106) 108),Z5841,(R u108 (R u106 Z2279 106) 108),(R u108 (R u106 Z2279 106) 108)⟩,Z3566⟩,⟨⟨Z657,Z4922,Z657,Z657⟩,⟨(R u126 Z1539 126),(R Z5461 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R (R Z2612 u116 116) u122 122),(R Z6972 u28 28),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3806⟩,⟨⟨Z882,Z5023,Z882,Z882⟩,⟨Z1741,(R Z5575 u93 93),Z1741,Z1741⟩,⟨(R u52 Z2885 52),(R Z7343 u28 28),(R u52 Z2885 52),(R u52 Z2885 52)⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4311 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z938 u20 20),(R Z5055 u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1805,(R Z5602 u102 102),Z1805,Z1805⟩,⟨(R u121 Z2957 121),Z7455,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4651,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1145 7),Z5300,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2053,(R Z5719 u102 102),Z2053,Z2053⟩,⟨Z3390,Z7779,Z3390,Z3390⟩⟩,⟨⟨Z499,Z4826,Z499,Z499⟩,⟨Z1358,(R Z5402 u127 127),Z1358,Z1358⟩,⟨(R u46 (R (R Z2370 u42 42) u45 45) 46),(R Z5861 u127 127),(R u46 (R (R Z2370 u42 42) u45 45) 46),(R u46 (R (R Z2370 u42 42) u45 45) 46)⟩,Z3619⟩,⟨⟨(R u7 Z716 7),(R Z4952 u93 93),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z5500,Z1606,Z1606⟩,⟨(R u52 Z2669 52),Z7063,(R u52 Z2669 52),(R u52 Z2669 52)⟩,Z3868⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4396 u93 93),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u84 (R u68 Z1004 68) 84),Z5215,(R u84 (R u68 Z1004 68) 84),(R u84 (R u68 Z1004 68) 84)⟩,⟨(R u108 Z1849 108),(R Z5637 u127 127),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z3048 121),Z7598,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4707 u127 127),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1184,Z5322,Z1184,Z1184⟩,⟨(R Z2082 u102 102),(R Z5745 u102 102),(R Z2082 u102 102),(R Z2082 u102 102)⟩,Z3454⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4848 u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1390,(R (R Z5420 u93 93) u102 102),Z1390,Z1390⟩,⟨(R u46 Z2469 46),Z6889,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3670⟩,⟨⟨Z782,(R Z4974 u93 93),Z782,Z782⟩,⟨Z1651,(R Z5525 u93 93),Z1651,Z1651⟩,⟨(R (R Z2744 u54 54) u61 61),Z7189,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4041⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4463,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z5236 u102 102),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u46 Z1935 46),(R Z5658 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7654,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z396 1),Z4745,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1222,Z5345,Z1222,Z1222⟩,⟨Z2233,(R Z5806 u127 127),Z2233,Z2233⟩,Z3527⟩,⟨⟨(R u108 Z591 108),Z4887,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1433,(R Z5443 u102 102),Z1433,Z1433⟩,⟨(R Z2556 u117 117),Z6923,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3763⟩,⟨⟨(R u1 Z823 1),Z4997,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1701 65),(R Z5556 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2848,(R Z7256 u28 28),Z2848,Z2848⟩,Z4111⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4531 u102 102),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1118,(R (R Z5264 u102 102) u117 117),Z1118,Z1118⟩,⟨(R u71 Z2010 71),(R Z5692 u127 127),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3333,(R Z7742 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R Z465 u42 42),(R Z4799 u93 93),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨Z1288,(R Z5368 u102 102),Z1288,Z1288⟩,⟨(R u108 (R u106 Z2283 106) 108),Z5845,(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,Z3572⟩,⟨⟨(R Z673 u30 30),(R Z4926 u102 102),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R u126 Z1545 126),(R Z5477 u117 117),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u52 Z2623 52),Z6981,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3824⟩,⟨⟨(R u84 Z892 84),Z5036,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1754,(R (R Z5580 u93 93) u127 127),Z1754,Z1754⟩,⟨Z2912,Z7364,Z2912,Z2912⟩,Z4248⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4341,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z945 84),(R Z5197 u102 102),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1815 u67 67),(R (R Z5607 u102 102) u127 127),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z3019 57),(R Z7526 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z317 7),Z4663,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1158 71),Z5304,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2061,(R Z5732 u102 102),Z2061,Z2061⟩,⟨Z3417,Z7831,Z3417,Z3417⟩⟩,⟨⟨Z515,Z4833,Z515,Z515⟩,⟨(R Z1365 u28 28),Z5406,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2418,(R (R Z5865 u117 117) u127 127),Z2418,Z2418⟩,Z3635⟩,⟨⟨(R u7 Z723 7),Z4959,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5504 u117 117),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u52 Z2677 52),Z7077,(R u52 Z2677 52),(R u52 Z2677 52)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4413 u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 (R u68 Z1013 68) 84),Z5219,(R u84 (R u68 Z1013 68) 84),(R u84 (R u68 Z1013 68) 84)⟩,⟨(R u68 Z1857 68),Z5641,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R Z3069 u127 127),Z7626,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z362 71),Z4721,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1205 u20 20),(R Z5328 u93 93),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R Z5750 u102 102),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122),(R (R (R u106 (R Z2187 u105 105) 106) u110 110) u122 122)⟩,Z3472⟩,⟨⟨Z573,(R Z4854 u102 102),Z573,Z573⟩,⟨Z1421,(R Z5426 u93 93),Z1421,Z1421⟩,⟨(R u108 Z2498 108),Z6893,(R u108 Z2498 108),(R u108 Z2498 108)⟩,Z3690⟩,⟨⟨Z799,Z4979,Z799,Z799⟩,⟨Z1655,(R Z5529 u93 93),Z1655,Z1655⟩,⟨(R u126 Z2816 126),(R Z7205 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4059⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),Z4485,(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1082,(R Z5247 u102 102),Z1082,Z1082⟩,⟨Z1977,(R (R Z5662 u102 102) u127 127),Z1977,Z1977⟩,⟨(R u126 Z3302 126),(R Z7688 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4750 u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1227 84),(R Z5352 u102 102),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5811 u117 117),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,Z3545⟩,⟨⟨(R Z621 u45 45),Z4892,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R u84 Z1438 84),Z5449,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6937,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3783⟩,⟨⟨(R u65 Z849 65),(R Z5001 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1718,(R Z5567 u93 93),Z1718,Z1718⟩,⟨(R (R Z2872 u117 117) u127 127),Z7295,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4543 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1124,Z5279,Z1124,Z1124⟩,⟨(R u71 Z2018 71),Z5696,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3341,(R Z7749 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u106 Z476 106),Z4806,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z5372 u102 102) u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2287 108),(R (R Z5849 u117 117) u127 127),(R u108 Z2287 108),(R u108 Z2287 108)⟩,Z3579⟩,⟨⟨Z686,Z4935,Z686,Z686⟩,⟨Z1554,Z5488,Z1554,Z1554⟩,⟨Z2651,(R Z6996 u28 28),Z2651,Z2651⟩,Z3833⟩,⟨⟨(R u84 Z901 84),Z5040,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1767,(R (R Z5586 u93 93) u127 127),Z1767,Z1767⟩,⟨(R Z2926 u116 116),Z7427,(R Z2926 u116 116),(R Z2926 u116 116)⟩,Z4263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4361,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z952 84),Z5203,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1819,Z5622,Z1819,Z1819⟩,⟨(R u57 Z3029 57),(R Z7578 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4671 u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1167 71),Z5310,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2074,(R (R Z5737 u102 102) u127 127),Z2074,Z2074⟩,Z3427⟩,⟨⟨Z529,(R Z4838 u102 102),Z529,Z529⟩,⟨Z1378,Z5410,Z1378,Z1378⟩,⟨(R u109 Z2428 109),(R Z5869 u117 117),(R u109 Z2428 109),(R u109 Z2428 109)⟩,Z3645⟩,⟨⟨Z770,Z4964,Z770,Z770⟩,⟨Z1635,(R Z5509 u93 93),Z1635,Z1635⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z7130 u28 28),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩,Z3886⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4423,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1038,(R Z5223 u93 93),Z1038,Z1038⟩,⟨(R Z1893 u45 45),(R Z5646 u127 127),(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨(R u108 Z3107 108),(R Z7644 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R Z4729 u127 127),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1210,(R Z5334 u93 93),Z1210,Z1210⟩,⟨Z2207,Z5797,Z2207,Z2207⟩,Z3501⟩,⟨⟨(R u68 Z580 68),Z4869,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u84 Z1425 84),Z5431,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u57 Z2512 57),Z6898,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3716⟩,⟨⟨(R Z805 u79 79),Z4985,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1659,(R (R Z5536 u93 93) u102 102),Z1659,Z1659⟩,⟨Z2827,(R Z7238 u28 28),Z2827,Z2827⟩,Z4069⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4496,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5254 u117 117),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),Z5677,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3306 126),(R Z7694 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4778,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1242 57),Z5358,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2275 108),(R Z5816 u127 127),(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3550⟩,⟨⟨Z652,(R Z4898 u117 117),Z652,Z652⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5453 u127 127),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6959,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3799⟩,⟨⟨(R u65 Z856 65),(R Z5009 u102 102),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R (R Z5571 u93 93) u127 127),Z1735,Z1735⟩,⟨(R Z2876 u127 127),(R Z7322 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4203⟩⟩,⟨⟨⟨Z269,(R (R Z4551 u102 102) u127 127),Z269,Z269⟩,⟨Z1128,Z5283,Z1128,Z1128⟩,⟨(R u71 Z2023 71),Z5700,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3376,(R Z7760 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R u106 Z482 106),(R Z4812 u127 127),(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1325,Z5387,Z1325,Z1325⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R Z5853 u117 117),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,Z3594⟩,⟨⟨(R Z701 u110 110),Z4943,(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1566,Z5492,Z1566,Z1566⟩,⟨Z2659,Z7008,Z2659,Z2659⟩,Z3858⟩,⟨⟨(R u84 Z905 84),Z5044,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1787,Z5592,Z1787,Z1787⟩,⟨(R Z2930 u116 116),Z7437,(R Z2930 u116 116),(R Z2930 u116 116)⟩,Z4285⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4303,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z915,Z5049,Z915,Z915⟩,⟨Z1794,(R Z5597 u127 127),Z1794,Z1794⟩,⟨(R u57 Z2947 57),(R Z7448 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z296 u102 102),Z4615,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1139 7),Z5296,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z5705,Z2044,Z2044⟩,⟨Z3385,Z7771,Z3385,Z3385⟩⟩,⟨⟨Z487,(R Z4820 u93 93),Z487,Z487⟩,⟨(R Z1339 u122 122),(R Z5399 u117 117),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5858 u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,Z3615⟩,⟨⟨(R u7 Z710 7),Z4949,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R Z1603 u79 79) u93 93) u127 127),Z5497,(R (R (R Z1603 u79 79) u93 93) u127 127),(R (R (R Z1603 u79 79) u93 93) u127 127)⟩,⟨(R Z2664 u116 116),(R Z7043 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4376 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 (R u68 Z999 68) 84),Z5210,(R u84 (R u68 Z999 68) 84),(R u84 (R u68 Z999 68) 84)⟩,⟨Z1845,(R Z5634 u117 117),Z1845,Z1845⟩,⟨(R u57 Z3034 57),(R Z7592 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4691 u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1175 71),Z5318,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R Z2079 u102 102),(R (R Z5742 u102 102) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,Z3445⟩,⟨⟨(R (R Z545 u67 67) u79 79),(R Z4845 u117 117),(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨Z1387,(R Z5416 u127 127),Z1387,Z1387⟩,⟨Z2454,Z6886,Z2454,Z2454⟩,Z3661⟩,⟨⟨Z777,(R Z4970 u93 93),Z777,Z777⟩,⟨Z1642,(R Z5519 u93 93),Z1642,Z1642⟩,⟨(R (R Z2740 u54 54) u61 61),Z7175,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4023⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4451,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1072 u117 117),(R Z5233 u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u46 Z1926 46),(R Z5654 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R Z7651 u28 28),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z387,(R Z4740 u102 102),Z387,Z387⟩,⟨(R u84 Z1219 84),Z5340,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2221 108),Z5802,(R u108 Z2221 108),(R u108 Z2221 108)⟩,Z3519⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z4883,(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1430,Z5440,Z1430,Z1430⟩,⟨(R u121 Z2542 121),(R Z6907 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3754⟩,⟨⟨Z811,(R Z4991 u102 102),Z811,Z811⟩,⟨(R u65 Z1692 65),(R Z5552 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2840,(R Z7251 u28 28),Z2840,Z2840⟩,Z4099⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4512 u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1108,(R Z5261 u102 102),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R Z5689 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3323,(R Z7736 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z454,Z4793,Z454,Z454⟩,⟨(R u121 Z1276 121),(R Z5364 u102 102),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5842 u127 127),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,Z3568⟩,⟨⟨(R u46 Z659 46),(R Z4923 u93 93),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1541 126),(R Z5462 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2613,Z6973,Z2613,Z2613⟩,Z3809⟩,⟨⟨Z884,Z5026,Z884,Z884⟩,⟨(R u106 Z1746 106),(R (R Z5576 u93 93) u127 127),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2888,(R Z7353 u28 28),Z2888,Z2888⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4315 u93 93),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z940 u20 20),(R Z5056 u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1808,(R Z5603 u102 102),Z1808,Z1808⟩,⟨(R u121 Z2962 121),Z7469,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u7 Z308 7),Z4653,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1146 7),Z5301,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2054,(R Z5720 u102 102),Z2054,Z2054⟩,⟨Z3412,Z7781,Z3412,Z3412⟩⟩,⟨⟨Z503,Z4829,Z503,Z503⟩,⟨(R Z1362 u28 28),Z5403,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2401,(R Z5862 u127 127),Z2401,Z2401⟩,Z3620⟩,⟨⟨(R u7 Z719 7),Z4953,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1614,Z5501,Z1614,Z1614⟩,⟨(R u52 Z2671 52),Z7070,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4399 u93 93),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1007 84),Z5216,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u68 Z1851 68),Z5638,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u121 Z3058 121),Z7604,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4715 u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1196,Z5324,Z1196,Z1196⟩,⟨(R u57 Z2097 57),(R (R Z5746 u102 102) u127 127),(R u57 Z2097 57),(R u57 Z2097 57)⟩,Z3469⟩,⟨⟨(R (R (R Z570 u4 4) u28 28) u44 44),(R Z4850 u102 102),(R (R (R Z570 u4 4) u28 28) u44 44),(R (R (R Z570 u4 4) u28 28) u44 44)⟩,⟨Z1391,(R Z5422 u93 93),Z1391,Z1391⟩,⟨(R u108 Z2485 108),Z6890,(R u108 Z2485 108),(R u108 Z2485 108)⟩,Z3672⟩,⟨⟨Z796,(R Z4976 u93 93),Z796,Z796⟩,⟨Z1652,(R Z5526 u93 93),Z1652,Z1652⟩,⟨(R Z2745 u61 61),Z7190,(R Z2745 u61 61),(R Z2745 u61 61)⟩,Z4043⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4464,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,Z5241,Z1076,Z1076⟩,⟨Z1937,(R (R Z5659 u102 102) u117 117),Z1937,Z1937⟩,⟨(R (R Z3234 u61 61) u64 64),Z7657,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u1 Z398 1),Z4746,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,Z5346,Z1223,Z1223⟩,⟨(R Z2241 u105 105),(R Z5807 u117 117),(R Z2241 u105 105),(R Z2241 u105 105)⟩,Z3528⟩,⟨⟨(R u108 (R u68 Z592 68) 108),(R Z4888 u127 127),(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨(R u84 Z1434 84),Z5445,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2560,Z6927,Z2560,Z2560⟩,Z3776⟩,⟨⟨(R u65 Z843 65),(R Z4998 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1704 65),(R Z5557 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2850,Z7258,Z2850,Z2850⟩,Z4113⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4532 u102 102),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1119,(R Z5265 u102 102),Z1119,Z1119⟩,⟨(R u71 Z2012 71),Z5693,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3335,(R Z7743 u28 28),Z3335,Z3335⟩⟩,⟨⟨Z469,Z4800,Z469,Z469⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5369 u102 102) u117 117),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5846 u127 127),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,Z3574⟩,⟨⟨Z679,Z4930,Z679,Z679⟩,⟨(R u126 Z1546 126),Z5478,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2626,(R Z6993 u28 28),Z2626,Z2626⟩,Z3825⟩,⟨⟨(R u84 Z894 84),Z5037,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u106 Z1758 106),(R (R Z5582 u93 93) u117 117),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2920,(R Z7401 u28 28),Z2920,Z2920⟩,(R Z4251 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4343,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z947 84),Z5199,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1816 u67 67),Z5618,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨(R u57 Z3020 57),(R Z7528 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z318 71),Z4665,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1161 71),Z5305,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2062,(R Z5733 u102 102),Z2062,Z2062⟩,Z3422⟩,⟨⟨Z518,Z4835,Z518,Z518⟩,⟨(R Z1366 u28 28),(R Z5407 u127 127),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2420,Z5866,Z2420,Z2420⟩,Z3641⟩,⟨⟨Z758,Z4960,Z758,Z758⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5506,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u52 Z2678 52),Z7084,(R u52 Z2678 52),(R u52 Z2678 52)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4415 u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5220,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u108 (R u68 Z1859 68) 108),(R Z5642 u127 127),(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z3071,Z7631,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z363 71),Z4723,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1206,(R (R Z5329 u93 93) u102 102),Z1206,Z1206⟩,⟨Z2189,(R (R Z5751 u102 102) u127 127),Z2189,Z2189⟩,Z3491⟩,⟨⟨(R u68 Z574 68),(R Z4856 u102 102),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u84 Z1422 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2504 u110 110),Z6894,(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3691⟩,⟨⟨Z800,(R Z4980 u102 102),Z800,Z800⟩,⟨Z1656,(R Z5530 u93 93),Z1656,Z1656⟩,⟨(R (R Z2821 u102 102) u117 117),(R Z7217 u28 28),(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,Z4061⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),Z4488,(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1088,Z5251,Z1088,Z1088⟩,⟨(R u7 Z1981 7),Z5673,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u126 Z3303 126),(R Z7690 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4772,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1228,Z5354,Z1228,Z1228⟩,⟨(R u108 (R u106 Z2272 106) 108),(R Z5812 u117 117),(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,Z3546⟩,⟨⟨(R Z625 u45 45),(R Z4893 u127 127),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u84 Z1440 84),(R Z5450 u117 117),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2592,Z6939,Z2592,Z2592⟩,Z3789⟩,⟨⟨(R u65 Z851 65),(R Z5005 u102 102),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,(R (R Z5568 u93 93) u117 117),Z1724,Z1724⟩,⟨(R (R Z2873 u117 117) u127 127),Z7298,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4191⟩⟩,⟨⟨⟨Z247,(R Z4544 u102 102),Z247,Z247⟩,⟨Z1125,Z5280,Z1125,Z1125⟩,⟨(R u71 Z2019 71),(R Z5697 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3372,(R Z7751 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z478,Z4807,Z478,Z478⟩,⟨Z1316,Z5383,Z1316,Z1316⟩,⟨(R u108 Z2288 108),Z5850,(R u108 Z2288 108),(R u108 Z2288 108)⟩,Z3589⟩,⟨⟨Z689,(R Z4938 u93 93),Z689,Z689⟩,⟨Z1557,Z5489,Z1557,Z1557⟩,⟨Z2655,(R Z7000 u28 28),Z2655,Z2655⟩,Z3835⟩,⟨⟨(R u84 Z902 84),(R Z5041 u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1770,(R Z5587 u102 102),Z1770,Z1770⟩,⟨(R Z2927 u116 116),Z7431,(R Z2927 u116 116),(R Z2927 u116 116)⟩,Z4267⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4363,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z961,Z5205,Z961,Z961⟩,⟨(R u52 Z1821 52),Z5623,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u57 Z3030 57),(R Z7588 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4672 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1169 71),(R Z5312 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2075,(R Z5738 u102 102),Z2075,Z2075⟩,Z3433⟩,⟨⟨Z535,Z4840,Z535,Z535⟩,⟨Z1379,(R Z5411 u127 127),Z1379,Z1379⟩,⟨(R u109 Z2429 109),(R (R Z5871 u117 117) u127 127),(R u109 Z2429 109),(R u109 Z2429 109)⟩,Z3647⟩,⟨⟨Z771,(R Z4965 u127 127),Z771,Z771⟩,⟨Z1637,(R Z5512 u93 93),Z1637,Z1637⟩,⟨(R u52 (R Z2689 u20 20) 52),(R Z7132 u28 28),(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩,Z3983⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4424,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1044,(R (R Z5224 u93 93) u102 102),Z1044,Z1044⟩,⟨(R Z1897 u45 45),(R Z5647 u117 117),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7645 u28 28),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R Z4731 u127 127),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨Z1212,(R Z5335 u93 93),Z1212,Z1212⟩,⟨(R Z2212 u44 44),(R Z5798 u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3503⟩,⟨⟨(R u108 (R u68 Z581 68) 108),Z4870,(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1426,Z5434,Z1426,Z1426⟩,⟨(R u57 Z2518 57),Z6900,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3719⟩,⟨⟨(R Z806 u79 79),Z4986,(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R u1 Z1663 1),(R (R Z5537 u93 93) u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2830,Z7243,Z2830,Z2830⟩,Z4071⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4501,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5255,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),Z5678,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z3315 u127 127),(R Z7696 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R Z436 u105 105),Z4782,(R Z436 u105 105),(R Z436 u105 105)⟩,⟨(R u57 Z1248 57),(R Z5359 u117 117),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2276 108),Z5838,(R u108 Z2276 108),(R u108 Z2276 108)⟩,Z3551⟩,⟨⟨Z653,(R Z4899 u117 117),Z653,Z653⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5457 u102 102),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6961 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3801⟩,⟨⟨Z859,(R Z5010 u102 102),Z859,Z859⟩,⟨(R Z1736 u42 42),(R Z5572 u93 93),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7333 u28 28),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4209 u102 102)⟩⟩,⟨⟨⟨Z270,Z4595,Z270,Z270⟩,⟨Z1129,(R Z5284 u127 127),Z1129,Z1129⟩,⟨Z2030,(R Z5701 u127 127),Z2030,Z2030⟩,⟨Z3378,(R Z7762 u28 28),Z3378,Z3378⟩⟩,⟨⟨Z483,(R Z4813 u93 93),Z483,Z483⟩,⟨Z1331,Z5388,Z1331,Z1331⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),Z5854,(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,Z3596⟩,⟨⟨(R Z702 u110 110),Z4945,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1574,(R Z5493 u127 127),Z1574,Z1574⟩,⟨(R Z2660 u116 116),Z7017,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3859⟩,⟨⟨(R u84 Z906 84),Z5045,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1788,Z5593,Z1788,Z1788⟩,⟨(R u57 Z2939 57),Z7441,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4287⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30486 ok30486)
