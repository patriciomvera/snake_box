import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s12286 : Store4 := (node (node (node (node (node (lf 1204357) (lf 1728595) (lf 3539321) (lf 1204357)) (node (lf 102265185853586) (lf 16577781959) (lf 102266661453876) (lf 102265185853586)) (node (lf 1499191) (lf 1859763) (lf 131956831289446) (lf 1499191)) (node (lf 13624713411) (lf 3244321) (lf 972865486348124192) (lf 13624713411))) (node (node (lf 94567664820356) (lf 972895731106496662) (lf 102266795671606) (lf 94567664820356)) (node (lf 12953329809) (lf 1974473) (lf 117659958689846) (lf 12953329809)) (node (lf 1116998272919437464) (lf 7986667575) (lf 118756651761672) (lf 1116998272919437464)) (node (lf 127008023060679) (lf 3522869) (lf 127008023060679) (lf 127008023060679))) (node (node (lf 12013756563) (lf 192422991355990) (lf 139654620758136) (lf 12013756563)) (node (lf 1417261) (lf 8523751535) (lf 126456320278586) (lf 1417261)) (node (lf 864795044787683500) (lf 1941693) (lf 972891874627551240) (lf 864795044787683500)) (node (lf 119310502125765) (lf 3178833) (lf 119310502125765) (lf 119310502125765))) (node (node (lf 963870386017198226) (lf 15504007363) (lf 9150666008041444212760) (lf 963870386017198226)) (node (lf 3959873587) (lf 16175194321) (lf 117661166649416) (lf 3959873587)) (node (lf 140200551833759) (lf 2105593) (lf 972859992280072214) (lf 140200551833759)) (node (lf 129756332327052) (lf 3457387) (lf 129756332327052) (lf 129756332327052)))) (node (node (node (lf 1597587) (lf 1728707) (lf 3359103) (lf 1597587)) (node (lf 10805829783) (lf 16175128805) (lf 125356405981236) (lf 10805829783)) (node (lf 12819292311) (lf 2007269) (lf 139654083887216) (lf 12819292311)) (node (lf 14161600707) (lf 3227941) (lf 972885277557686310) (lf 14161600707))) (node (node (lf 1433759) (lf 66526426882121) (lf 125356808634426) (lf 1433759)) (node (lf 124256760709283) (lf 24294309986) (lf 136351656640566) (lf 124256760709283)) (node (lf 21072666674) (lf 17114783959) (lf 118753161674760) (lf 21072666674)) (node (lf 1035945575865442498) (lf 3440955) (lf 1035945575865442498) (lf 1035945575865442498))) (node (node (lf 83572884127876) (lf 17248690337) (lf 100065759117336) (lf 83572884127876)) (node (lf 129754989961386) (lf 140203907735783) (lf 9372062984415078187066) (lf 129754989961386)) (node (lf 69823350956087) (lf 1720444884563640414) (lf 81373256007700) (lf 69823350956087)) (node (lf 14564270277) (lf 3277151) (lf 14564270277) (lf 14564270277))) (node (node (lf 18143619768329) (lf 195719848542276) (lf 100067101294636) (lf 18143619768329)) (node (lf 12282388643) (lf 974947) (lf 136352864600136) (lf 12282388643)) (node (lf 9371810785588751483038) (lf 3318163) (lf 104465014292542) (lf 9371810785588751483038)) (node (lf 13893198023) (lf 3375473) (lf 13893198023) (lf 13893198023)))) (node (node (node (lf 13221601413) (lf 52232641372183) (lf 3473791) (lf 13221601413)) (node (lf 12819095703) (lf 1974503) (lf 139650057355316) (lf 12819095703)) (node (lf 1499289) (lf 8121147495) (lf 9150621013826612281444) (lf 1499289)) (node (lf 15369576645) (lf 3260711) (lf 7969876249829001691198) (lf 15369576645))) (node (node (lf 10805715085) (lf 14564384969) (lf 1753174) (lf 10805715085)) (node (lf 19730841639) (lf 16175177957) (lf 9150620988537844842550) (lf 19730841639)) (node (lf 855787295844221098) (lf 2039929) (lf 891817184522125320) (lf 855787295844221098)) (node (lf 40136939708425) (lf 3408193) (lf 40136939708425) (lf 40136939708425))) (node (node (lf 152835740336151) (lf 17181573280) (lf 109961363914776) (lf 152835740336151)) (node (lf 12819226795) (lf 140203773452463) (lf 126456722931776) (lf 12819226795)) (node (lf 140200686117051) (lf 1153061708850118846) (lf 882786900220870676) (lf 140200686117051)) (node (lf 1663171) (lf 3424613) (lf 1663171) (lf 1663171))) (node (node (lf 10330573015638421454868) (lf 1892455) (lf 125355869110316) (lf 10330573015638421454868)) (node (lf 1482805) (lf 1666396739890462770) (lf 126458199326806) (lf 1482805)) (node (lf 175926223028272) (lf 3178761) (lf 7674701299961603538964) (lf 175926223028272)) (node (lf 22549241928) (lf 3391859) (lf 22549241928) (lf 22549241928)))) (node (node (node (lf 145140366901257) (lf 135804250415303) (lf 102266661453876) (lf 145140366901257)) (node (lf 10805829785) (lf 1974501) (lf 7896071254737473241142) (lf 10805829785)) (node (lf 2039989) (lf 8523800663) (lf 9372063014101892137072) (lf 2039989)) (node (lf 1630279) (lf 3244337) (lf 7674737355146901635140) (lf 1630279))) (node (node (lf 12013707411) (lf 1117012018962432152) (lf 2031736) (lf 12013707411)) (node (lf 102815948431523) (lf 15906676909) (lf 9150449853951027707962) (lf 102815948431523)) (node (lf 12685107381) (lf 25233924184) (lf 936856480001851400) (lf 12685107381)) (node (lf 48933703852101) (lf 3547567) (lf 48933703852101) (lf 48933703852101))) (node (node (lf 100615985504407) (lf 827491) (lf 131951596797976) (lf 100615985504407)) (node (lf 167133284016172) (lf 1144046262788145326) (lf 9150548936441364922432) (lf 167133284016172)) (node (lf 140200551866551) (lf 17249067249) (lf 972858892768444436) (lf 140200551866551)) (node (lf 14027366541) (lf 3457383) (lf 14027366541) (lf 14027366541))) (node (node (lf 14563942553) (lf 16040911075) (lf 139649520484396) (lf 14563942553)) (node (lf 12685058227) (lf 2023651) (lf 126459138850916) (lf 12685058227)) (node (lf 12953575585) (lf 3162391) (lf 972859988789985302) (lf 12953575585)) (node (lf 1712329) (lf 3408249) (lf 1712329) (lf 1712329))))) (node (node (node (node (lf 1335429) (lf 1761491) (lf 3187075) (lf 1335429)) (node (lf 270357) (lf 131407143526599) (lf 105565196386356) (lf 270357)) (node (lf 34638307581975) (lf 1728691) (lf 136354877866086) (lf 34638307581975)) (node (lf 14161584323) (lf 3277089) (lf 855771894291759136) (lf 14161584323))) (node (node (lf 1302673) (lf 1108004270019068054) (lf 1490998) (lf 1302673)) (node (lf 864779649745617040) (lf 2040009) (lf 125356540198966) (lf 864779649745617040)) (node (lf 172627486793778) (lf 17114800375) (lf 855765297221763080) (lf 172627486793778)) (node (lf 127008023044291) (lf 3359031) (lf 127008023044291) (lf 127008023044291))) (node (node (lf 14161240211) (lf 192422991355990) (lf 94568200896536) (lf 14161240211)) (node (lf 20133052461) (lf 69826572574823) (lf 131953878499386) (lf 20133052461)) (node (lf 1564735) (lf 140753864851644) (lf 675621317361451028) (lf 1564735)) (node (lf 13490512069) (lf 3244369) (lf 13490512069) (lf 13490512069))) (node (node (lf 963870386419859607) (lf 15504007331) (lf 9372062965723380514840) (lf 963870386419859607)) (node (lf 12550840499) (lf 16175177937) (lf 125357748158536) (lf 12550840499)) (node (lf 7084410014100092207262) (lf 2105585) (lf 107762475434052) (lf 7084410014100092207262)) (node (lf 14027448523) (lf 3539307) (lf 14027448523) (lf 14027448523)))) (node (node (node (lf 1597603) (lf 1728659) (lf 3383707) (lf 1597603)) (node (lf 12819112095) (lf 16711999717) (lf 126455917625396) (lf 12819112095)) (node (lf 1107989974220161174) (lf 2007221) (lf 139654620758136) (lf 1107989974220161174)) (node (lf 15235342531) (lf 3162407) (lf 972886377069330470) (lf 15235342531))) (node (node (lf 1695903) (lf 48934106505241) (lf 131953878499386) (lf 1695903)) (node (lf 55528894341157) (lf 2965614) (lf 139650191573046) (lf 55528894341157)) (node (lf 105016045559963) (lf 17114783927) (lf 118753161691144) (lf 105016045559963)) (node (lf 1646665) (lf 3473723) (lf 1646665) (lf 1646665))) (node (node (lf 98966248267922) (lf 17181638864) (lf 102264782405656) (lf 98966248267922)) (node (lf 129753983303820) (lf 140203907735759) (lf 109964048269376) (lf 129753983303820)) (node (lf 69823216705591) (lf 1720444884563640382) (lf 93468421619732) (lf 69823216705591)) (node (lf 14564335817) (lf 3318163) (lf 14564335817) (lf 14564335817))) (node (node (lf 48930482233367) (lf 195719848542244) (lf 102266124582956) (lf 48930482233367)) (node (lf 12282388627) (lf 974899) (lf 139651399532616) (lf 12282388627)) (node (lf 9371810785588483047582) (lf 3449251) (lf 972881982512627774) (lf 9371810785588483047582)) (node (lf 16040714443) (lf 3408241) (lf 16040714443) (lf 16040714443)))) (node (node (node (lf 13221666949) (lf 103367511405016791359471638) (lf 3539327) (lf 13221666949)) (node (lf 1318945) (lf 2040039) (lf 102266795671606) (lf 1318945)) (node (lf 16711606425) (lf 8121147479) (lf 9150666049822886068324) (lf 16711606425)) (node (lf 13490495621) (lf 3309863) (lf 7674737351848366751806) (lf 13490495621))) (node (node (lf 14027071633) (lf 14564384921) (lf 1867876) (lf 14027071633)) (node (lf 161635054829607) (lf 1974509) (lf 9150666024534118629430) (lf 161635054829607)) (node (lf 855787295844221082) (lf 206716307161176) (lf 936853181466918920) (lf 855787295844221082)) (node (lf 48933703852103) (lf 3440961) (lf 48933703852103) (lf 48933703852103))) (node (node (lf 152837887819799) (lf 140751985574048) (lf 117657945423896) (lf 152837887819799)) (node (lf 16040452267) (lf 1144046262788341966) (lf 131954281152576) (lf 16040452267)) (node (lf 140200686117047) (lf 140754603131070) (lf 891794099475628052) (lf 140200686117047)) (node (lf 14027415749) (lf 3457381) (lf 14027415749) (lf 14027415749))) (node (node (lf 10805780631) (lf 61029808136231) (lf 126455380754476) (lf 10805780631)) (node (lf 169328347856932) (lf 2023669) (lf 131955757547606) (lf 169328347856932)) (node (lf 175926223028256) (lf 3227913) (lf 7969876226739257507860) (lf 175926223028256)) (node (lf 184725470322760) (lf 3424627) (lf 184725470322760) (lf 184725470322760)))) (node (node (node (lf 17717329929) (lf 119311441649815) (lf 105565196386356) (lf 17717329929)) (node (lf 12953329823) (lf 2040037) (lf 9150449851752004452406) (lf 12953329823)) (node (lf 1581209) (lf 8523800631) (lf 134700107661332) (lf 1581209)) (node (lf 56630687899719) (lf 3309873) (lf 7969885260326791331908) (lf 56630687899719))) (node (node (lf 14161191059) (lf 1720522) (lf 2080894) (lf 14161191059)) (node (lf 95669055742114) (lf 1941677) (lf 109963645616186) (lf 95669055742114)) (node (lf 12685107373) (lf 2105581) (lf 972885277557686280) (lf 12685107373)) (node (lf 44535120437257) (lf 3162439) (lf 44535120437257) (lf 44535120437257))) (node (node (lf 118209782161559) (lf 843875) (lf 136349643374616) (lf 118209782161559)) (node (lf 167133284139057) (lf 62129856716849) (lf 9150620994035402981440) (lf 167133284139057)) (node (lf 140200551866543) (lf 2105599) (lf 81373256466452) (lf 140200551866543)) (node (lf 129756332376260) (lf 3359083) (lf 129756332376260) (lf 129756332376260))) (node (node (lf 972865490711134356) (lf 15504007367) (lf 7084369478396991160372) (lf 972865490711134356)) (node (lf 12148170901) (lf 2023635) (lf 131956697071716) (lf 12148170901)) (node (lf 12953559201) (lf 3277079) (lf 972859988790001686) (lf 12953559201)) (node (lf 1974481) (lf 3424633) (lf 1974481) (lf 1974481))))) (node (node (node (node (lf 1597573) (lf 14430134467) (lf 3219847) (lf 1597573)) (node (lf 19059179540) (lf 135805726941383) (lf 109963242962996) (lf 19059179540)) (node (lf 11437512784544503578646) (lf 1108019663920054450) (lf 139653412798566) (lf 11437512784544503578646)) (node (lf 15235326147) (lf 3178789) (lf 7674701306558673305632) (lf 15235326147))) (node (node (lf 1433745) (lf 1108003719927611542) (lf 125356540198966) (lf 1433745)) (node (lf 12013887651) (lf 1117024664420122824) (lf 126456051843126) (lf 12013887651)) (node (lf 172627486793778) (lf 16712130775) (lf 972858889278226440) (lf 172627486793778)) (node (lf 963883583378350274) (lf 3359035) (lf 963883583378350274) (lf 963883583378350274))) (node (node (lf 1220629) (lf 17248755921) (lf 6715425574329711493144) (lf 1220629)) (node (lf 20133027876) (lf 8523735143) (lf 139650460008506) (lf 20133027876)) (node (lf 35738356244535) (lf 2089087) (lf 84672328597524) (lf 35738356244535)) (node (lf 14027399367) (lf 3359063) (lf 14027399367) (lf 14027399367))) (node (node (lf 963870386419851410) (lf 1035953273856082082) (lf 6715425585324827770924) (lf 963870386419851410)) (node (lf 12148170915) (lf 17248952529) (lf 126457259802696) (lf 12148170915)) (node (lf 9371810785588751548590) (lf 17248952513) (lf 108861987061830) (lf 9371810785588751548590)) (node (lf 14027448519) (lf 3260783) (lf 14027448519) (lf 14027448519)))) (node (node (node (lf 106663500726404) (lf 1761367) (lf 3408255) (lf 106663500726404)) (node (lf 10671579287) (lf 15504023753) (lf 131953475846196) (lf 10671579287)) (node (lf 1499317) (lf 2023543) (lf 9150621006130030886998) (lf 1499317)) (node (lf 1613893) (lf 3211559) (lf 7305793463174249873470) (lf 1613893))) (node (node (lf 1695919) (lf 66526426882073) (lf 1572928) (lf 1695919)) (node (lf 160532187676709) (lf 2965602) (lf 8855401025763917086774) (lf 160532187676709)) (node (lf 105015911276699) (lf 16577781975) (lf 118753161773064) (lf 105015911276699)) (node (lf 44535120453701) (lf 3522875) (lf 44535120453701) (lf 44535120453701))) (node (node (lf 98966248267908) (lf 14497218720) (lf 105563317338136) (lf 98966248267908)) (node (lf 1062952877763674252) (lf 140203907735727) (lf 117660629778496) (lf 1062952877763674252)) (node (lf 106115691405487) (lf 140204310388927) (lf 81373256089620) (lf 106115691405487)) (node (lf 972891882211819716) (lf 3375461) (lf 972891882211819716) (lf 972891882211819716))) (node (node (lf 48929945346057) (lf 15369789637) (lf 109962706092076) (lf 48929945346057)) (node (lf 12550824099) (lf 811059) (lf 9372062992111659581512) (lf 12550824099)) (node (lf 1581121) (lf 3482023) (lf 1071961174314958910) (lf 1581121)) (node (lf 16040714439) (lf 3457393) (lf 16040714439) (lf 16040714439)))) (node (node (node (lf 107762072780933) (lf 119311441748167) (lf 1245208) (lf 107762072780933)) (node (lf 4362346521) (lf 1892553) (lf 9150422830154240180278) (lf 4362346521)) (node (lf 1581237) (lf 8121147447) (lf 9150666050922397696102) (lf 1581237)) (node (lf 15369543813) (lf 3391789) (lf 7969885257028256448574) (lf 15369543813))) (node (node (lf 10134659219) (lf 14564270233) (lf 1884262) (lf 10134659219)) (node (lf 161635054829607) (lf 16175177901) (lf 9372062982216054931510) (lf 161635054829607)) (node (lf 846779546229620890) (lf 25233924214) (lf 972881979022753800) (lf 846779546229620890)) (node (lf 44535120453641) (lf 3473729) (lf 44535120453641) (lf 44535120453641))) (node (node (lf 152837888065559) (lf 1859683) (lf 125354526933016) (lf 152837888065559)) (node (lf 16040583343) (lf 1144046262788341934) (lf 136352327729216) (lf 16040583343)) (node (lf 140200686117039) (lf 140754603065534) (lf 111060607664148) (lf 140200686117039)) (node (lf 15906513099) (lf 3539301) (lf 15906513099) (lf 15906513099))) (node (node (lf 14563877015) (lf 13208400242012121219142) (lf 131952938975276) (lf 14563877015)) (node (lf 169328347856916) (lf 2007251) (lf 136353804124246) (lf 169328347856916)) (node (lf 1441187619047604256) (lf 3260681) (lf 7969885233938512265236) (lf 1441187619047604256)) (node (lf 1712335) (lf 3252619) (lf 1712335) (lf 1712335)))) (node (node (node (lf 11611021453) (lf 118211661586583) (lf 1474612) (lf 11611021453)) (node (lf 10805780625) (lf 1876169) (lf 109963377180726) (lf 10805780625)) (node (lf 2040001) (lf 7986798679) (lf 81373255860232) (lf 2040001)) (node (lf 179226167279687) (lf 3391797) (lf 7969930296323065118788) (lf 179226167279687))) (node (node (lf 10403111059) (lf 1720474) (lf 131956697071716) (lf 10403111059)) (node (lf 102266125508770) (lf 1957999) (lf 117660227125306) (lf 102266125508770)) (node (lf 12953559213) (lf 2105533) (lf 936857579513495560) (lf 12953559213)) (node (lf 48933166948361) (lf 3260743) (lf 48933166948361) (lf 48933166948361))) (node (node (lf 819742003801809042) (lf 15369789635) (lf 139648178307096) (lf 819742003801809042)) (node (lf 3691421747) (lf 202317723713616) (lf 9150666030031676768320) (lf 3691421747)) (node (lf 140200551866527) (lf 17249067201) (lf 1071938084570775572) (lf 140200551866527)) (node (lf 114362766885004) (lf 3391851) (lf 114362766885004) (lf 114362766885004))) (node (node (lf 12550660251) (lf 16577847527) (lf 100067638165556) (lf 12550660251)) (node (lf 12685058197) (lf 2023603) (lf 136354743648356) (lf 12685058197)) (node (lf 1153027620231151776) (lf 3424537) (lf 972859988790083606) (lf 1153027620231151776)) (node (lf 1712273) (lf 3449251) (lf 1712273) (lf 1712273))))) (node (node (node (node (lf 1335443) (lf 14430134419) (lf 3416479) (lf 1335443)) (node (lf 10805829787) (lf 1108016365720846534) (lf 117659824472116) (lf 10805829787)) (node (lf 12282388631) (lf 2040053) (lf 136355548954736) (lf 12282388631)) (node (lf 13624729795) (lf 3195173) (lf 8781505950983259668512) (lf 13624729795))) (node (node (lf 1695889) (lf 1777753) (lf 105565599039546) (lf 1695889)) (node (lf 15235113123) (lf 24294309986) (lf 131953610063926) (lf 15235113123)) (node (lf 21072691259) (lf 17114783975) (lf 82466593488904) (lf 21072691259)) (node (lf 1035941177416278210) (lf 3391803) (lf 1035941177416278210) (lf 1035941177416278210))) (node (node (lf 3556974613) (lf 14564335777) (lf 98966247473176) (lf 3556974613)) (node (lf 103365704237196) (lf 1648386740367253606) (lf 9150620990736868098106) (lf 103365704237196)) (node (lf 69823350956091) (lf 69826438225983) (lf 720657313635237908) (lf 69823350956091)) (node (lf 14564270279) (lf 3162463) (lf 14564270279) (lf 14564270279))) (node (node (lf 1253401) (lf 1876069) (lf 98967589650476) (lf 1253401)) (node (lf 12148170899) (lf 1153054011731837136) (lf 131954818023496) (lf 12148170899)) (node (lf 9371810785588751548574) (lf 2105537) (lf 972865489838211104) (lf 9371810785588751548574)) (node (lf 16040730831) (lf 3285391) (lf 16040730831) (lf 16040730831)))) (node (node (node (lf 10000375941) (lf 52232775721031) (lf 3441023) (lf 10000375941)) (node (lf 12819095707) (lf 1892581) (lf 136351522422836) (lf 12819095707)) (node (lf 1581239) (lf 8523817079) (lf 9371981935014948159574) (lf 1581239)) (node (lf 13490495683) (lf 3227943) (lf 7674728344649111994430) (lf 13490495683))) (node (node (lf 113261375897744) (lf 66526426767385) (lf 131954281152576) (lf 113261375897744)) (node (lf 19730448423) (lf 24294309986) (lf 9150611981338590085174) (lf 19730448423)) (node (lf 105015911211163) (lf 16577650871) (lf 882809985133166600) (lf 105015911211163)) (node (lf 48933166964805) (lf 3375425) (lf 48933166964805) (lf 48933166964805))) (node (node (lf 47832447000599) (lf 17181638816) (lf 9150449835259330035736) (lf 47832447000599)) (node (lf 129754989961356) (lf 140203773452495) (lf 125357211287616) (lf 129754989961356)) (node (lf 106115691405471) (lf 140754603131118) (lf 855765302456598548) (lf 106115691405471)) (node (lf 1695947) (lf 3391845) (lf 1695947) (lf 1695947))) (node (node (lf 48930482233353) (lf 1099008066820260036) (lf 117659287601196) (lf 48930482233353)) (node (lf 12550824083) (lf 679987) (lf 125358687682646) (lf 12550824083)) (node (lf 35738356162593) (lf 3383707) (lf 7231979442191768993812) (lf 35738356162593)) (node (lf 1712209) (lf 3482023) (lf 1712209) (lf 1712209)))) (node (node (node (lf 17716936713) (lf 119311441748119) (lf 1409068) (lf 17716936713)) (node (lf 158333969637400) (lf 16175112393) (lf 105565330604086) (lf 158333969637400)) (node (lf 1482905) (lf 8523800679) (lf 9372063008604333998182) (lf 1482905)) (node (lf 1026930679425286276) (lf 3440941) (lf 7969930293024530235454) (lf 1026930679425286276))) (node (node (lf 10403094675) (lf 16711884953) (lf 1966192) (lf 10403094675)) (node (lf 102816082665643) (lf 1941733) (lf 105565599039546) (lf 102816082665643)) (node (lf 12953559227) (lf 206716307161176) (lf 891820483057057800) (lf 12953559227)) (node (lf 48933166964745) (lf 3522881) (lf 48933166964745) (lf 48933166964745))) (node (node (lf 100615582834835) (lf 6913040483) (lf 126454038577176) (lf 100615582834835)) (node (lf 62126769446957) (lf 1080995317645164718) (lf 139650862661696) (lf 62126769446957)) (node (lf 140200686117023) (lf 17249067257) (lf 936830095749414932) (lf 140200686117023)) (node (lf 14027415693) (lf 3424615) (lf 14027415693) (lf 14027415693))) (node (node (lf 14563877013) (lf 13208400242012121219110) (lf 136350985551916) (lf 14563877013)) (node (lf 169328347742228) (lf 2007219) (lf 139652339056726) (lf 169328347742228)) (node (lf 175926222913568) (lf 3293449) (lf 8781623037976501747732) (lf 175926222913568)) (node (lf 16174948559) (lf 3375481) (lf 16174948559) (lf 16174948559)))) (node (node (node (lf 11610988677) (lf 1108004270019068102) (lf 125356405981236) (lf 11610988677)) (node (lf 12953329817) (lf 2040049) (lf 9371846809433940754486) (lf 12953329817)) (node (lf 2039961) (lf 7986798647) (lf 10335911944) (lf 2039961)) (node (lf 179227241136199) (lf 3424565) (lf 7969930297422576746566) (lf 179227241136199))) (node (node (lf 12013723795) (lf 1654938) (lf 139653278580836) (lf 12013723795)) (node (lf 102266259726498) (lf 7584211047) (lf 125356808634426) (lf 102266259726498)) (node (lf 12685058221) (lf 2007229) (lf 972886377069330440) (lf 12685058221)) (node (lf 48933703852041) (lf 3293511) (lf 48933703852041) (lf 48933703852041))) (node (node (lf 963857191877664914) (lf 15369789603) (lf 9150620972045170425880) (lf 963857191877664914)) (node (lf 3959857203) (lf 202317723713584) (lf 9372062987713613070400) (lf 3959857203)) (node (lf 140200551833775) (lf 17249018097) (lf 93468555837462) (lf 140200551833775)) (node (lf 129756332376204) (lf 3441003) (lf 129756332376204) (lf 129756332376204))) (node (node (lf 12550627475) (lf 16040911047) (lf 8855256909476329340980) (lf 12550627475)) (node (lf 1098981675319574676) (lf 1859795) (lf 139653278580836) (lf 1098981675319574676)) (node (lf 13356277955) (lf 3522845) (lf 1071975468905644120) (lf 13356277955)) (node (lf 16174948497) (lf 3473785) (lf 16174948497) (lf 16174948497))))))
set_option maxRecDepth 524288 in
private def p12286 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x17f411e43a1853218f414f836303f6092c11383a1079a0eca1e9c3f9073a03cc17685ae879b0f4c1ea84fd0156096431783cd07b60a9c2d0c2bd05cd0f56187833707f20f7417382bd05550f4e23b830f066e0fe41ee82af052211ca1d9c3a1091e0ebc1fc83dd055e0a4424543a1892211e427f850b015618bc1ea83d307420ffc2d040f7876603da347c1fb04a11a2e0fd824a843f0cb40d0821e8cd30c8c1a7466186220cd231ec68b027619a40e781fb0cc218f2346c20b00fe08f2209c15906560d4a0c2c1850825196632c83528d1704ec064468986520c12343c32d050d1a1609e80ce8d070d5c33146818292188a33fc30706c20d0a33ec205001919ee18d8149069519061ad864086f30c441bc863a8cdb19b4207466782a2199a2dec5bd01ed19e616082c50a0119de00680ef040f081c182463d82760d8c33c83430c7a19da1afc30706bd19e61b182508cef0bdc326466786ba199a33ac35906a919ce15f85048ce3066c13a42af84b60b14157466f87c210441a5466d87f61732330c13b0cc10f5e1eb83de8c57027c11c42c3858618aa335c087005d19863308669803a033a2fdc5fb0c15199e1aa8353064e194a332c025004602fc00380808cc70c8c1a94661816e01f4017465f86b6093a164c3590591197606f84288cb709cc2f2465985fa04c232bc15106a119560008009032d0de62fd833680330de400c465383d6192e06982d686330c7418983190a2d098e131800c85ab0d94173418b84fe192a0b4c1690316058a169c2d3005a0b52321c01100410916122834282ef035c0bb43cb82060f2a2e7c2c3029218aa0bdc367068605ec127438f871e02c22e2c3150b8a170a2e0c3650c85160618783488a53170419c436b86d6173a1bdc5790a5201a42c040b5816a0dec02a4651876e104a327c13906850ef61de81b50339193609d81328c9707b40d3403180620082318c3a50671049617582e9024a18c41534649814207f412846478912011c22a464586c607ec1294643826e0d0a164c2c90c830c9c1a7426984b209a2053c32b02a6029a31fc2030476184c112463d8116187a31dc2bf04b60a9a31cc14902e5184630883d48bcb179400d463782860d4231ac5a5069518ce15e83548b830fe41ce85ce81eb037402380f482cf052c0b343218642170213cc279060918c61f083aa8c5f0964135462d8652029e1ae8352814b029405383048bbf05fc2ef412f811e04bc040462b862e0d2a314c08b005d16b62d683348c4f17ec154462585be0db41ff4623874a168a036c55900da150a310c0330062155a30fc0d1005d18761ad834e8c370b6c06d4619811a00f4032461383d2184a30bc08f025e03440b143b38b7a0eca026c2030479012e026800100951856160834a8c27061c0d343b987720f7a1afc35f068518461d080f2824f051c093460f865e0892306c3630685182e16082aa8c1306440f046078612176a302c2fb0475180e09d83428c030b3401743a5874a05ca061c0d7018517fe06a82d68bfb04ac1a140df81be04a22fdc3fb07bd17e612c82ac881307ac16b43bf877e102405845f7806200ba1a0c34103b517d60bf81c1034917ce046803d010117c602080e3010117be08880648bdb040c02845eb840608ea2f4c037050b021c04040438102010c11d428385060a1418245e78052028a0c5c32b069d06260c58189060917961c580b08bc707940d345e1871602ba2efc1c3034d16d6194840b86b60d4a0a7c14f005d101e15983428307060c0cb42e583ca0692171c2e505c60d0a1fec3fd02c50dce1b9801a880b05940b1832907fb03541a743f58122032e01a805c818f032c1a080c687e705fc0e18196830b0edc0b94183830a060c18243ef86b60ca41a742218442088a1f3c1870b690f5e1fe83f287a30ff41eb437d87fa0df21dcc3fd07a10e56203839487130fd41c443b787720eda1d6c3b907590e861dc83a086ff0ee41bf43e187de0f821ecc3ef07b10f4e1f783d287b7102c1ed43c987ce0f221c1c3e707050e1e202838681ff0c2c07f426f861209ba2d8c1870b6117761ad83428bb70adc1a145d9827a03222ebc13f0bab0aec06445a986ce04f42d445d3846a094a2e8c0a3049d0e4e081839287e301a402942f1880e0fc417843cb80d20e4e2e883cb072602ba2e8c377002d0e9e20383a6874b0fec1d943a387460e921fdc3fd07f5173e06f80f48b9b0c3c19a45cb81c2052c09245c783ce00ba1c7c3f5071d0dce1fa83728b8b171419a45a78b8e0cd21cdc1e3005d0da61b4839a8717169c1c5440388060e2a1ddc40307750dee1bd83e707210de61bc85a788060dc2204c36907250fb620683dd880e0f721b6c36d07d90dbe187836f0695059e18785a682cb059c014816486df0dbc20445bf8b7e0e922e4c3370b8f03d42e2c3f9073b101c1ce436f86de0fdc19b43af861e0cda1d1c36f075e05ca1cfc40b07450dae1cf817306d60eca2e1c0dd01e91706027810487e70fcc17845bf88160fda1e2c40b078916f61fe839e8b770d742dcc13d068516de1f3837a8b6b07a42d9c1a704f60a041824221865a08840f481a68b6307a40d243c788060f1a2d7c33504d616b61fc83cf880e0f3a2d5c2f50b530aec1a145a7866a0d2c1fb85a5881610222d1c315066d168619b82eb01e5048e07081450245) (ReplayFast.packedGroup 6 0x5e428e8019011204bc01e820d00ca017c0808067016505e61398178807b02d42ab8549007a05e2097c0b50aae04bc0bcc0530ab904be2a485430a7600f205ac1990a9214740448347016a15742a580d3005d036e0da801a816b154c2a0851c80eb05fc0f982db03161572029c54900a6151c170851d00ea1564037801706e2100c05882710a96194c2aa407580a6151c00c80750a860f2c2a7807f8a9604bc2a2407585c2079c00c80890a3601d402e805f020e085c2a581c30c95014e2a580890b8d00662ad80190a9100f61398050803300f42a180190aa608442a2800700a209cc2ae854b01a601fc05f4051877e067a00cc5490a9a00f42a180510206153c28e801904e2002405a81ed01b605e42a3806907e216dc029820d034a06ac2f240db8a9600f42a180510206153c080838a816b0064138854b007a150c02881030a9e02d408081a101b605b41c541a180320a0413d855d00120004003851b05b6155c2ce8677017d036e06d838f073102d6068854a8033147400480b5034e06ac0d4820d007a150c0d0801900a5068600480b5034e00f40d0405180a202d60f4855480a3002402881a704e20694106803d0a8602d42a440518a3a01442db83750356006a028c03d0a8601440d0c51d038e01b201ec03d0a89023605f864d0175022628e808d0112155c0d085530a9200ac0df81bb0ab215442ef85f504e2083410d854300f609f2046c51d0486151c2a48545011a023c2a1854f00d200642f641a1834214ec04485570486151c1de851c81131474044827d8a9e023c2a24089834209f40448069048e151a13ec3930a9102262ac806d00de02242a34243810e15120d0c543011a1512039c55d05b600b40d0807280f7040c05a4073834609f202dc09700ce01a402e854280b30834121855a80af01d4039805b00ae016403d459d838a0b922a0c549068e15740f585548973188428e84b9003514ee108855a897306d428e43e58b62154a1c5c6170a8902ce1c580b2868f06d432d42c78a8601b41c9427d834a069c10682710ab60d1c163824307920f9213cc20d0ab60d1c12141c384fa09e20c5c1c30315086610c853b036a167210cc1ad0362150210ac219042a0c120a5c14b09711ad6043823c8103010404045ef895613140a284d680f717bc03d45bf8b4616fc09140ef8576180a076c209047502e609d80ef017203b2077c00d00fe03ba176c1cf0475032609f80c881e70bb407946b38b9a1ac635183fe8a5b027c296438b8716005a1d2c3150749123e247804708b518de12d82bf0c2105460a8868282e3035c16f8171057a18da131c0ab04c51abe16082a88d5b00dc01d823c8b8f034c2e346ab86a60b4a354c0d3017d0bbe1ae815506a5084e17782128d4f092c019824e8a5b0d9c12745278a4e01bc034857c8a4f149c035852c8d3700f434d45d983d2061c0d443d3856a1762174c03500c10246048806284c70f4c174826287a70f4c19a46a5827203fa351c2c106cb0f841cb417d827a0d940be439b810e00cc1cd43a185660e82331c3570cc50fc61ba8016877b0ef42db83f08d430d6c128466386460d3c06a86628d3f0c9c16883508d3b04fc1a145c78066171a300c0a102a90e961d2833482eb035c0ba45c9808e17222f1c2cb0c0105560ab8155005d0b66014802b05b1143e30985e303b51436187850c897312e426f43198632143a103c32d040d1a6e046805e8d33023401e805c83030604006469581a202fa286c3190a1912e62648145096912560e881da829712540a540eb81ca039c00640e981d203ac006414b8972052c24d44c7858a131a336c69509a9160625b814b092d12560a48147092900e601c803b0609143e188850e86df19b42c0414f82920dba0a6c14d029d1a5e11684588d2b1334116844c888711b4117844288a708bc229469388de08b4221469188de08a4236422b89ea116c11584e88a1b0c5c286416b804a008c0b54671829205c2337c2bf0ce119a61ad824a8ba707e411c41858292061433d45af83f2174a098c15b0b5e04c2175c1fd03ea00ba131c2eb04d50986196830504c2098a31ac2b303c10e561ca83b0880f0d6420343e98c6a0fa2333c66f072f096415440c581560e5c06245fd862617f21dac36d0769198619383508cb30b0433d463d81ae0b7a27ec2c101ae13f2317c2bd069d189e19485ac8c23189c19a45fd84b60afc19b40ed81da04c22dec1eb08ed03be09980ed81da03bc00640a984be02a224cc315062612622d7c0d306a116b61ae815106a513f631285cc872f16f41cb43db81560c3c1ed447786ae19a21d0c1370cce0d741d043db87a61732175c2eb0c210f5e15a8602826b04d409980d101750f3615982d487730ad416a43b38b5a09a21a4c2c5062e0d221afc2b306bd0e860a8865886bf0a641af4337833608a419b435f87420f5c31e835907660af420982c907b6198c1af812b047a080423b80dd09fa0ee427c825b079913f6238847304b20f3618f83cc88ef11a41dc84a287b70f6c23b407d80fa057411e82fb06a50f6e1dc84f907b613f21dcc25901560a9c1dc862e87b7096c1ed447788e211dc239825907b7189c33043d787420ecc15e82c90916096c15383df07f60b242458661053e123a19bc33707fe0f561ec8274879b0f5c15343b386b219d41a782fb05e6)) (q (ReplayFast.packedGroup 6 0x90602a84ea84330ea41fd80bd866a173418a849e814b029405e420d8d560d4203ec35b00fa061a105c09502ed06761aa808b02d10546013802b014502ae16b835480bb057c105405580ba02ac0a8805d0156189c055811b09c2041c22884e9062602ac2748115014e121402a849c81ef000c07f40ab81ee0a7c05540f780ba02ac1ac807d0592104c0c482c680db04e4185806c8157139c27184cb00ba0674055811f08a102ae183835b09ce025408c8485008e03bc23680ab01ee05da0cec35b099613a40ce848504c611b409d820d00fa03bc2d582f705e60bb40988218841b0d6c2098120833b13a41ad830b01de104c236849d01ae0c54120819d09ca0af432041838576177202ec05d053e0174159835903f60b240d08175041a060c11c420d8652074202fc6050c39017602e82e109ce132c02e835709760c8c23b80e908160af411b814308a20254106848500ca017c236420d812a011c1b5405d80ba13a20fac2bb0b75017627384e306b601740d482f105be07d4106815507d60d541ee831085bf029c1ad86a105be092a106c1a906b607bc0fa82dd024b0554319405d86b612ec265812500ba089c074824f0656024c106849c824b0c3430e840b057a050c092405d86660fe41d38123093a0cac30e840b028603540b082eb00ba1a82188c2bd072d0bc619380b505dd0b8619186830352055c17785bd0087010c11f42df813e0a8a167c0bf0d5203441a842c786b60a8c0c340e981d2187215ac09d0d4104de2d682f305f604dc11d83a10bb90a8e11c8329009a1a6431f427d856e078213cc087014509ce12d866e84d7011c2d34257857e18f2126c2d7069d090e0ea823a84830c4415f819c84570aec067422386b61982029c363056a014a105c35b0d3d082610582090019016615d805881d30d6c0744221862218da096c22d0a510206047812d010108761018222831f1124250822d095105ae0c78494825f05ac097421b83be190c0ed421985d600bc04e8250842f0cac2054211811601d2106c145074907ce19e81e5049507b622e80470921061e35385d081d30d4c33480330cbd01060f9813b03da08cc09f8231009a17cc2f5813d04060cfc090860f07ce08cc09f8203027601342f985eb0c1e061c19e804b008203a40e481d703a600520f6c33d027607b20f9c13b0546071c19282930c7d07a610181e883e30b1426841e983d208ea0f6c0ed0bd6092c0fc81e9840601342f9822083a3071c31f41c9809a0a1412841c78be601320ccc285049900ce019819881db074407641c5856e18220e0c3450a1906ae19881aa837f0ad434240b586b602d20dcc313066d06ae1878318820f041c11541a986ce192202bc057043206dc0d981af0a71015e02b81a9037a06e429e41a98b3206fc29b405780ae166a0d3c2b703f206440ed41a186c61a2a0cfc14501c20c820cec625066905be0d6816e8333079c00d418b8b6a006c1f7418982ea07ec15983630307026404e817f8bc60b9a0bcc011006105d61b1868e82df095c13a405780ae167a0b5c2c1058a1452097c517057e1462084c3e905b9041e083822908a5041e228822d09c10406009819681e70444086804a81b7038417840d381560f3c1ce80f304d501a6034806b0a4102d619382cf069d02ce0c481a48007000c0038048815f00942f340978026060a044c457008e122a03fc2c1072d01ee193835280eb0ff41a94073807619f2037c2f30b5101b6159860c80cf025431840658576014a02fc0d702ea0ed416f405d812618c202dc047091901660fc81e080af08640dd853e80ab03742e4405386161a72028c2bf05b900f615c826e80370354314401981c61a9200bc017003201fa00bc54d0aaa006c02885430a9e00f428e80170a8e18842a48103015e0b1c02b8391080615442db83710392015425c820d07c9005e28e80510a860064044806902de005c1ba838300b5006e2a480510a86153c28e8393020201442a1803d004e147403680690a8e188402980570aa217d42a981b50bc2006a02bc5e100b9014e28e80510a8601b42a7820d065e01ec08582710606014c11d863f030e070400a80e880a7183c028c0530a3a153402885530436156402b8371078201642ab81bf00ba01d42a84059807a1474019854700de005a02bc05300a2154c10d85590a3a00f402c81bf0aae188402b8547070601bc1f840598a3a0dcc1c083c300ae07c42ab4057878e014c02885530ab6086c2ac854d0a3a083401e80330a8e01bc04b816d02de153c084816b068a0902028c053041a01441b883bb033a01441b8854900a6083428e81b50aae05e402b40518a92014c106851d00a205e406d855680af0eec0cf40538032022402b403d80a6155c01e85530a9a152428e80890a96017c2a881bb00ba17941b8837704e2100c1e383690aaa176405781e90c3e00bc2a780d30aba186c0a4805880bf152c0298557007a154c2a685490a3a02242aa81e90c3e00bc2a780d300be09c403985e5035616c202fc03d0aa615540f485de80bb06ec00d405380a6155401e855300be00f42a98271038a1574032854f007a154c2d88549041a01ec2a1821d030e079428e851b0b6601741f883c904f1017600c808900ce041c02e4065807a154c0f280890c3e152a02fc1c50c25015e02f805700c900f62a480b50aae) (ReplayFast.packedGroup 6 0x7c05f40bd844e02f403e830680cf001c06d82270662032c33684cf0462019a06dc00701b611342238315066a0fdc2d283f9074e0e7411383310b8603743238309053a041c129812300d603ac22540dd862a0236046833481b7001c06d80d3845a037418a833508020edc11380d3012a094c31c849081a70c5406940dd862a034c24340db862a120c069c0dd04d502460c1806b88ba0b7c22c4067862a0cd41fc84d704b2019c25b80db02ce080410f81f080cf0c2c075839109a5018e18a833507ee0e7c0708145020a01ac1d2405582ee020c2e1403f85060892018c0470899001e018828f00aa001c031403180aa001c0338031005a00fc19c83ff06da12942348257094d00fe02a849680630ce41fc8401076e057425180d308d1001e14c805500ce0d8c003803f06720fe41e784a300da07ec13481c9031a05d40008031041500fe02a803f00cf015419b82dd005a018e2528379094d015618a800700aa0b74016806306660ffc1b68213012203dc033814f02dd024618a806306660fe41ee82dd005a0242109c06305ba00b402a8007085a067c033814f06f2141207bc3ef06ea0adc01381e701ed067e02082b90612177202dc05b08b105be23c82570a090366284838b0a01032626b82af09a10246269863b09a1018e14c805580c60c2c01680550192168c1fc83ff074e0db40488471043613e425f838b04ae04e427f840709f5035e036838e81930244267405580c603242d183f907ba17e422a80950d02015427f40c980c600b418a84cf09a20ccc1fc83ff079e0f641b682690192132c06b816f09a5035e15d813f06160d9415e81f109ae0d6417182e681931344150837909a5018e18a833307f20e740318091862a0ccc046c3f907ba17e2031c4890c8e170a003c0070845018624e84a1094a17f4253403f88fa128c1318468800f084c2d18401076e0fdc1cf83ff06da0c54198831104720b74016837306ae0c74027819f06520a94003803f00c2140423984c102ee035c00c82e90a4d018612d82bf037219e41b48508807f139411084e6800f03c406082b90192036403080630c32024401f80070052023206cc5790afa15ec05683850712100c1cc80b1044203621b9c311066208e40d0433780a60b7215fc25b04ae0afc236833708dd0c4616e802d062212941508221094d0d5e279822109e10c7622b822108b10c46188802d05420c72194c13f027211ac261825709810c7621a8221086d0c4614a85a307f20f74150831108ae18ec22c43118b460fe41ce8311044210d2188c48d00b6170a109c4970662084c016812084271334226849906660c441ff83d904260c6626884d30346132a109c29906660fdc1e2839f099e1344265825903360cdc10982bd058a050c33a84d686230a5415084d10442134a16ec33102410a1e041817684e70c44173416f857e05bc0284231865208c2129c32901d1020617e8080841707ec31a41a586b60c620d1c31d04e5057623d847f08ca082c22240eb86c60f5a065c44d045e132a05ec44b045a12f2016c1170059015609f82bb06161772016c055005a006409f80bf057602f205fc6ad009100ee04a8638805b0a541488055021a04fc147830b0576175c06780e5017e1aa400f8029005a00ec19680eb01fe032c0248073001216cc11240eb865a0c040d180ea817b007c067403b821a0aec05e813f0bae033c07280bf005a007c1988239027e057407f8049001200ec0cb81a500ae075c11d415d81da03aa040c303010208f202ac28f0522045c086805482630a5411c4055822a04c402a84d3052a02f414384a700cf019c0a485088263045402a83b505ba04e405a80e3064e0d6c098815d005e07f41c08373066610041db833100f6050c2698173052a024c11c825280cf019c22c42dd87020b72108c3770ba6084216ec4d3094e16fc2614287845e116202ac10d00a9025e04b84ea8347068c1434097845213da02ac117052a02f402a811505ba0d5c04b83af0d620e821abc4ab062a0ccc20083b708ba0c8426b42dd845e110c22e844d0892035c1878356812f0e4c2344055821a045408b829507760b7405a80e3064e04e41ad813102ba0c2c059805506620bac11c809700ad0dc611c837685bb0c9c30e8211057a07bc16e83eb074e0f741cb837082e310041db83ff06da05c21ddc115076b0ea407183ef0616070e10181c2812f038c185809700310ea61ad85b5080a023c02643a1829e133a1c9c49709fa12aa1c8c6b109ad0c8610584788427013c109832082bb057403d421186b61a84108840a86d7188c340814306d613fa0a7c2c1029d0e3e262812309ad04a6070812887170b140a74231846203a21c1c367013e16ba1c0c69709e50dde19380e886eb16d42ff83ee86e70c4c18a84ac86e312fc10dc4a30246133a07bc1eb0435039607280f686d70d6c03d40818102102a1b4c309056e17721abc1490ce2194430a43518292199a1a3c22909dd0d1601c8048867b0cac1064209841208ea192c2b9019d0c66195831885c30b84277431982c20d4a186c447045a121a183c4f7045a11720f2c1e50165006e04e801a85c308b422a42618b4219ea102c20504c100de01b8048817b139c02a8241017a0ffc35184e285bf052430a42c9844e0682163c3a70b950866274805509d612ec24e82190b95))) (q (q (ReplayFast.packedGroup 6 0x145428984dd0966146418b83508093045408c80070882045408c8009000e04bc006804900ae0184034c1490951018618b866680af12c418d835080931444257825b0cb20fb43574039812a0612006c00709a9002614a8119054a04640068009022e00e418180f900920c2c01a40498232045c004800d00720c0411c80490d0e013416c85f08093045408c811700120034003803901f2039c1818019019608e4196830b04fe01241f9801104560594052856880930864065816501ae141c0b2804d050a020c0484039803208e4185804903860cb434382ff01d5003600481150232045c006403584860912006c0fd01f60c2c0308239001a059410c80cb009201ac12281d50bd5003611c80fd01f60c2c05e8049065a003417f8224801b0cb40064009822a046408b8009003200d418182190196059401c80b901da08ec0f485b0806b00640b2821901960c2c07f8035007303b40cb801103d2041c2b54035817209ec14081f30166003610183048013045c08c811501f60c2c00481650432032c03080b904f60a0401c8305000a003410182e4801b0864030807303320134083400981fa039407d830b01e2001c27480bd00c20014138800d03fa116c02b80c101de0aec12480cf001e00d4083859d06f60024058838d070e02b202bc0bd026a00dc13c800f00d2041c196821c801b015c13d80bf03c2015c0ed800f001a16c2039c165019601ca070c0070992137c09184b4817303dc07080b881ef163429781b70b2103ae0e3822481c306f40d7853081b70a8411c404f8936113c02784d881b3131c26440d38cf2034a06bc5710a4606ec2b740d38ce61422065c5ef0b02051c0a484928193001c097851709b619ec25840bf8676092a032c36100c901ce0398534817b1a641fa8132817314d40d885948123160c2c382db0b0901ce2cb81bb0b21012613d8214806b0cb40248073068a00d413d822480d7024403581b10376164a048c58f0a5e06d42c6408d8aca147c0d88562801b081c102800c80d315840348566809f013c2af406b8a6206b429940638142178a004c0630a55001600480050091018e2c481b10b15018600981010012012202ec32b01d1016612d82c50692083c13a405586561872016c3dd072d007e18782c10c2100560d280b500ba0bac15a802e800f0054003801f005a08cc12984ab051e0162016c015003e00b414e828f00c100b600a801f000e062414b8289094212ac252849d04b60b140dc401f803e0054251401f800e005400f82330342094c25586b3094d007e00a808d0626128200ac007002a10b400f802d0466045c18a833508020edc1fb85a507f20e7421b865904a611e402a8490805b00540168041003e10b41b48315066a0fdc2d283f907ba10dc32c863b051e1412016c007022e005400f8315085a0cd41ff80070466094c0168489091a1a8c248402d862a0cd420083b707f20e742e1808301ba18e427f401f802a001c11981a0802b001c08b8015003e00b414c806300cf1214114848680c70a34031402d803e005418a802d066a10041db83f70b4a0fe41d3839d000e170c035829d00ce196404b83690106048c048817702761a42048c4bb045212f2035c227056e0d8c32281fb052e026404e826102fe025a033c4f30452139a00fc015003e0a641478063862a0cd41ff83d9090e123424581a3053a121200fc015005a001c00f806700c60a3c18a833507f20e742e18401076e0ffc1b68437057e0a1c2394063846a0a340c881a703f2018a033c29d051e0c5419a83ff07b2019c09d836901b2053c28284eb034613da033c315066a0fe41ff83d9074e048c26184c10976068c25e401f853200560168067002a0c5419a822707ee16942438229090a07e4164848d0cb219a42484015844e03740358315066a0fe41ce85c3008a10041db83a703f202f427d809101060aec1d2812302d6050c25f80b9003e064c00a40bd83f20d8c125406b868e138a033c02d000e019c2448315066a0fe40358315066a0ffc1b683f9074e12340a78123092212041ad80bd08ce095c0b88327091502f615d860306ca0bcc317406b87ba0d8c0fd82b304e5019e06e8315066a0fe41ce85c308020edc035806709f60246143847080cf0c5419a83f70b4a0d8c0fd82b300cd01ae18a80dd066a0fe41ce85c300d613ec041836b06f213e2035c2bb062a0cd41fb85a506c607ec033c261031213fa016c067005a0a741478315066a0ffc1ec83190999019e14c802c80c717640e6402d81ba133a003c02d089200b40038227066208bc0c7849d04a6080c255821f00b312942e683f907ba0aba016c007044e0c540168059066a0fe41fb85a5074e048c225807d034201aa016c02d000e089c02c806301a60c5419a8401076e0fe4129803b074e035c190850880c70c5419a8401076e018c04a8639017901660038315044e0cc4065866d066a03741fc84cf07ba094c14680c8805b00b406d813f0616001c1138059062a0cd41fb85a50342024202cc44d005b036c02c8007045e08b418a833507ee1694033802d05320d5c14e84e509ce173c0cf84ea80cf001c14e80ca80b3001c1178315066a10041db806700b200ec1204059800e019c0318315066a10041db80db012a0e9431c814300b20b842da84fe80b30c541d9818d017a16d426280590032) (ReplayFast.packedGroup 6 0x4c12381868027003c23b835b04960a74151400f853207ac16b835b001e00f417c82fd0532194c001800106d20adc0a0868d003a004c0e9826e803b05e4137401384fa0654054803680030d6c09b80a7002600ac02b809f0c0202840c586830816000c17d823d0bd20a1400080210086092c31581c5003a005a021c02b00ae04dc04d80430c02102c179824703aa05ea02bc1a90d42197c01580a705e2055434181f902360a8a016c17505ad00ae01581370059004e09b801303e9013e0078140809b043c002401183fe178a005c299056601340fd81df03b6004415081970caa002c01b404d85660d7c185864e80830ac418485c0807b187406a840a801f0ae418485b9009a009412f82f9001e0b3c14c828f007a0834136828f01aa018201ec02505f20d3c007c04d007a003c14d828f0a06009412a829d05320ae4184812f0686010428581c1009e0d2c20783d100ae09d2027c1110295013615c83090c0500f614d828f001e0094136825d053a0ae418485db0a1e0104001804b091e13a411c81070ae615d40d88524801f0ae4007804106120d0a007c29d0536003c11c811b0222001a007c28f053a009417c830105360a6415c8309007a003c2dc81ab05a6001c19a83f70b4a01341a581430222042c083869b0afd0136001804d022203cc0f68576801f0a3c012826d04be0a640278007067a003c0ac815f0d2a05a4030c5d505ae07ac0f38340809f0c240fa403d804a0be415e834f051e0a640694025807a00940ec830905720d0c14e80410536013c12580790471013e01e802503b20942012c025007a0a3c18482b9068604ec09e829b0532000c063804f0242018c03c825103a608ec17d806080c7000c18482b9007a0d0c09e81210276093c04c804303a6092a030c06101a209340b24061800e0d4c169814b025e15b2027c299009d016e0888106809f0a3c14d8003022203cc00b805b091e0884044402586120ae41a1802b027600b200ec647000a123a009c2bb06b60bd419f82f3047a18741a9808f01aa004c00e86650199008e012802302c5013604b850a8093022c341403f83ca0942017c06108ed003600686a0805b073c021401f82a618b2006c1a506560032009c2ed005d00160038003000a04dc009801f005a12aa009c005003e04dc2484005800a0374009402d823607b42e24013803e12ac249811b0892011c024852900ce1282002c005027a0d9c2d5806f00c60bb40d482ee800b099c016800504c600fc19c83f908d60e9c06f4005805a0d9c12c82670026013c19c83f907ba06a417880050086073c09282a6802700b40fd8013009900b600f802d0921019e113825280c7007c248403f844e094c01f83830d21013e1138253007e0e0c033402d84c611e2009c0130d41007e001801f0b9a0ffc35183f9005a013c253839d091a03d408d8458805b17341ff86a307f20e9c01684c30b96129a027c13d07a606fc1b280b7003a0af41dc81f705c6053417b817d0cd604ca00fc003005a007c2e683f904b20f743578474803f00b41ed8259003e1232016c2b303f600b415e82d4805b173401683f8809b07ec1e64049808e04b201fc69305c2098c18640378302082200cc32f03a1004e04d8062801f0cac0b0820c801b0bac0af840a80130d6c3508079049500161ae80290056055c0554003821a000c1498117001a01340048117001a0c2c00280e30406000c34c8327007e0fba006c00900060a541b84005821a00240028115075100160018293000604340048327022e0454108400382320434024813906160024203811700da000c004804901c604e4185801901ca001403440038012012409c830b0306045c004835b022a003402480e3027201c405e8003026a01f401b82390026003c0fc81dd0d42073c04980af05ae02ec1aa804f0286140c0b983b107ba18ec283407180320122036c04902720da4004404980920434004406b846a0a92034c20304ca1a22024c115021a012403483ef0b6a0b340b1808b02e90126034810d022a0122034c115022e043403480db034101a61ad8069054607e43508151015e0b5c0ce406986b603a432f82fb0d6a061a030c66305ad015e27a8503033613a2028c23501d101261ad83750b6a00ac202404583d6010a01dc1f9054900e610b81a500aa057c2048042801b0454086800680130454004800d0195002601c80570012046408b8463001a045404a83a301c1002608c8039095200ec02b8119001a00e40048045012a05cc16383b0808b02540c2829101b100ee08b811908b600e608a8006801b01b4004c04902320454003800909ba1464259811708c204bc01c4009822a0464003850b022a002408c80070296012408b800d00d600ea004c00900ae045c08c8115000e01842318095096a0064022804909da04bc28b825b063e0aa41ef83e307ba0df41e883b707d609dc13a817300a2040c0d9807080130a7400440618032038c09c8115022e046402480690026018201dc0070192194422f803b0961018601b813302860184035c2c3081a0f7431d4069822a001c08c805700d2002400c81170272039408a81190092038c035803d064a0bfc0078037047901ae003812f026a00dc0078061062e04240f7827c80c3001c2814057822a001c08c84d480930a3c004c009022a001c08c812f0092)) (q (ReplayFast.packedGroup 5 0x3421640018002004c21d401580061072009c013002a003400b8019003610ac093842e8037006c09380530835006e02984188033005c00980150872037c14f842a802f0eac1f085f9055e10d4219828b08710056009860b07c60eb400a8439001a109c06f80650835005630583e108220f8c1d6837f0872049c32c842100ca044c20c844b012a011c0424013827610e415d867e80230a7c14d843c801f030c1ca8176801b047421c40098012089c1988107001a14b4003400d8662016a004c431062600041138009066a0fe400684ff052a000412c83dd0342034c153400d87ba0a6414685090c761412004c43100120034219828d08690036162825b062617341b783ff041e0f52004c4310b9a0fdc2d283ff07b20fe41ee82270012068403f82950a01002618b80588003000c1ad800b00f6050c1bb8227000200240038015001a024c318800f0062120a007c0090002002c003800d034a02d432082d10bee004400b40098022003c001800b0c820b441ad807b016a002411e808f05d61a8400d85f7091e005a004c203001e002c1bb813104060bd4040800f00161904168835b00f60ddc1938079046a002401f82eb011e08fc0eb81d3011a13a2008c0030096002c03b8376801f0a4c005c00b02ea003c00586a1002600ba007c01900161a84009800f005200b2007c01900161a84008800b0d42197c00e8235001e008417d823b054a074c0ea826e8043002c350803d05d5003e00586a100260be4007401d8016003400e401988ee015400c801d80161a8432f81cb05450066005865f046a11dc00c81750549006600080190016197c30e82fb05f20bcc00186a106b6007401a401980160d6c1aa861d05f608f404786a102b60baa009c1e303ce017a007c03d05ae1872005c35b00160174209800f0026008400c823880430d6c0058413054200e2009c21700aa0d6c20981a5008a006a007c00b06b6104c14f8038801700041ad800f00260c8c024800b00e9004e000800f0006004c04580210c3a0bec11d835f0046062405140218026003c00180010596006c090401380060004007835b08160d5417d82cb059a08f4012866a801f003c0098021004e1a0c01d40278d060a941ad824b08160bec000823d010e08d40514025813a0482009c0130043009c04e802f0002000c09040138116003c000835b002600cc1a6824b0146014411b82a48027022c00080a308ee003c01d835b00d6092a007c00106b6003c11f823b010e0bec1a980750256181a007c00106b6003c30e835505f608f4009802107360022010c00306b6056c0278368803b00940a0401380020d6c00783550116) (q (ReplayFast.packedGroup 3 0xc005400584b60ab2001c00907f20e9c000800502da001c001828f002605641ee82ab057a088a004c0010672019c00440058002001419a8001000a004419c800900020c3c216801f0875004600083150845003e147843e800b10b4002800f0021004e32e841e802300040268432801f003c0208436801f003c00183f9074e037c14c848c801f0a642154005885a0044000800507f20f741d3860b0c760aac21a82bd001e109421f812906ba0c9c32b8428801f0f7431d800e8023043c216400f851e10d2006c0010bf61732000c00d001e000420b400f8872003c08f8414801f005421c8095008e003c0628010801b) (ReplayFast.packedGroup 1 0xc00085f907be0fec2e680090875000e0018001000a0f7c1fd85cd087500160018005086a001c006800e800f10dc14c84328007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12286 : (runProg 5 (evenMask 217) (s12286,get4 s12286 0) p12286).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  intro h5 h8 h23 h28 h30 h42 h46 h64 h78 h84 h92 h102 h106 h111 h116 h117
  have u5 := posOk (f:=f) (i:=5) ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mpr h5)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u5 (R u1 Z4 1) 5)
  have u9 := (R u5 (R u1 Z12 1) 5)
  have u17 := (R u5 (R u1 Z13 1) 5)
  have u33 := (R u5 (R u1 Z14 1) 5)
  have u69 := (R u5 Z194 5)
  have u7 := Z300
  have u71 := Z301
  have u3 := (R u7 (R u5 Z307 5) 7)
  have u15 := (R u7 (R u5 Z308 5) 7)
  have u39 := (R u7 (R u5 Z310 5) 7)
  have u20 := (R u84 Z970 84)
  have u83 := (R u116 (R u92 (R u84 Z1005 84) 92) 116)
  have u82 := (R u116 (R u92 (R u84 Z1011 84) 92) 116)
  have u88 := (R u116 (R u92 (R u84 Z1014 84) 92) 116)
  have u68 := (R u116 (R u92 (R u84 Z1016 84) 92) 116)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u67 := (R (R (R u5 Z3935 5) u42 42) u106 106)
  have u14 := (R (R (R (R u5 Z4083 5) u42 42) u78 78) u106 106)
  have u53 := (R (R (R (R u5 Z4575 5) u42 42) u106 106) u117 117)
  have u6 := (R u7 (R u5 (R u1 Z195 1) 5) 7)
  have u13 := (R u7 (R u5 (R u1 Z205 1) 5) 7)
  have u21 := (R u7 (R u5 (R u1 Z206 1) 5) 7)
  have u37 := (R u7 (R u5 (R u1 Z207 1) 5) 7)
  have u45 := (R u62 (R u46 (R u14 Z2358 14) 46) 62)
  have u48 := (R u62 (R u46 (R u14 Z2364 14) 46) 62)
  have u109 := (R (R (R (R u5 Z4559 5) u42 42) u45 45) u106 106)
  have u112 := (R (R (R (R u5 Z4563 5) u42 42) u48 48) u106 106)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s12286 := ⟨⟨⟨⟨⟨(R u65 Z21 65),Z2083,Z3864,(R u65 Z21 65)⟩,⟨(R (R Z646 u69 69) u78 78),(R u116 Z2647 116),(R (R Z5330 u42 42) u106 106),(R (R Z646 u69 69) u78 78)⟩,⟨Z1341,(R u121 Z2962 121),(R (R Z5780 u42 42) u106 106),Z1341⟩,⟨(R u65 Z1692 65),Z3471,(R Z7407 u82 82),(R u65 Z1692 65)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),(R Z2237 u111 111),(R u5 Z4315 5),(R (R Z294 u69 69) u78 78)⟩,⟨(R u112 Z804 112),(R u116 (R u84 Z2711 84) 116),(R (R Z5464 u42 42) u106 106),(R u112 Z804 112)⟩,⟨(R u92 Z1443 92),(R u57 Z3034 57),(R (R Z6727 u6 6) u68 68),(R u92 Z1443 92)⟩,⟨Z1799,Z3570,Z1799,Z1799⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z2424 u15 15) u45 45) u48 48),(R u5 Z4731 5),(R u65 Z430 65)⟩,⟨Z1076,(R u53 Z2827 53),(R (R Z5546 u42 42) u106 106),Z1076⟩,⟨(R Z1547 u78 78),(R u126 Z3208 126),(R Z6874 u68 68),(R Z1547 u78 78)⟩,⟨Z1846,Z3689,Z1846,Z1846⟩⟩,⟨⟨(R Z543 u67 67),(R u121 Z2547 121),Z4901,(R Z543 u67 67)⟩,⟨(R u57 Z1248 57),(R u116 Z2910 116),(R (R Z5663 u42 42) u106 106),(R u57 Z1248 57)⟩,⟨Z1598,(R u126 (R u112 Z3302 112) 126),(R Z6913 u6 6),Z1598⟩,⟨(R (R u102 Z1976 102) u110 110),Z3806,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u121 (R u109 Z2126 109) 121),Z3880,(R u65 Z32 65)⟩,⟨(R u71 Z736 71),(R u116 Z2693 116),(R (R Z5376 u42 42) u106 106),(R u71 Z736 71)⟩,⟨(R u92 Z1373 92),(R u126 (R u121 Z2996 121) 126),(R (R Z5787 u42 42) u106 106),(R u92 Z1373 92)⟩,⟨(R u65 Z1700 65),Z3491,(R Z7608 u83 83),(R u65 Z1700 65)⟩⟩,⟨⟨(R u71 Z330 71),Z2250,(R u5 Z4399 5),(R u71 Z330 71)⟩,⟨(R (R Z859 u82 82) u83 83),(R (R (R u53 (R Z2741 u21 21) 53) u54 54) u61 61),(R (R Z5471 u42 42) u106 106),(R (R Z859 u82 82) u83 83)⟩,⟨(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61),(R u121 Z3056 121),(R (R Z6802 u68 68) u82 82),(R (R (R (R Z1472 u13 13) u21 21) u30 30) u61 61)⟩,⟨(R Z1817 u67 67),Z3593,(R Z1817 u67 67),(R Z1817 u67 67)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R u112 Z2500 112),(R (R Z4803 u42 42) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R (R Z1124 u82 82) u88 88),Z2856,Z5586,(R (R Z1124 u82 82) u88 88)⟩,⟨Z1560,(R (R Z3232 u61 61) u64 64),(R (R Z6888 u6 6) u83 83),Z1560⟩,⟨(R u116 Z1858 116),Z3754,(R u116 Z1858 116),(R u116 Z1858 116)⟩⟩,⟨⟨Z551,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R Z5212 u42 42) u106 106),Z551⟩,⟨(R u121 Z1276 121),(R u57 Z2939 57),(R (R Z5670 u42 42) u106 106),(R u121 Z1276 121)⟩,⟨Z1603,Z3326,(R (R Z6973 u6 6) u21 21),Z1603⟩,⟨(R u71 Z2016 71),Z3826,(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z2207,Z3884,(R u65 Z68 65)⟩,⟨(R u71 Z748 71),(R u116 (R u84 Z2699 84) 116),(R (R Z5381 u42 42) u106 106),(R u71 Z748 71)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R u57 Z3020 57),Z5855,(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u102 Z1750 102),Z3503,Z7772,(R u102 Z1750 102)⟩⟩,⟨⟨(R u71 Z362 71),(R u112 Z2273 112),(R (R (R u5 Z4555 5) u42 42) u106 106),(R u71 Z362 71)⟩,⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23),(R u126 Z2809 126),Z5501,(R (R (R (R Z940 u3 3) u17 17) u20 20) u23 23)⟩,⟨(R Z1495 u125 125),Z3071,(R Z6849 u68 68),(R Z1495 u125 125)⟩,⟨Z1822,Z3615,Z1822,Z1822⟩⟩,⟨⟨(R (R (R Z514 u3 3) u9 9) u15 15),(R u112 (R (R Z2504 u110 110) u111 111) 112),(R (R Z4839 u42 42) u106 106),(R (R (R Z514 u3 3) u9 9) u15 15)⟩,⟨(R u71 Z1169 71),Z2869,(R (R Z5612 u42 42) u106 106),(R u71 Z1169 71)⟩,⟨Z1583,(R Z3259 u125 125),(R Z6893 u6 6),Z1583⟩,⟨(R u109 (R u102 Z1902 102) 109),Z3778,(R u109 (R u102 Z1902 102) 109),(R u109 (R u102 Z1902 102) 109)⟩⟩,⟨⟨(R Z569 u28 28),Z2613,(R (R Z5271 u42 42) u106 106),(R Z569 u28 28)⟩,⟨Z1288,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5756 u42 42) u106 106),Z1288⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z3351,Z7140,(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),Z3835,(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48)⟩⟩⟩,⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2223,(R u5 Z4259 5),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R u112 Z791 112),(R u116 (R u84 Z2705 84) 116),Z5434,(R u112 Z791 112)⟩,⟨(R u92 (R u84 Z1435 84) 92),(R u57 Z3030 57),Z5872,(R u92 (R u84 Z1435 84) 92)⟩,⟨Z1765,Z3547,Z7798,Z1765⟩⟩,⟨⟨(R u65 Z421 65),(R Z2292 u106 106),(R (R (R u5 Z4583 5) u42 42) u106 106),(R u65 Z421 65)⟩,⟨Z1054,(R u126 Z2816 126),Z5519,Z1054⟩,⟨(R u126 Z1533 126),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6858 u68 68),(R u126 Z1533 126)⟩,⟨Z1829,Z3620,Z1829,Z1829⟩⟩,⟨⟨Z525,(R u57 (R u53 Z2512 53) 57),(R (R Z4865 u42 42) u106 106),Z525⟩,⟨(R (R (R Z1205 u8 8) u20 20) u23 23),(R Z2875 u117 117),Z5623,(R (R (R Z1205 u8 8) u20 20) u23 23)⟩,⟨Z1592,(R u126 Z3292 126),(R Z6897 u6 6),Z1592⟩,⟨(R u102 Z1963 102),Z3789,(R u102 Z1963 102),(R u102 Z1963 102)⟩⟩,⟨⟨(R u92 Z591 92),(R u116 Z2640 116),(R (R Z5276 u42 42) u106 106),(R u92 Z591 92)⟩,⟨(R u92 Z1315 92),(R u121 Z2955 121),(R (R Z5774 u42 42) u106 106),(R u92 Z1315 92)⟩,⟨(R u92 Z1638 92),Z3422,(R Z7211 u82 82),(R u92 Z1638 92)⟩,⟨(R u112 (R u102 Z2067 102) 112),Z3859,(R u112 (R u102 Z2067 102) 112),(R u112 (R u102 Z2067 102) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 (R u109 Z2121 109) 121),Z3866,(R u65 Z22 65)⟩,⟨(R u46 (R u14 Z665 14) 46),Z2651,(R (R Z5342 u42 42) u106 106),(R u46 (R u14 Z665 14) 46)⟩,⟨Z1358,(R u121 Z2963 121),(R (R Z5781 u42 42) u106 106),Z1358⟩,⟨(R u65 Z1694 65),Z3472,(R Z7435 u88 88),(R u65 Z1694 65)⟩⟩,⟨⟨(R u71 Z320 71),(R Z2238 u111 111),(R (R (R u5 Z4331 5) u42 42) u106 106),(R u71 Z320 71)⟩,⟨(R Z805 u78 78),(R u116 (R u84 Z2712 84) 116),(R (R Z5467 u42 42) u106 106),(R Z805 u78 78)⟩,⟨(R (R (R Z1469 u21 21) u30 30) u61 61),(R u121 Z3045 121),(R Z6739 u68 68),(R (R (R Z1469 u21 21) u30 30) u61 61)⟩,⟨Z1805,Z3572,Z1805,Z1805⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R Z4774 u42 42) u106 106),(R u65 Z431 65)⟩,⟨(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54),Z2830,(R (R Z5548 u42 42) u106 106),(R (R (R (R Z1100 u6 6) u21 21) u30 30) u54 54)⟩,⟨Z1553,(R u126 (R (R Z3210 u110 110) u125 125) 126),(R Z6884 u6 6),Z1553⟩,⟨(R u116 Z1847 116),Z3691,(R u116 Z1847 116),(R u116 Z1847 116)⟩⟩,⟨⟨(R Z544 u67 67),(R u121 Z2548 121),Z4903,(R Z544 u67 67)⟩,⟨(R u121 Z1268 121),(R u116 Z2916 116),(R (R Z5666 u42 42) u106 106),(R u121 Z1268 121)⟩,⟨Z1600,(R u126 (R u112 Z3304 112) 126),(R (R Z6924 u6 6) u13 13),Z1600⟩,⟨(R u71 Z2007 71),Z3809,(R u71 Z2007 71),(R u71 Z2007 71)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u109 Z2128 109) 121),Z3881,(R u65 Z33 65)⟩,⟨(R u71 Z739 71),(R u116 Z2694 116),(R (R Z5377 u42 42) u106 106),(R u71 Z739 71)⟩,⟨(R Z1393 u83 83),(R u126 (R u121 Z2998 121) 126),(R (R Z5788 u42 42) u106 106),(R Z1393 u83 83)⟩,⟨(R u65 Z1701 65),Z3498,(R Z7614 u83 83),(R u65 Z1701 65)⟩⟩,⟨⟨(R u71 Z331 71),Z2251,(R u5 Z4411 5),(R u71 Z331 71)⟩,⟨Z882,(R (R (R u53 (R (R Z2743 u21 21) u37 37) 53) u54 54) u61 61),(R (R Z5472 u42 42) u106 106),Z882⟩,⟨Z1476,(R u121 Z3057 121),(R (R Z6814 u68 68) u83 83),Z1476⟩,⟨Z1818,Z3594,Z1818,Z1818⟩⟩,⟨⟨(R (R Z489 u78 78) u106 106),(R u112 (R (R Z2501 u110 110) u111 111) 112),(R (R Z4816 u42 42) u106 106),(R (R Z489 u78 78) u106 106)⟩,⟨(R (R Z1125 u82 82) u88 88),Z2859,(R (R Z5588 u42 42) u106 106),(R (R Z1125 u82 82) u88 88)⟩,⟨Z1566,(R (R Z3233 u61 61) u64 64),(R (R Z6889 u6 6) u21 21),Z1566⟩,⟨(R u116 Z1861 116),Z3756,(R u116 Z1861 116),(R u116 Z1861 116)⟩⟩,⟨⟨Z553,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R Z5225 u42 42) u106 106),Z553⟩,⟨(R u121 Z1277 121),(R u57 Z2941 57),(R (R Z5671 u42 42) u106 106),(R u121 Z1277 121)⟩,⟨Z1604,Z3333,(R Z7005 u6 6),Z1604⟩,⟨(R u71 Z2019 71),Z3827,(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z2213,Z3886,(R u65 Z70 65)⟩,⟨Z758,(R u116 (R u84 Z2701 84) 116),(R (R Z5421 u42 42) u106 106),Z758⟩,⟨(R u92 Z1430 92),(R u57 Z3021 57),Z5860,(R u92 Z1430 92)⟩,⟨(R u102 Z1751 102),Z3505,Z7777,(R u102 Z1751 102)⟩⟩,⟨⟨(R u71 Z369 71),(R u112 Z2275 112),(R (R (R u5 Z4567 5) u42 42) u106 106),(R u71 Z369 71)⟩,⟨(R (R (R Z942 u3 3) u20 20) u23 23),(R u126 (R u102 Z2812 102) 126),Z5506,(R (R (R Z942 u3 3) u20 20) u23 23)⟩,⟨(R Z1496 u125 125),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z6851 u68 68),(R Z1496 u125 125)⟩,⟨Z1823,Z3616,Z1823,Z1823⟩⟩,⟨⟨(R (R (R Z515 u3 3) u9 9) u15 15),(R u112 (R Z2506 u110 110) 112),(R (R Z4859 u42 42) u106 106),(R (R (R Z515 u3 3) u9 9) u15 15)⟩,⟨(R u71 Z1171 71),(R Z2872 u117 117),(R (R Z5614 u42 42) u106 106),(R u71 Z1171 71)⟩,⟨Z1586,(R (R Z3260 u111 111) u125 125),(R Z6894 u6 6),Z1586⟩,⟨(R u102 Z1951 102),Z3780,(R u102 Z1951 102),(R u102 Z1951 102)⟩⟩,⟨⟨(R u92 Z578 92),Z2632,(R (R Z5272 u42 42) u106 106),(R u92 Z578 92)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R u121 Z2949 121),(R (R Z5758 u42 42) u106 106),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z3353,Z7148,(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),Z3837,(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20),Z2224,(R u5 Z4263 5),(R (R (R (R Z164 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R u112 Z794 112),(R u116 (R u84 Z2707 84) 116),Z5441,(R u112 Z794 112)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R u57 Z3031 57),(R Z6030 u6 6),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z1773,Z3550,Z7799,Z1773⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R (R u109 Z2342 109) u110 110) u111 111) u125 125),(R (R (R u5 Z4587 5) u42 42) u106 106),(R u65 Z422 65)⟩,⟨(R (R Z1072 u69 69) u117 117),(R u126 (R u102 Z2818 102) 126),(R (R Z5522 u42 42) u106 106),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u126 Z1535 126),(R u126 Z3201 126),(R Z6859 u68 68),(R u126 Z1535 126)⟩,⟨Z1831,Z3642,Z1831,Z1831⟩⟩,⟨⟨Z529,(R u57 (R u53 Z2518 53) 57),(R (R Z4866 u42 42) u106 106),Z529⟩,⟨(R (R (R Z1207 u8 8) u20 20) u23 23),Z2888,Z5645,(R (R (R Z1207 u8 8) u20 20) u23 23)⟩,⟨Z1594,(R u126 (R u112 Z3293 112) 126),(R (R Z6898 u6 6) u111 111),Z1594⟩,⟨(R (R u102 Z1971 102) u110 110),Z3801,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩⟩,⟨⟨(R Z594 u68 68),(R u116 Z2642 116),Z5314,(R Z594 u68 68)⟩,⟨(R u92 Z1317 92),(R u121 Z2956 121),(R (R Z5776 u42 42) u106 106),(R u92 Z1317 92)⟩,⟨(R u92 Z1644 92),Z3427,(R Z7223 u83 83),(R u92 Z1644 92)⟩,⟨(R u112 (R u102 Z2070 102) 112),Z3860,(R u112 (R u102 Z2070 102) 112),(R u112 (R u102 Z2070 102) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u121 Z2123 121),Z3868,(R u65 Z23 65)⟩,⟨(R (R u14 (R (R Z673 u6 6) u13 13) 14) u30 30),Z2656,(R (R Z5353 u42 42) u106 106),(R (R u14 (R (R Z673 u6 6) u13 13) 14) u30 30)⟩,⟨(R Z1364 u28 28),(R (R u121 Z2964 121) u125 125),(R (R Z5782 u42 42) u106 106),(R Z1364 u28 28)⟩,⟨(R u65 Z1695 65),Z3488,Z7456,(R u65 Z1695 65)⟩⟩,⟨⟨(R u71 Z321 71),(R Z2241 u111 111),(R u5 Z4347 5),(R u71 Z321 71)⟩,⟨(R u65 Z854 65),(R u116 Z2713 116),(R (R Z5468 u42 42) u106 106),(R u65 Z854 65)⟩,⟨(R (R (R Z1470 u13 13) u30 30) u61 61),(R u121 Z3047 121),(R Z6744 u68 68),(R (R (R Z1470 u13 13) u30 30) u61 61)⟩,⟨(R Z1813 u67 67),Z3589,(R Z1813 u67 67),(R Z1813 u67 67)⟩⟩,⟨⟨Z440,(R u112 Z2497 112),Z4784,Z440⟩,⟨(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54),(R u53 Z2836 53),(R (R Z5550 u42 42) u106 106),(R (R (R (R Z1101 u6 6) u21 21) u30 30) u54 54)⟩,⟨Z1554,Z3211,(R (R Z6885 u6 6) u13 13),Z1554⟩,⟨(R u116 Z1850 116),Z3716,(R u116 Z1850 116),(R u116 Z1850 116)⟩⟩,⟨⟨(R Z545 u67 67),(R Z2556 u117 117),Z5193,(R Z545 u67 67)⟩,⟨(R u121 Z1270 121),(R u116 Z2921 116),(R (R Z5667 u42 42) u106 106),(R u121 Z1270 121)⟩,⟨Z1601,(R u126 Z3305 126),(R (R Z6925 u6 6) u13 13),Z1601⟩,⟨(R u71 Z2010 71),Z3822,(R u71 Z2010 71),(R u71 Z2010 71)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z2189,Z3882,(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u71 Z742 71),(R u116 Z2695 116),(R (R Z5379 u42 42) u106 106),(R u71 Z742 71)⟩,⟨(R u92 (R u84 Z1422 84) 92),Z3018,Z5809,(R u92 (R u84 Z1422 84) 92)⟩,⟨Z1712,Z3500,Z7769,Z1712⟩⟩,⟨⟨(R u71 Z332 71),Z2252,(R (R (R u5 Z4431 5) u42 42) u106 106),(R u71 Z332 71)⟩,⟨(R (R (R Z885 u2 2) u17 17) u20 20),(R (R (R u53 (R (R Z2744 u21 21) u37 37) 53) u54 54) u61 61),Z5478,(R (R (R Z885 u2 2) u17 17) u20 20)⟩,⟨Z1485,(R u121 Z3058 121),(R (R Z6835 u68 68) u88 88),Z1485⟩,⟨Z1819,Z3596,Z1819,Z1819⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R u112 (R (R Z2502 u110 110) u111 111) 112),(R (R Z4828 u42 42) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨(R Z1126 u88 88),Z2860,(R (R Z5608 u42 42) u106 106),(R Z1126 u88 88)⟩,⟨Z1581,Z3255,(R (R Z6890 u6 6) u88 88),Z1581⟩,⟨(R Z1866 u68 68),Z3775,(R Z1866 u68 68),(R Z1866 u68 68)⟩⟩,⟨⟨Z555,(R u116 Z2589 116),(R (R Z5248 u42 42) u106 106),Z555⟩,⟨(R u121 Z1279 121),(R u57 Z2946 57),Z5707,(R u121 Z1279 121)⟩,⟨Z1606,Z3335,(R Z7008 u6 6),Z1606⟩,⟨(R u71 Z2022 71),Z3829,(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z2217,(R (R (R u5 Z4011 5) u42 42) u106 106),(R (R Z87 u68 68) u82 82)⟩,⟨(R u14 Z770 14),(R u116 (R u84 Z2702 84) 116),Z5429,(R u14 Z770 14)⟩,⟨(R u92 (R u84 Z1431 84) 92),(R u57 Z3022 57),Z5866,(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u102 Z1757 102),Z3528,Z7778,(R u102 Z1757 102)⟩⟩,⟨⟨(R u65 Z415 65),(R u112 Z2286 112),(R (R (R u5 Z4571 5) u42 42) u106 106),(R u65 Z415 65)⟩,⟨(R (R (R Z943 u3 3) u17 17) u23 23),(R u126 Z2813 126),Z5508,(R (R (R Z943 u3 3) u17 17) u23 23)⟩,⟨(R Z1498 u125 125),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6852 u68 68),(R Z1498 u125 125)⟩,⟨Z1825,Z3617,Z1825,Z1825⟩⟩,⟨⟨(R (R (R Z519 u3 3) u9 9) u15 15),Z2507,(R (R Z4862 u42 42) u106 106),(R (R (R Z519 u3 3) u9 9) u15 15)⟩,⟨(R u71 Z1175 71),(R Z2873 u117 117),(R (R Z5615 u42 42) u106 106),(R u71 Z1175 71)⟩,⟨Z1588,(R (R Z3261 u111 111) u125 125),(R (R Z6895 u6 6) u37 37),Z1588⟩,⟨(R u102 Z1953 102),Z3783,(R u102 Z1953 102),(R u102 Z1953 102)⟩⟩,⟨⟨(R u92 Z582 92),(R Z2634 u52 52),(R (R Z5274 u42 42) u106 106),(R u92 Z582 92)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R u121 Z2952 121),(R (R Z5759 u42 42) u106 106),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z1630 u30 30) u64 64),Z3355,Z7154,(R (R Z1630 u30 30) u64 64)⟩,⟨(R u112 (R u102 Z2058 102) 112),Z3854,(R u112 (R u102 Z2058 102) 112),(R u112 (R u102 Z2058 102) 112)⟩⟩⟩,⟨⟨⟨(R u102 Z289 102),Z2230,(R (R (R u5 Z4275 5) u42 42) u106 106),(R u102 Z289 102)⟩,⟨(R u112 Z802 112),(R u116 (R u84 Z2708 84) 116),(R (R Z5444 u42 42) u106 106),(R u112 Z802 112)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R u57 Z3032 57),(R (R Z6713 u6 6) u68 68),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R (R Z1787 u3 3) u33 33) u39 39),Z3564,Z7808,(R (R (R Z1787 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R (R u109 Z2344 109) u110 110) u111 111) u125 125),(R u5 Z4683 5),(R u65 Z424 65)⟩,⟨(R (R Z1074 u69 69) u117 117),Z2825,(R (R Z5542 u42 42) u106 106),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u126 Z1541 126),(R u126 Z3203 126),(R Z6864 u68 68),(R u126 Z1541 126)⟩,⟨Z1833,Z3647,Z1833,Z1833⟩⟩,⟨⟨(R Z540 u67 67),(R u121 Z2541 121),(R (R Z4867 u42 42) u106 106),(R Z540 u67 67)⟩,⟨(R u57 Z1239 57),(R (R (R Z2899 u52 52) u54 54) u64 64),Z5650,(R u57 Z1239 57)⟩,⟨Z1595,(R u126 Z3294 126),(R Z6900 u6 6),Z1595⟩,⟨(R (R u102 Z1972 102) u110 110),Z3803,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩⟩,⟨⟨(R u109 Z641 109),(R u116 Z2644 116),(R (R Z5317 u42 42) u106 106),(R u109 Z641 109)⟩,⟨(R u92 Z1326 92),(R u121 Z2957 121),(R (R Z5777 u42 42) u106 106),(R u92 Z1326 92)⟩,⟨(R Z1656 u88 88),Z3434,(R Z7244 u88 88),(R Z1656 u88 88)⟩,⟨(R u112 (R u102 Z2071 102) 112),Z3861,(R u112 (R u102 Z2071 102) 112),(R u112 (R u102 Z2071 102) 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z2125 121),Z3875,(R u65 Z31 65)⟩,⟨(R u71 Z733 71),(R Z2665 u83 83),(R (R Z5373 u42 42) u106 106),(R u71 Z733 71)⟩,⟨(R u92 Z1370 92),(R u126 (R u121 Z2992 121) 126),(R (R Z5786 u42 42) u106 106),(R u92 Z1370 92)⟩,⟨(R u65 Z1698 65),Z3489,Z7460,(R u65 Z1698 65)⟩⟩,⟨⟨(R u71 Z322 71),Z2242,(R u5 Z4371 5),(R u71 Z322 71)⟩,⟨(R u65 Z856 65),(R (R (R u53 (R Z2740 u37 37) 53) u54 54) u61 61),(R (R Z5470 u42 42) u106 106),(R u65 Z856 65)⟩,⟨(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61),(R u121 Z3055 121),(R (R Z6753 u68 68) u88 88),(R (R (R (R Z1471 u13 13) u21 21) u30 30) u61 61)⟩,⟨(R Z1814 u67 67),Z3591,(R Z1814 u67 67),(R Z1814 u67 67)⟩⟩,⟨⟨(R u14 Z452 14),(R u112 Z2498 112),(R (R Z4789 u42 42) u106 106),(R u14 Z452 14)⟩,⟨(R (R Z1123 u82 82) u88 88),(R (R Z2850 u23 23) u39 39),Z5579,(R (R Z1123 u82 82) u88 88)⟩,⟨Z1557,Z3231,(R Z6886 u6 6),Z1557⟩,⟨(R u116 Z1852 116),Z3750,(R u116 Z1852 116),(R u116 Z1852 116)⟩⟩,⟨⟨Z546,Z2560,(R (R Z5198 u42 42) u106 106),Z546⟩,⟨(R u121 Z1271 121),(R Z2928 u88 88),(R (R Z5669 u42 42) u106 106),(R u121 Z1271 121)⟩,⟨Z1602,(R u126 (R u112 Z3306 112) 126),(R Z6942 u6 6),Z1602⟩,⟨(R u71 Z2013 71),Z3823,(R u71 Z2013 71),(R u71 Z2013 71)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z2194,Z3883,(R u65 Z66 65)⟩,⟨(R u71 Z745 71),(R u116 (R u84 Z2696 84) 116),(R (R Z5380 u42 42) u106 106),(R u71 Z745 71)⟩,⟨(R u92 (R u84 Z1425 84) 92),(R u57 Z3019 57),Z5810,(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u102 Z1739 102),Z3501,Z7771,(R u102 Z1739 102)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z2262,(R u5 Z4459 5),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23),(R (R u53 (R (R Z2745 u21 21) u37 37) 53) u61 61),Z5497,(R (R (R (R Z938 u3 3) u17 17) u20 20) u23 23)⟩,⟨Z1487,(R u121 Z3060 121),(R Z6848 u68 68),Z1487⟩,⟨Z1820,Z3614,Z1820,Z1820⟩⟩,⟨⟨Z503,(R u112 (R (R Z2503 u110 110) u111 111) 112),Z4836,Z503⟩,⟨(R (R Z1128 u82 82) u88 88),Z2868,(R (R Z5611 u42 42) u106 106),(R (R Z1128 u82 82) u88 88)⟩,⟨Z1582,(R (R Z3258 u111 111) u125 125),(R Z6892 u6 6),Z1582⟩,⟨(R u109 (R u102 Z1899 102) 109),Z3776,(R u109 (R u102 Z1899 102) 109),(R u109 (R u102 Z1899 102) 109)⟩⟩,⟨⟨Z564,(R Z2611 u82 82),(R (R Z5268 u42 42) u106 106),Z564⟩,⟨(R u121 Z1280 121),(R u57 Z2947 57),(R (R Z5755 u42 42) u106 106),(R u121 Z1280 121)⟩,⟨Z1614,Z3341,Z7137,Z1614⟩,⟨Z2030,Z3830,Z2030,Z2030⟩⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20),Z2219,(R (R (R u5 Z4215 5) u42 42) u106 106),(R (R (R (R Z162 u2 2) u3 3) u8 8) u20 20)⟩,⟨(R (R (R Z783 u8 8) u15 15) u48 48),(R u116 Z2704 116),(R (R Z5433 u42 42) u106 106),(R (R (R Z783 u8 8) u15 15) u48 48)⟩,⟨(R u92 (R u84 Z1434 84) 92),(R u57 Z3029 57),Z5868,(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z1762 u106 106),Z3530,Z7787,(R Z1762 u106 106)⟩⟩,⟨⟨(R u65 Z418 65),(R u112 Z2287 112),(R (R (R u5 Z4579 5) u42 42) u106 106),(R u65 Z418 65)⟩,⟨Z1051,(R u126 (R u102 Z2815 102) 126),(R (R Z5511 u42 42) u106 106),Z1051⟩,⟨(R u126 Z1530 126),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6856 u68 68),(R u126 Z1530 126)⟩,⟨Z1827,Z3619,Z1827,Z1827⟩⟩,⟨⟨Z522,(R u57 Z2509 57),(R (R Z4863 u42 42) u106 106),Z522⟩,⟨Z1197,(R Z2874 u117 117),(R (R Z5616 u42 42) u106 106),Z1197⟩,⟨Z1589,(R u126 Z3291 126),(R Z6896 u6 6),Z1589⟩,⟨(R u102 Z1954 102),Z3787,(R u102 Z1954 102),(R u102 Z1954 102)⟩⟩,⟨⟨(R u92 Z588 92),(R Z2635 u52 52),(R (R Z5275 u42 42) u106 106),(R u92 Z588 92)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R u121 Z2953 121),(R (R Z5760 u42 42) u106 106),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z3357,Z7169,(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u102 Z2059 102),Z3858,(R u102 Z2059 102),(R u102 Z2059 102)⟩⟩⟩,⟨⟨⟨(R u102 Z292 102),(R Z2236 u111 111),(R u5 Z4291 5),(R u102 Z292 102)⟩,⟨(R u112 Z803 112),(R u116 (R u84 Z2710 84) 116),Z5453,(R u112 Z803 112)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R u57 Z3033 57),(R (R (R Z6715 u6 6) u13 13) u68 68),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R (R Z1791 u3 3) u33 33) u39 39),Z3566,Z7823,(R (R (R Z1791 u3 3) u33 33) u39 39)⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R (R u109 Z2345 109) u110 110) u111 111) u125 125),(R u5 Z4691 5),(R u65 Z427 65)⟩,⟨(R (R Z1075 u69 69) u117 117),(R u53 Z2826 53),(R (R Z5545 u42 42) u106 106),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u126 Z1544 126),(R u126 Z3206 126),(R Z6865 u68 68),(R u126 Z1544 126)⟩,⟨Z1836,Z3649,Z1836,Z1836⟩⟩,⟨⟨(R Z541 u67 67),(R u121 Z2542 121),Z4896,(R Z541 u67 67)⟩,⟨(R u57 Z1242 57),(R (R (R Z2900 u52 52) u54 54) u64 64),Z5652,(R u57 Z1242 57)⟩,⟨Z1597,(R u126 Z3301 126),(R (R Z6905 u6 6) u21 21),Z1597⟩,⟨(R (R u102 Z1974 102) u110 110),Z3805,(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩⟩,⟨⟨(R u109 Z644 109),(R u116 Z2645 116),Z5324,(R u109 Z644 109)⟩,⟨(R Z1339 u82 82),(R u121 Z2961 121),(R (R Z5778 u42 42) u106 106),(R Z1339 u82 82)⟩,⟨(R u65 Z1689 65),Z3458,(R Z7394 u13 13),(R u65 Z1689 65)⟩,⟨(R u112 Z2076 112),Z3862,(R u112 Z2076 112),(R u112 Z2076 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12286 ok12286)
